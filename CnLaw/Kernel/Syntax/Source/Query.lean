import CnLaw.Kernel.Syntax.Tree.Core

/-! The proof-bearing source selection and typed query identity. Grammatical
geometry remains in Tree.Core; imported raw queries must be validated before
reusing their actual resolved source occurrences. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- The typed, selected source of a directly referenced payload.
The citing occurrence is kept on the query itself; the reference path
records intermediate declarations, not just the terminal spelling. -/
structure SourceQueryReference (Component : Type u) (Value : Type) where
  tree : ClauseTree Component
  reading : ConceptReading
  name : Lean.Name
  value : Value
  syntaxOrigins : Option (List SyntaxCandidateOrigin)
  path : List (Lean.Name × ConceptReading)
  selectedProvision : Option LawSource.Provision := some reading.source.provision
  /-- Only a proof of the exact actual tree origin identity bypasses revalidation. -/
  originCertificate : Option (PLift (tree.syntaxOrigins? = syntaxOrigins)) := none

/-- A query entry for a named source payload, not another sentence field.
Its model and attachment evidence are derived from the realized source. -/
structure SourceQuery (Component : Type u) (Value : Type) where
  tree : ClauseTree Component
  reading : ConceptReading
  name : Lean.Name
  value : Value
  syntaxOrigins : Option (List SyntaxCandidateOrigin) := none
  reference : Option (SourceQueryReference Component Value) := none
  /-- The provision retained by the actual source selector. Replacing a
  reading cannot change this independently of a new source selection. -/
  selectedProvision : Option LawSource.Provision := some reading.source.provision
  /-- Only a proof of the exact actual tree origin identity bypasses revalidation. -/
  originCertificate : Option (PLift (tree.syntaxOrigins? = syntaxOrigins)) := none

def SourceQuery.hasSelectedProvision (query : SourceQuery Component Value) : Bool :=
  query.selectedProvision == some query.reading.source.provision

/-- A direct reference keeps the citing source and the referenced typed
source. Alias chains resolve to the actual semantic declaration. -/
def SourceQuery.withReference (citing target : SourceQuery Component Value) : SourceQuery Component Value :=
  { citing with reference := some (match target.reference with
    | some origin => { origin with
        path := (target.name, target.reading) :: origin.path
        selectedProvision := if target.hasSelectedProvision then origin.selectedProvision else none }
    | none => ⟨target.tree, target.reading, target.name, target.value, target.syntaxOrigins,
        [(target.name, target.reading)], target.selectedProvision, target.originCertificate⟩) }

/-- Semantic evaluation uses the same query type and actual source tree,
not a second evaluator. Local occurrence inspection still has its own source. -/
def SourceQuery.resolved (query : SourceQuery Component Value) : SourceQuery Component Value :=
  match query.reference with
  | none => query
  | some origin => ⟨origin.tree, origin.reading, origin.name, origin.value, origin.syntaxOrigins, none,
      if query.hasSelectedProvision then origin.selectedProvision else none, origin.originCertificate⟩

def SourceQuery.model (query : SourceQuery Component Value) : LegalModel Value :=
  ⟨query.reading, query.value⟩

def SourceQuery.field (query : SourceQuery Component Value) : ClauseField Value Value :=
  ⟨query.name, id⟩


/-- Recover the sole source-origin certificate. A raw externally supplied query
must establish exact equality with its actual tree before reuse; a selected
query already carries the proof, so no whole-tree traversal is needed. -/
def SourceQuery.originWitness? (query : SourceQuery Component Value) :
    Option (PLift (query.tree.syntaxOrigins? = query.syntaxOrigins)) :=
  match query.originCertificate with
  | some evidence => some evidence
  | none =>
    if h : query.tree.syntaxOrigins? = query.syntaxOrigins then some ⟨h⟩ else none

theorem SourceQuery.originWitness_iff (query : SourceQuery Component Value) :
    query.originWitness?.isSome = true ↔ query.tree.syntaxOrigins? = query.syntaxOrigins := by
  unfold originWitness?
  split
  next evidence h => simp [evidence.down]
  next => split <;> simp_all

/-- Validate an imported or altered raw query exactly once. The returned
query is the same source and payload with a proof-erased origin witness. -/
def SourceQuery.validatedOrigins? (query : SourceQuery Component Value) :
    Option (SourceQuery Component Value) :=
  if query.hasSelectedProvision then
    match query.originWitness? with
    | some evidence => some { query with originCertificate := some evidence }
    | none => none
  else none

theorem SourceQuery.validatedOrigins_exact (query result : SourceQuery Component Value)
    (success : query.validatedOrigins? = some result) :
    query.hasSelectedProvision = true ∧ result.tree = query.tree ∧
      result.reading = query.reading ∧ result.name = query.name ∧ result.value = query.value ∧
      result.syntaxOrigins = query.syntaxOrigins ∧
      result.selectedProvision = query.selectedProvision ∧ result.reference = query.reference ∧
      result.originCertificate.isSome = true := by
  unfold validatedOrigins? at success
  split at success
  · rename_i provision
    cases witness : query.originWitness? with
    | none => simp [witness] at success
    | some evidence =>
      simp [witness] at success
      subst result
      simp [provision]
  · simp at success

/-- Resolve a selected attachment only against the actual selected source's
recorded origins. The selected provision and complete origin equivalence are
both required; neither lexical text nor a repeated reference name attests
the original endpoint. Missing selection is not a new interpretation. -/
def SourceQuery.checkedSyntaxAttachment? (query : SourceQuery Component Value)
    (key : Lean.Name) : Option SyntaxCandidateOrigin :=
  if query.hasSelectedProvision = true ∧ query.originWitness?.isSome = true then do
    let origins ← query.syntaxOrigins
    let [origin] := origins.filter (·.key == key) | none
    return origin
  else none

/-- Successful selection certifies exact selected-provision identity and
original resolved endpoint equality, including all actual Gorn paths. -/
theorem SourceQuery.checkedSyntaxAttachment_selected (query : SourceQuery Component Value)
    (key : Lean.Name) (origin : SyntaxCandidateOrigin)
    (success : query.checkedSyntaxAttachment? key = some origin) :
    query.hasSelectedProvision = true ∧ query.tree.syntaxOrigins? = query.syntaxOrigins := by
  unfold checkedSyntaxAttachment? at success
  split at success
  · rename_i valid
    exact ⟨valid.1, (query.originWitness_iff).mp valid.2⟩
  · simp at success

/-- A correctly selected unique candidate can be used without constructing a
second tree or replaying historical modifications. -/
theorem SourceQuery.checkedSyntaxAttachment_exact (query : SourceQuery Component Value)
    (key : Lean.Name) (origin : SyntaxCandidateOrigin) (origins : List SyntaxCandidateOrigin)
    (provision : query.hasSelectedProvision = true)
    (actual : query.tree.syntaxOrigins? = query.syntaxOrigins)
    (recorded : query.syntaxOrigins = some origins)
    (unique : origins.filter (·.key == key) = [origin]) :
    query.checkedSyntaxAttachment? key = some origin := by
  simp [checkedSyntaxAttachment?, originWitness_iff, provision, actual, recorded, unique]

theorem SourceQuery.checkedSyntaxAttachment_wrongProvision (query : SourceQuery Component Value)
    (key : Lean.Name) (wrong : query.hasSelectedProvision = false) :
    query.checkedSyntaxAttachment? key = none := by
  simp [checkedSyntaxAttachment?, originWitness_iff, wrong]

theorem SourceQuery.checkedSyntaxAttachment_wrongOrigin (query : SourceQuery Component Value)
    (key : Lean.Name) (wrong : query.tree.syntaxOrigins? ≠ query.syntaxOrigins) :
    query.checkedSyntaxAttachment? key = none := by
  simp [checkedSyntaxAttachment?, originWitness_iff, wrong]

theorem SourceQuery.checkedSyntaxAttachment_missing (query : SourceQuery Component Value)
    (key : Lean.Name) (missing : query.syntaxOrigins = none) :
    query.checkedSyntaxAttachment? key = none := by
  unfold checkedSyntaxAttachment?
  split <;> simp [missing]

/-- Use the actual declaration and its source-derived attachment evidence.
No author-supplied parallel list of candidate endpoints is needed. -/
def SourceQuery.forNode (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : SourceQuery Component Value :=
  let origins := tree.syntaxOrigins?
  ⟨tree, reading, name, value, origins, none, some reading.source.provision, some ⟨rfl⟩⟩

@[simp] theorem SourceQuery.forNode_resolved (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) :
    (SourceQuery.forNode tree reading name value).resolved = SourceQuery.forNode tree reading name value := rfl

@[simp] theorem SourceQuery.forNode_value (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : (SourceQuery.forNode tree reading name value).value = value := rfl

/-- An edition query exposes the actual selected typed model and reading. -/
def SourceQuery.forModel (tree : ClauseTree Component) (name : Lean.Name)
    (model : LegalModel Value) : SourceQuery Component (LegalModel Value) :=
  SourceQuery.forNode tree model.reading name model

/-- For the selected typed declaration, use its exact recorded syntax origins
after obtaining the same validation witness. A raw query with invalid recorded
origins cannot use the alternative. No choice returns the default model and
does not require an origin traversal. Source reading checks remain at the
source evaluation boundary. -/
def SourceQuery.selectSyntaxModel {Model Input Output : Type}
    {defaultModel : Model} {observe : Model → Input → Output}
    (query : SourceQuery Component (SyntaxModelAlternative defaultModel observe))
    (choice : Option Lean.Name) : Except SyntaxSelectionError Model := do
  unless query.hasSelectedProvision do throw .invalidCandidateTree
  let some name := choice | return defaultModel
  unless query.originWitness?.isSome do throw .invalidCandidateTree
  SyntaxModelAlternative.selectFromOrigins query.syntaxOrigins name defaultModel [query.value]

/-- The selected-source fast path is extensionally the same typed alternative
selection as the raw realized tree. Only exact origin equality and the existing
selected-provision check permit avoiding the structural re-enumeration. -/
theorem SourceQuery.selectSyntaxModel_eq_tree {Model Input Output : Type}
    {defaultModel : Model} {observe : Model → Input → Output}
    (query : SourceQuery Component (SyntaxModelAlternative defaultModel observe))
    (choice : Option Lean.Name)
    (provision : query.hasSelectedProvision = true)
    (actual : query.tree.syntaxOrigins? = query.syntaxOrigins) :
    query.selectSyntaxModel choice = query.tree.selectSyntaxModel choice defaultModel [query.value] := by
  have witness : query.originWitness?.isSome = true := (query.originWitness_iff).mpr actual
  cases choice <;>
    simp [SourceQuery.selectSyntaxModel, ClauseTree.selectSyntaxModel, witness, provision, actual]

end CnLaw.Syntax
