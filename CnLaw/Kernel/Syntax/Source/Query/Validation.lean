import CnLaw.Kernel.Syntax.Source.Query

/-! Validation and checked runtime selection of an actual source query. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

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

namespace CnLaw.Syntax.SemanticCompleteness
open CnLaw.Syntax CnLaw.LegalModel

/-- Locate one marked source leaf. Callers must separately require its
generated model field and test its effect on the real query. -/
def hasUniqueInputLeaf (tree : ClauseTree ReviewTypeBinding) (key : Lean.Name) : Bool :=
  match tree.subtrees.filter (fun part =>
      (part.value.cat.conditionInput) == some key) with
  | [part] => part.value.terminal?.isSome
  | [scope, part] =>
    (match scope.value with | .phrase _ .adjunction => true | _ => false) &&
      part.value.terminal?.isSome && (scope.subtrees.filter fun item =>
        item.value.terminal?.isSome && (item.value.cat.conditionInput) == some key).length == 1
  | _ => false

end CnLaw.Syntax.SemanticCompleteness
