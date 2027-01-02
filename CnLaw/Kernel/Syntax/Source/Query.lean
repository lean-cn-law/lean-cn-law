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

end CnLaw.Syntax
