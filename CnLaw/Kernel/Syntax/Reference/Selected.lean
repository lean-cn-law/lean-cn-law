import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Reference.Terminology

/-! An optional discovery projection. Source selection and term resolution
never construct the catalogue or enumerate other editions. -/
namespace CnLaw.Syntax.Static

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

/-- The term owner is a stable legal provision, independent of its printed
number, the current edition and the namespace of the importing file. -/
def declarationId (owner : ProvisionId) (name : Lean.Name) : Terminology.TermId :=
  ⟨Lean.Name.str .anonymous owner.key ++ name⟩

/-- Count terminals once for the selected sentence. Branches occupy rows
but have no additional surface material. -/
private def tokenOffsets (selected : Selected db key) : Array Nat := Id.run do
  let mut count := 0
  let mut offsets := #[0]
  for node in selected.record.tree.index.nodes do
    if let .token _ := node.row.shape then count := count + 1
    offsets := offsets.push count
  return offsets

private def segment (offsets : Array Nat) (c : Cursor s) :
    Except Failure Terminology.SourceSegment := do
  let some first := offsets[c.node.start]? | throw .invalidTree
  let some last := offsets[c.id + 1]? | throw .invalidTree
  unless first < last do throw .invalidTree
  return ⟨first, last - first, c.spelling⟩

/-- Return only the defining spans. Independent interpretation certificates
and their offers are never inferred from the spelling or a shared head. -/
def Selected.declarations (selected : Selected db key) :
    Except Failure (List Terminology.Entry) := do
  let offsets := tokenOffsets selected
  let mut entries : List Terminology.Entry := []
  for node in selected.record.tree.index.nodes do
    for name in node.row.exports do
      if name.isAnonymous then throw .wrongSource
      let t ← selected.term name
      let parts ← t.segments.mapM (segment offsets)
      let span ← match parts with
        | [] => segment offsets t.origin
        | first :: _ => pure ⟨first.firstToken, 0, String.join (parts.map (·.text))⟩
      entries := { term := declarationId key name, spelling := span.text
                   source := selected.record.site.source, firstToken := span.firstToken
                   tokenCount := span.tokenCount, declaresTerm := true, models := []
                   sourceSegments := parts } :: entries
  return entries.reverse

end CnLaw.Syntax.Static
