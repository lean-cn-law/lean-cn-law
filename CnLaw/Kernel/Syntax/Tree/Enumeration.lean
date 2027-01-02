import CnLaw.Kernel.Syntax.Tree.Qualification

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

-- An extent must be explicit on the actual determiner. A token of the
-- same spelling under another role supplies no semantic evidence.
private def Cursor.extentMarker (c : Cursor s) : Option CnLaw.Interpretation.EnumerationExtent := do
  guard (c.node.row.grammar.dependency == some .det)
  let some (.enumerationExtent extent) := c.binding.bind (·.meaning) | none
  return extent

/-- Follow only the actual nominal modifier chain until an explicit group.
A postfix extent can surround exactly one same-category group projection;
other dependents may not be consumed as markers or silently discarded.
Return its actual occurrence together with the members. -/
private def Cursor.enumeratedModifier (root : Cursor s) :
    Except Failure (List (Cursor s) × List (Cursor s)) := do
  let mut current := root
  let mut trailingMarkers := []
  for _ in [:root.id-root.node.start+1] do
    match current.enumerationGroup with
    | .ok group =>
      unless group.modifiers.isEmpty do throw .missingEvidence
      unless group.members.isEmpty do return (group.members,trailingMarkers)
    | .error .missingField => pure ()
    | .error failure => throw failure
    let some parts := current.children | throw .invalidTree
    let markers := parts.filter (fun c => c.extentMarker.isSome)
    if current.id != root.id && !markers.isEmpty then
      let [head] := parts.filter (fun child => !markers.any (·.id == child.id)) | throw .wrongSource
      unless head.node.row.grammar.dependency.isNone &&
          head.node.row.grammar.category == current.node.row.grammar.category do throw .wrongSource
      trailingMarkers := trailingMarkers ++ markers
      current := head
    else
      let some next ← current.nominalModifier .nmod | throw .missingField
      current := next
  throw .invalidTree

/-- A listed enumeration carries the actual scope head, extent occurrence and
each member's selected source identity. No unlisted candidate is a fact. -/
structure Enumeration (s : Selected db key) where
  private mk ::
  scope : SourceObjectOccurrence
  extentSource : Cursor s
  extent : CnLaw.Interpretation.EnumerationExtent
  members : List SourceObjectOccurrence

def Cursor.enumeration [DecidableEq E] (range : Cursor s) : Except Failure (Enumeration s) := do
  let scope ← (← range.nominalHead).objectOccurrence
  let determinations ← range.nominalDependents (· == .det)
  let (leaves,trailingMarkers) ← range.enumeratedModifier
  let same := fun (cursor : Cursor s) => determinations.any (·.id == cursor.id)
  let [(extentSource,extent)] := (determinations ++ trailingMarkers.filter (!same ·)).filterMap
      (fun c => c.extentMarker.map (c,·)) | throw .missingField
  let members ← leaves.mapM fun m => do (← m.nominalHead).objectOccurrence
  unless !members.isEmpty && (members.map (·.identity)).Nodup do throw .conflict
  return ⟨scope,extentSource,extent,members⟩

def enumerationDisposition (extent : CnLaw.Interpretation.EnumerationExtent)
    (members : List SourceObjectOccurrence) (candidate : ObjectId) : CnLaw.Interpretation.EnumerationDisposition :=
  extent.disposition (members.any (·.identity == candidate))

/-- Mathematical evaluation of already selected geometry. For an actual
case, the observation provider must be authenticated against this source. -/
def Enumeration.membership (e : Enumeration s) (candidate : ObjectId)
    (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  (enumerationDisposition e.extent e.members candidate).assess (fun _ => observe e.scope.identity candidate)

end CnLaw.Syntax.Static
