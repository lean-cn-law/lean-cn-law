import CnLaw.Kernel.Syntax.Tree.Qualification

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Follow only the single actual nominal modifier chain until an
explicit coordination supplies members. Do not search arbitrary leaves. -/
private def Cursor.enumeratedModifier (root : Cursor s) : Except Failure (List (Cursor s)) := do
  let mut current := root
  for _ in [:root.id-root.node.start+1] do
    match current.enumerationGroup with
    | .ok group =>
      unless group.modifiers.isEmpty do throw .missingEvidence
      unless group.members.isEmpty do return group.members
    | .error .missingField => pure ()
    | .error failure => throw failure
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
  let [(extentSource,extent)] := determinations.filterMap (fun c => do
    let some (.enumerationExtent k) := c.binding.bind (·.meaning) | none
    return (c,k)) | throw .missingField
  let leaves ← range.enumeratedModifier
  let members ← leaves.mapM fun m => do (← m.nominalHead).objectOccurrence
  unless !members.isEmpty && (members.map (·.identity)).Nodup do throw .conflict
  return ⟨scope,extentSource,extent,members⟩

inductive EnumerationDisposition where
  | listed | excluded | observe
  deriving DecidableEq

/-- Shared pure disposition when the actual selected list does or does not
name the requested member. A legacy explicitly residual request has no
concrete member identity and must not invent one. -/
def enumerationDispositionFromPresence (extent : CnLaw.Interpretation.EnumerationExtent)
    (listed : Bool) : EnumerationDisposition :=
  if listed then .listed else if extent == .exhaustive then .excluded else .observe

def enumerationDisposition (extent : CnLaw.Interpretation.EnumerationExtent)
    (members : List SourceObjectOccurrence) (candidate : ObjectId) : EnumerationDisposition :=
  enumerationDispositionFromPresence extent (members.any (·.identity == candidate))

def EnumerationDisposition.assess (d : EnumerationDisposition) (observe : Unit → FactStatus) : FactStatus :=
  match d with
  | .listed => .established
  | .excluded => .negated
  | .observe => observe ()

/-- Mathematical evaluation of already selected geometry. For an actual
case, the observation provider must be authenticated against this source. -/
def Enumeration.membership (e : Enumeration s) (candidate : ObjectId)
    (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  (enumerationDisposition e.extent e.members candidate).assess (fun _ => observe e.scope.identity candidate)

end CnLaw.Syntax.Static
