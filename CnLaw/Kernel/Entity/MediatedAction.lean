import CnLaw.Kernel.Entity.Objects

/-! An act described through named intermediaries. A textual role does not
establish an occurrence or its validity. -/
namespace CnLaw.LegalModel
open CnLaw.Objects

structure MediatedAction (Channel : Type) where
  actor : ObjectId
  action : ObjectId
  target : ObjectId
  channels : List Channel
  deriving DecidableEq

namespace MediatedAction
variable {Channel : Type} [DecidableEq Channel]

/-- Membership concerns the named references, without classifying an observed entity. -/
def includes (m : MediatedAction Channel) (channel : Channel) : Bool :=
  m.channels.contains channel

/-- The actor acts on the target through this channel. -/
def via? (m : MediatedAction Channel) (channel : Channel) :
    Option (ObjectRelation Bool ObjectId ObjectId) :=
  if m.includes channel then
    some ⟨fun subject => if subject then m.actor else m.target, m.action⟩
  else none

def matchesRoles (m : MediatedAction Channel) (actor action target : ObjectId) (channel : Channel) : Bool :=
  (m.via? channel).any fun link =>
    link.participants true == actor && link.property == action && link.participants false == target

theorem sameScope (m : MediatedAction Channel) (channel : Channel) :
    (m.via? channel).isSome = m.includes channel := by
  unfold via?; split <;> simp_all

/-- An event must still be evidenced for this reading, reference and role assignment. -/
structure OccurrenceRequest (Event Channel : Type) where
  reading : ConceptReading
  event : Event
  channel : Channel
  relation : ObjectRelation Bool ObjectId ObjectId

def occurrence {Event Model : Type} (model : LegalModel Model) (select : Model → MediatedAction Channel)
    (event : Event) (channel : Channel) : ScopeCondition (OccurrenceRequest Event Channel) :=
  match (select model.expected).via? channel with
  | none => .excluded
  | some relation => .requires ⟨model.reading, event, channel, relation⟩

theorem needsEvidence {Event Model : Type} (model : LegalModel Model)
    (select : Model → MediatedAction Channel) (event : Event) (channel : Channel) :
    ¬ (occurrence model select event channel).afterEvidence (fun _ => False) := by
  unfold occurrence
  split <;> simp [ScopeCondition.afterEvidence]

end MediatedAction
end CnLaw.LegalModel
