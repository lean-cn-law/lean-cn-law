import CnLaw.Kernel.Entity.ActorIdentityEvidence

namespace CnLaw.Syntax
open CnLaw.LegalModel

/-! AI: These functions express common typed claims about a named group. They
reuse the declared group identity and never infer actual members from its name. -/
namespace RelationClaims

open CnLaw.Objects (ObjectId ObjectRef TemporalObjectRelation)

/-- Case facts, independently of the source's legal structure. Additional
roles describe this same event (for example its method or instrument).
They cannot replace another case's actor, action or matter. -/
structure ActionCase where
  event : ObjectId
  actor : ObjectId
  action : ObjectId
  matter : ObjectId
  additionalRoles : List (ObjectId × ObjectId) := []

def ActionCase.roles? (Case : ActionCase) :
    Option (List (ObjectId × ObjectId)) := do
  let roles := [(⟨"role.event"⟩, Case.event), (⟨"role.actor"⟩, Case.actor),
    (⟨"role.action"⟩, Case.action), (⟨"role.matter"⟩, Case.matter)] ++ Case.additionalRoles
  let keys := roles.map Prod.fst
  guard (keys.eraseDups.length == keys.length)
  return roles

/-- A relation vocabulary and independent observations for one query instant. -/
structure EvidenceAt (Instant : Type) where
  instant : Instant
  definitions : List (TemporalObject Instant ObjectId ObjectId Bool CnLaw.LawSource.SourceText)
  records : List (TemporalObjectRelation Instant ObjectId (Option ObjectId)
    ObjectId ObjectId Bool CnLaw.LawSource.SourceText)
  readingApplies : ConceptReading → Instant → Bool

/-- Do not silently choose between competing applicable readings. -/
def EvidenceAt.reading? (evidence : EvidenceAt Instant) (key : ObjectId) : Option ConceptReading :=
  match (evidence.definitions.filter (·.id == key)).flatMap
      (fun definition => definition.meaningsAt evidence.readingApplies evidence.instant) with
  | [reading] => some reading
  | _ => none

def EvidenceAt.hasUniqueMeaning (evidence : EvidenceAt Instant) (key : ObjectId) : Bool :=
  (evidence.reading? key).isSome

/-- Resolve the dated relation meaning before consulting its role-bound evidence. -/
def EvidenceAt.answer (evidence : EvidenceAt Instant) (key : ObjectId)
    (roles : List (ObjectId × ObjectId)) : Option Bool := do
  guard (evidence.hasUniqueMeaning key)
  TemporalObjectRelation.uniqueAttributeAtFor evidence.records roles
    evidence.readingApplies key evidence.instant

/-- The short form expresses affirmative evidence. Unknown and negative
answers remain distinguishable through `EvidenceAt.answer`. -/
scoped notation:50 evidence " ⊩[" key "] " roles =>
  EvidenceAt.answer evidence key roles = some true

/-- Read classification through the shared lifecycle and hierarchy query.
The category reference already identifies its classification system: a caller
must not supply a second, potentially inconsistent system. Neither a concrete
object reference nor an unidentified referent is classification evidence. -/
def EvidenceAt.classificationAt (evidence : EvidenceAt Instant)
    (object : ObjectId) (category : ObjectRef) : Option Bool := do
  let .category system kind := category | none
  guard (evidence.hasUniqueMeaning CnLaw.Objects.RelationClaims.classificationKey)
  CnLaw.Objects.RelationClaims.classificationAt evidence.records evidence.readingApplies
    system object kind evidence.instant

/-- One concrete-reference check for all source-bound queries. Concrete
identity still requires lifecycle evidence; a class requires the dated
classification relation. Neither absence nor an unclassified reference proves
nonmembership. -/
def EvidenceAt.referenceStatus (data : EvidenceAt Instant) (object : ObjectId)
    (reference : ObjectRef) : CnLaw.Organization.FactStatus :=
  let answer := match reference with
    | .object _ => reference.matchesAt object data.records data.readingApplies data.instant
    | .category .. => data.classificationAt object reference
    | .unidentified => none
  (answer.map CnLaw.Organization.FactStatus.ofBool).getD .undetermined

end RelationClaims
end CnLaw.Syntax
