import CnLaw.Kernel.Entity.ActorIdentityEvidence

namespace CnLaw.Syntax
open CnLaw.LegalModel

/-! AI: These functions express common typed claims about a named group. They
reuse the declared group identity and never infer actual members from its name. -/
namespace RelationClaims

open CnLaw.Objects (ObjectId ObjectRef TemporalObjectRelation)

/-- A relation vocabulary and independent observations for one query instant. -/
structure EvidenceAt (Instant : Type) where
  instant : Instant
  definitions : List (TemporalObject Instant ObjectId ObjectId Bool CnLaw.LawSource.SourceText)
  records : List (TemporalObjectRelation Instant ObjectId (Option ObjectId)
    ObjectId ObjectId Bool CnLaw.LawSource.SourceText)
  readingApplies : ConceptReading → Instant → Bool

/-- Do not silently choose between competing applicable readings. -/
def EvidenceAt.hasUniqueMeaning (evidence : EvidenceAt Instant) (key : ObjectId) : Bool :=
  match (evidence.definitions.filter (·.id == key)).flatMap
      (fun definition => definition.meaningsAt evidence.readingApplies evidence.instant) with
  | [_] => true
  | _ => false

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

end RelationClaims
end CnLaw.Syntax
