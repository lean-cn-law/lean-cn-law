import CnLaw.Kernel.Syntax.Reference.Interpretations
import CnLaw.Kernel.Entity.RelationEvidence

/-! Legacy import entry retained for existing consumers. Selected source projection
and review binding are provided by the native source tree. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

namespace RelationClaims
open CnLaw.Objects (ObjectId ObjectRef TemporalObjectRelation)

/-- Read affirmative membership of this object in this group at the query instant. -/
def membership (group : (Time : Type) → TemporalConcept ObjectId)
    (Instant : Type) (evidence : EvidenceAt Instant) (object : ObjectId) : Prop :=
  evidence ⊩[⟨"relation.membership"⟩]
    [(⟨"role.member"⟩, object), (⟨"role.group"⟩, (group Instant).id)]

/-- State a necessary category for affirmative membership. -/
def memberKind (group : (Time : Type) → TemporalConcept ObjectId)
    (category : ObjectRef) (Instant : Type) (evidence : EvidenceAt Instant)
    (object : ObjectId) : Prop :=
  membership group Instant evidence object →
  evidence.classificationAt object category = some true

/-- A membership reading using three distinct relations at the same instant. -/
def memberIf (group : (Time : Type) → TemporalConcept ObjectId)
    (category : ObjectRef) (status : ObjectId) (Instant : Type) (evidence : EvidenceAt Instant)
    (object : ObjectId) : Prop :=
  (evidence.classificationAt object category = some true) →
  (evidence ⊩[status] [(⟨"role.holder"⟩, object)]) →
  membership group Instant evidence object

end RelationClaims


end CnLaw.Syntax
