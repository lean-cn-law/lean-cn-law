import CnLaw.Kernel.Entity.Objects
import CnLaw.Kernel.Normative.Authorization

/-! Optional verification of a sequence of legally significant acts.
Ordinary readings do not assert that this evidence exists. -/
namespace CnLaw.EffectVerification

open CnLaw.Objects CnLaw.Organization CnLaw.Authorization

variable {Instant Role Identity EventId ActionId Matter Order Holder : Type}

/-- A step checks this occurrence in this case. In particular, a credential
for another act by the same principal cannot discharge the check. -/
def authorized [DecidableEq Identity] [DecidableEq Order]
    (chain : Chain Instant Order Holder Identity Matter) (order : Order)
    (applicable : LawSource.SourceText → Instant → FactStatus)
    (actorRole : Role) (action : ActionId) [DecidableEq ActionId]
    (credential : Occurrence Instant Role Identity EventId ActionId → Instant → Matter → FactStatus)
    (event : Occurrence Instant Role Identity EventId ActionId) (instant : Instant) (matter : Matter) : FactStatus :=
  if event.action ≠ action then .negated else
  match event.participants actorRole with
  | none => .undetermined
  | some actor => chain.assess order applicable instant actor matter (credential event instant matter)

/-- Match the required stages one-to-one, in order. Each stage can have a
different actor and source. Every actual instant must be covered. -/
def Performed [LT Instant] (required : List (Occurrence Instant Role Identity EventId ActionId → Instant → Matter → FactStatus))
    (matter : Matter) (events : List (Occurrence Instant Role Identity EventId ActionId)) : Prop :=
  Occurrence.inSequence events ∧
  (events.map (·.id)).Nodup ∧
  required.length = events.length ∧
  ∀ pair ∈ required.zip events, ∀ t, pair.2.occursAt t → pair.1 pair.2 t matter = .established

/-- Even a complete procedure needs a separate rule of effect for the
particular instrument and query instant. -/
def EffectiveAt [LT Instant] [LE Instant] (required : List (Occurrence Instant Role Identity EventId ActionId → Instant → Matter → FactStatus))
    (effect : Matter → Instant → FactStatus) (matter : Matter) (events : List (Occurrence Instant Role Identity EventId ActionId))
    (now : Instant) : Prop :=
  Performed required matter events ∧
  (∀ event ∈ events, ∀ t, event.occursAt t → t ≤ now) ∧
  effect matter now = .established

end CnLaw.EffectVerification
