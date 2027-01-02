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

/-- The deciding bodies supplied by a governing phrase. A subordinate
action may select the full body, its standing organ, or the mentioned set. -/
structure DecisionAuthorities (Principal : Type) where
  mentioned : List Principal
  fullBody : Principal
  standingBody : Principal

/-- The scope of an act performed pursuant to another authority's decision.
The act and its targets are tied to the same branch as the deciding authority. -/
structure DecisionScope (Action Target Principal Office : Type) where
  action : Action
  targets : List Target
  admits : Principal → Option Office → Bool

def DecisionScope.forIssuers [BEq Principal] (action : Action)
    (targets : List Target) (issuers : List Principal) : DecisionScope Action Target Principal Office :=
  ⟨action, targets, fun issuer office => office.isNone && issuers.contains issuer⟩

def DecisionScope.forOffices [BEq Principal] [BEq Office] (action : Action)
    (targets : List Target) (offices : List (Principal × List Office)) :
    DecisionScope Action Target Principal Office :=
  ⟨action, targets, fun issuer office =>
    office.any fun position => offices.any fun (body, allowed) =>
      body == issuer && allowed.contains position⟩

def DecisionScope.covers [BEq Action] [BEq Target]
    (scope : DecisionScope Action Target Principal Office)
    (action : Action) (target : Target) (issuer : Principal) (office : Option Office) : Bool :=
  scope.action == action && scope.targets.contains target && scope.admits issuer office

/-- Project the action–target pairs. Compatibility callers may put selected
actions last without changing the order in which the source is read. -/
def DecisionScope.actionTargets [BEq Action]
    (scopes : List (DecisionScope Action Target Principal Office)) (last : List Action := []) :
    List (Action × Target) :=
  let (earlier, later) := scopes.partition (fun scope => !last.contains scope.action)
  (earlier ++ later).flatMap fun scope => scope.targets.map fun target => (scope.action, target)

/-- Competence and a decision on this case are independent evidence. Both
readers receive the same case, including its source-specific decision kind. -/
def decisionBasedExercise [BEq Action] [BEq Target]
    (scopes : List (DecisionScope Action Target Principal Office))
    (authorizedHolder : Bool) (action : Action) (target : Target)
    (issuer : Principal) (office : Option Office)
    (request : Request) (competent decided : Request → FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (authorizedHolder && scopes.any (·.covers action target issuer office)),
    competent request, decided request]

/-- Bind every selected action to the same governing authorities, while
keeping the caller's list of offices and the decision's own event evidence. -/
def decisionBasedReading {Holder Action Target Principal Office Subject Record Occasion Basis : Type}
    [BEq Holder] [BEq Action] [BEq Target]
    (holder : Holder) (authorities : DecisionAuthorities Principal) (offices : List Office)
    (basis : Basis)
    (branches : List (DecisionAuthorities Principal → DecisionScope Action Target Principal Office))
    (revised : List (DecisionAuthorities Principal → DecisionScope Action Target Principal Office))
    : Holder × List Principal × List Office × List (Action × Target) ×
      (Holder → Action → Option Office → Target → Subject → Record → Occasion → Principal →
        (Principal → Occasion → Action → Option Office → Target → Subject → Record → Basis → FactStatus) →
        (Principal → Occasion → Action → Option Office → Target → Subject → Record → Basis → FactStatus) →
        FactStatus) :=
  let scopes := branches.map (· authorities)
  let last := revised.map fun branch => (branch authorities).action
  (holder, authorities.mentioned, offices, DecisionScope.actionTargets scopes last,
    fun claimant action office kind target record occasion issuer competent decided =>
      decisionBasedExercise scopes (claimant == holder) action kind issuer office
        (issuer, occasion, action, office, kind, target, record, basis)
        (fun (i, t, a, o, k, v, d, b) => competent i t a o k v d b)
        (fun (i, t, a, o, k, v, d, b) => decided i t a o k v d b))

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
