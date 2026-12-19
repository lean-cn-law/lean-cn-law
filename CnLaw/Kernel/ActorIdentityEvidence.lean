import CnLaw.Kernel.Objects
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.TemporalQuery

/-! 国籍、组织注册是不同的关系。不给出任何国家的归属或登记认定规则。 -/
namespace CnLaw.Semantics.Shared.LegalIdentityRelations

@[legal_auxiliary "人员与国家之间的国籍关系；不预设单一国籍"]
abbrev Nationality := CnLaw.Objects.PersonId → CnLaw.Organization.OrgId → Prop

@[legal_auxiliary "组织与登记辖域之间的关系；不推定组织身份、注册地或管辖权"]
abbrev OrganizationRegistration := CnLaw.Organization.OrgId → CnLaw.Organization.OrgId → Prop

open CnLaw.LegalModel
open CnLaw.Organization (OrgId FactStatus)
open CnLaw.Objects (PersonId)

/-- 两种具体待核事实；它们可出现在条件性结论，不由调用方改写为任意命题。 -/
@[legal_auxiliary "条件结论可引用的身份事实种类；不判定任何主体满足该事实"]
inductive IdentityRequirement where
  | organizationRegistration (organization jurisdiction : OrgId)
  | nationality (person : PersonId) (country : OrgId)
  deriving DecidableEq

@[legal_auxiliary "把待核事实交给调用者提供的事实关系；不补造国籍或登记结论"]
def IdentityRequirement.holds (registration : OrganizationRegistration) (nationality : Nationality) :
    IdentityRequirement → Prop
  | .organizationRegistration organization jurisdiction => registration organization jurisdiction
  | .nationality person country => nationality person country

/-- 记录是对一个主体、一个辖域和一段时间的证据。
    不同国家的国籍记录独立，不推定国籍唯一。 -/
@[legal_auxiliary "个人国籍与组织登记各自保留按时点的肯定、否定及证据"]
structure IdentityHistory (Instant Source : Type) where
  nationality : List (TemporalRelation Instant PersonId Unit OrgId Source)
  registration : List (TemporalRelation Instant OrgId Unit OrgId Source)

@[legal_auxiliary "缺项或冲突都不能替代明确否定"]
def identityFactStatus : Option Bool → FactStatus
  | some true => .established
  | some false => .negated
  | none => .undetermined

@[legal_auxiliary "国籍查询直接核对时变关系；按个人、国家和事实时间核对"]
def IdentityHistory.nationalityAt (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (person : PersonId) (country : OrgId) (instant : Instant) : FactStatus :=
  identityFactStatus (TemporalRelation.uniqueTruthAt history.nationality readingApplies person () country instant)

@[legal_auxiliary "登记查询直接核对时变关系；按组织、登记辖域和事实时间核对"]
def IdentityHistory.registrationAt (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (org : OrgId) (jurisdiction : OrgId) (instant : Instant) : FactStatus :=
  identityFactStatus
    (TemporalRelation.uniqueTruthAt history.registration readingApplies org () jurisdiction instant)

/-- AI: Independent optional registration and nationality conditions.
An omitted condition does not impose a territorial or jurisdictional restriction. -/
@[legal_auxiliary "AI: Reusable input describing optional identity tests, without assigning them to a legal rule."]
structure ActorIdentityScope where
  registrationIn : Option OrgId := none
  nationalityOf : Option OrgId := none

/-- AI: Select the condition for the kind of actor being considered. -/
@[legal_auxiliary "AI: Selects the recorded type of identity requirement without deciding its legal applicability."]
def ActorIdentityScope.requirement (scope : ActorIdentityScope) :
    OrgId ⊕ PersonId → Option IdentityRequirement
  | .inl org => scope.registrationIn.map (.organizationRegistration org)
  | .inr person => scope.nationalityOf.map (.nationality person)

/-- AI: Propositional interpretation when the two identity relations are supplied. -/
@[legal_auxiliary "AI: Evaluates supplied identity relations; does not independently define a legal restriction."]
def ActorIdentityScope.eligible (scope : ActorIdentityScope)
    (registration : OrganizationRegistration) (nationality : Nationality)
    (actor : OrgId ⊕ PersonId) : Prop :=
  match scope.requirement actor with
  | none => True
  | some requirement => requirement.holds registration nationality

/-- AI: Evaluate the selected identity requirement at the fact instant.
Missing or conflicting evidence leaves a condition to verify, not a refusal. -/
@[legal_auxiliary "AI: Interprets evidence at the given instant; makes no legal rule or factual assertion."]
def ActorIdentityScope.conditionAtInstant (scope : ActorIdentityScope)
    (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) (actor : OrgId ⊕ PersonId) : ScopeCondition IdentityRequirement :=
  match scope.requirement actor with
  | none => .established
  | some requirement =>
    let status := match requirement with
      | .organizationRegistration org jurisdiction =>
        history.registrationAt readingApplies org jurisdiction instant
      | .nationality person country => history.nationalityAt readingApplies person country instant
    match status with
    | .established => .established
    | .negated => .excluded
    | .undetermined => .requires requirement

/-- AI: Both recorded and interpretive evidence must have an admissible source
at the queried instant. Missing or excluded evidence stays undetermined. -/
@[legal_auxiliary "AI: Check the source of a recorded registration or nationality as well as interpretive evidence."]
def ActorIdentityScope.verifiedConditionAt (scope : ActorIdentityScope)
    (history : IdentityHistory Instant Source) (sourceValid : Source → Instant → Bool)
    (instant : Instant) (actor : OrgId ⊕ PersonId) : ScopeCondition IdentityRequirement :=
  let sourceAllowed := fun basis : PropertyBasis Source =>
    match basis with
    | .recorded source => sourceValid source instant
    | .interpreted _ => true
  scope.conditionAtInstant
    { nationality := history.nationality.filter (sourceAllowed ∘ TemporalRelation.basis)
      registration := history.registration.filter (sourceAllowed ∘ TemporalRelation.basis) }
    (fun reading t => sourceValid reading.source t) instant actor

/-- AI: Evidence for a subject in an observed event. The source and time constrain
the assessment; the event itself is supplied by the law's caller. -/
@[legal_auxiliary "AI: Generic subject evidence, not a statutory act or legal conclusion"]
structure DatedActorObservation (Instant Event Source : Type) where
  actor : OrgId ⊕ PersonId
  event : Event
  instant : Instant
  clock : CnLaw.TemporalValidity.EditionClock Instant
  history : IdentityHistory Instant Source
  sourceValid : Source → Instant → Bool

def DatedActorObservation.condition (observation : DatedActorObservation Instant Event Source)
    (scope : ActorIdentityScope) : ScopeCondition IdentityRequirement :=
  scope.verifiedConditionAt observation.history observation.sourceValid observation.instant observation.actor

end CnLaw.Semantics.Shared.LegalIdentityRelations
