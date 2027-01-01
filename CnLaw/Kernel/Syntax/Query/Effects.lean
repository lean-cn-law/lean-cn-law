import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates
import CnLaw.Kernel.Syntax.Query.Evidence.Member

/-! Observation of legal effects and reusable structured action relations. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- Run one source rule for the directly selected objects. The case scope
and classification are shared; a qualification must be observed separately
for every object. Keep the effect even when an observation is unresolved. -/
def Observation.qualifiedMembers
    (rule : RulePair.Rule (FactStatus × Classification × FactStatus) Effect FactStatus)
    (members : List ObjectId) (qualification : ObjectId)
    (scope : FactStatus) (classification : Classification) (observe : ObjectId → ObjectId → FactStatus) :
    List (Effect × ObjectId × FactStatus) :=
  members.map fun member =>
    (rule.effect, member, rule.activeStatus (scope, classification,
      Observation.read (qualification, member) observe))

/-- A classified action has a recipient and may concern a separate object.
The recipient is not an automatic interpretation of every nominal modifier;
a collection explicitly selects this common legal member type. -/
structure Observation.ClassifiedAction where
  action : ObjectId
  recipient : ObjectId
  detail : Option ObjectId
  deriving DecidableEq

instance : Coe (ObjectId × ObjectId) Observation.ClassifiedAction :=
  ⟨fun (action, recipient) => ⟨action, recipient, none⟩⟩

/-- A qualified object is already interpreted by its own nominal model.
In the explicitly classified action reading its attributed recipient supplies
the class and the focal object remains the independent detail. -/
instance : Coe (ObjectId × Objects.PropertyAttribution ObjectId ObjectId)
    Observation.ClassifiedAction :=
  ⟨fun (action, target) => ⟨action, target.property, some target.subject⟩⟩

instance : Observation Observation.ClassifiedAction
    (ObjectId → ObjectId → Option ObjectId → FactStatus) where
  read member evidence := evidence member.action member.recipient member.detail

/-- An observed action governing source-ordered groups of named members. -/
structure Observation.Grouped where
  action : ObjectId
  groups : List (ObjectId × List ObjectId)

def Observation.Grouped.members (model : Observation.Grouped) : List (ObjectId × ObjectId) :=
  model.groups.flatMap fun (group, members) => members.map fun member => (member, group)

def Observation.Grouped.forParty (model : Observation.Grouped) (party : ObjectId)
    (scope : FactStatus) (actual : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus) :=
  Observation.forMembers (Observation.partyScope scope party actual) model.members
    (fun (member, group) => (member, (model.action, group, member))) evidence

/-- Source interpretation is an independent precondition of assessment.
Even conclusive case evidence cannot supply a missing interpretation. -/
abbrev Observation.onReading (supported : Bool) (assessment : FactStatus) : FactStatus :=
  (CompiledCondition.fact.underReading supported).evaluate assessment

/-- The selected universal reading licenses this assessment. An unsupported
quantifier leaves it unresolved even when the evidence could decide the case. -/
abbrev Observation.onUniversal (quantifier : LegalModel.ScopeQuantifier)
    (assessment : FactStatus) : FactStatus :=
  Observation.onReading (quantifier == .universal) assessment

/-- The two identifiers follow the evidence interface's argument order.
Bind them once across the independent observations of that occurrence. -/
def Observation.inOccurrence [Observation (First × ObjectId × Args) Reader]
    (context : First × ObjectId) (keys : Args) (evidence : Reader) : FactStatus :=
  Observation.read (context.1, context.2, keys) evidence

/-- Read the classification and dated record for the same subject.
Keep both observations independent so the consuming rule can evaluate them
in its own scope. -/
abbrev Observation.subjectFactsAt
    [Observation (ObjectId × Class) ClassReader]
    [Observation (Time × ObjectId × Key) RecordReader]
    (category : Class) (key : Key)
    (instant : Time) (subject : ObjectId) (scope : FactStatus)
    (classify : ClassReader) (record : RecordReader) : FactStatus × FactStatus × FactStatus :=
  (scope, Observation.read (subject, category) classify,
    Observation.inOccurrence (instant, subject) key record)

/-- Evaluate the selected rule for each source member. Membership and evidence
operands can depend on its actual effect. -/
abbrev Observation.memberStatuses (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (facts : Effect → Member → Facts) :
    List (Effect × Member × FactStatus) :=
  (members rule.effect).map fun member => (rule.effect, member, rule.activeStatus (facts rule.effect member))

/-- Each member has its own applicability and raw evidence. The binding
supplies the same operands to both queries. -/
def Observation.assessMembers [Observation Args Reader]
    (members : List Member) (bind : Member → Key × Args)
    (applicable : Member → Args → FactStatus) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  members.map fun member =>
    let (key, args) := bind member
    (key, applicable member args, Observation.read args performed)

/-- A rule can establish the same applicability for multiple members while
performance evidence remains specific to each member. -/
abbrev Observation.assessSharedRule [Observation Args Reader]
    (rule : RulePair.Rule Facts Effect FactStatus) (facts : Facts)
    (members : List Member) (bind : Member → Key × Args) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  let applies := rule.activeStatus facts
  Observation.assessMembers members bind (fun _ _ => applies) performed

/-- Assess source-ordered actions. The binding gives each reported member its
own ordered evidence operands. Applicability and raw observation remain
separately available. -/
def Observation.actionsBy [Observation Args Reader]
    (actions : List Member) (scope : FactStatus) (bind : Member → Key × Args)
    (basis : Option Reader) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  Observation.assessMembers actions bind
    (fun _ args => scope.and (basis.elim .established (Observation.read args))) performed

def Observation.eventActionsBy [Observation (ObjectId × ObjectId × Args) Reader]
    (actions : List Member) (context : ObjectId × ObjectId) (scope : FactStatus)
    (bind : Member → Key × Args) (basis : Option Reader) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  Observation.actionsBy actions scope
    (fun action =>
      let (key, args) := bind action
      (key, context.1, context.2, args)) basis performed

def Observation.eventActions [Observation (ObjectId × ObjectId × Args) Reader]
    (actions : List Args) (context : ObjectId × ObjectId) (scope : FactStatus)
    (basis : Option Reader) (performed : Reader) :
    List (Args × FactStatus × FactStatus) :=
  Observation.eventActionsBy actions context scope (fun action => (action, action)) basis performed

/-- Compose an explicitly modeled normative kind with the existing typed
focal object. No author-side repetition of that object is needed. -/
instance : PhraseComposition ObjectId NKind (NKind × ObjectId) :=
  ⟨fun object kind => (kind, object)⟩

/-- A modality governs the action and its object. Keep one target as a
singleton so the same query can inspect each member of a coordination. -/
instance : PhraseComposition NKind (ObjectId × List ObjectId)
    (RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) where
  apply kind act := scopedRule (kind, act)

instance : PhraseComposition NKind (ObjectId × ObjectId)
    (RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) where
  apply kind act := PhraseComposition.apply kind (act.1, [act.2])

/-- An explicit modality on a predicate with a unique object subject.
    Keep qualifications in the effect, independent of actor matching. -/
instance : PhraseComposition (ObjectId × Actions × Target) NKind
    (RulePair.Rule (FactStatus × ObjectId) (NKind × Actions × Target) FactStatus) where
  apply args kind := scopedRule (kind, args.2.1, args.2.2) fun who =>
    FactStatus.ofBool (who == args.1)

namespace RelationClaims

structure RelationalModifier where
  reference : SourcePredicateFrame
  orientation : Orientation
  key : ObjectId
  deriving BEq

abbrev QualifiedObject := Objects.PropertyAttribution ObjectId RelationalModifier

instance : PhraseComposition ObjectId RelationalModifier QualifiedObject :=
  ⟨Objects.PropertyAttribution.mk⟩

/-- Merge observations of one proposition. Reversal is not an extra premise.
Silence adds no evidence and conflicting observations fail closed. -/
def qualification (target : QualifiedObject)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  let p := target.property
  match (p.reference.singleBindingAt? .obl).bind (·.value) with
  | none => .undetermined
  | some reference =>
    p.orientation.observation (observe target.subject p.key reference)
      (observe reference p.key target.subject)

/-- A modifier restricts the object of performance. It cannot switch the
duty off. Action observations are distinct from complete performance. -/
abbrev performance (rule : RulePair.Rule Facts (NKind × List ObjectId × QualifiedObject) FactStatus)
    (facts : Facts) (actions : ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus)
    (requirements : QualifiedObject → List FactStatus := fun _ => []) :=
  let (kind, steps, target) := rule.effect
  let due := if kind == NKind.duty then rule.activeStatus facts else FactStatus.undetermined
  let observations := steps.map fun step => (step, due.and (actions step target.subject))
  let standard := due.and ((requirements target).foldr FactStatus.and (qualification target observe))
  (due, observations, standard, standard.and (FactStatus.all (observations.map Prod.snd)))

/-- Evaluate alternatives separately before aggregating their effects. The
observation of one action cannot establish performance of another. -/
def actionStatuses (actions : List Action)
    (combine onExercise : FactStatus → FactStatus → FactStatus)
    (applies performed : Action → FactStatus) : FactStatus × FactStatus :=
  let observe := fun action =>
    let allowed := applies action
    (allowed, onExercise allowed (performed action))
  match actions.map observe with
  | [] => (FactStatus.negated, FactStatus.negated)
  | first :: rest =>
    rest.foldl (fun summary (allowed, due) =>
      (combine summary.1 allowed, combine summary.2 due)) first

def actionConclusions (actions : List Action) (authorization : Authorization)
    (consequence : Consequence) (target : Target)
    (combine onExercise : FactStatus → FactStatus → FactStatus)
    (applies performed : Action → FactStatus) :
    (Authorization × FactStatus) × (Consequence × Target × FactStatus) :=
  let (allowed, triggered) := actionStatuses actions combine onExercise applies performed
  ((authorization, allowed), (consequence, target, triggered))

end RelationClaims

end CnLaw.Syntax
