import CnLaw.Kernel.Syntax.Source.Query.Validation
import CnLaw.Kernel.Syntax.Query.Evidence

/-! Source queries: contracts. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- Check the complete declared reference path against the selected target
query, including each actual source edition. Equal endpoint values or
spellings do not imply equal source occurrences. -/
def SourceQuery.referencesExactly (query target : SourceQuery Component Value) : Bool :=
  match query.reference, (query.withReference target).reference with
  | some actual, some expected =>
    actual.name == expected.name && actual.reading.source == expected.reading.source &&
      actual.selectedProvision == expected.selectedProvision &&
      actual.path.map (fun (name, reading) => (name, reading.source)) ==
        expected.path.map (fun (name, reading) => (name, reading.source)) &&
      query.hasSelectedProvision && target.hasSelectedProvision &&
      query.tree.matchesReading query.reading && target.tree.matchesReading target.reading
  | _, _ => false

/-- A caller selects a factual case contract, not a source wiring
procedure. The ordinary and shared-member evaluations use the same
source rule and its actual node identity. -/
class SourceQueryEvaluation (Value Case : Type) (Result : outParam Type) where
  evaluate {Component : Type u} : SourceQuery Component Value → Case → Result
  localOccurrence : Bool := false

/-- A malformed source is not an adverse observation. Each result domain
retains its existing invalid-source or unknown outcome. -/
class SourceQueryFailure (Result : Type) where
  invalidSource : Result

instance : SourceQueryFailure (Except ConditionError Result) where
  invalidSource := .error .invalidScope

instance : SourceQueryFailure (Except SyntaxSelectionError Result) where
  invalidSource := .error .invalidCandidateTree

instance : SourceQueryFailure (Option Result) where
  invalidSource := none

def SourceQuery.evaluate (query : SourceQuery Component Value) (facts : Case)
    [SourceQueryEvaluation.{u} Value Case Result] [SourceQueryFailure Result] : Result :=
  let selected := if SourceQueryEvaluation.localOccurrence (Value := Value) (Case := Case) then query else query.resolved
  if query.hasSelectedProvision && selected.hasSelectedProvision then
    SourceQueryEvaluation.evaluate selected facts
  else SourceQueryFailure.invalidSource

theorem SourceQuery.evaluate_wrongProvision (query : SourceQuery Component Value) (facts : Case)
    [SourceQueryEvaluation.{u} Value Case Result] [SourceQueryFailure Result]
    (invalid : query.hasSelectedProvision = false) :
    query.evaluate facts = SourceQueryFailure.invalidSource := by
  simp [SourceQuery.evaluate,invalid]

structure RuleCase (Facts : Type) where
  scope : FactStatus
  facts : Facts

instance [ConditionEvidence.{u} Facts Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      (RuleCase Facts) (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := query.tree.queryRule query.model query.field
    facts.scope facts.facts (agreement := none)

/-- A case with one actual shared grammatical subject and independently
observed local conditions. Named evidence separates the two providers even
when they happen to have the same Lean function type. -/
structure SubjectRuleCase (Facts : Type) where
  scope : FactStatus
  subject : ObjectId → FactStatus
  localFacts : Facts

/-- Rule generation and query use exactly the same certified subject-aware
condition compiler. Neither the actor nor local operand keys are supplied
by the author or reconstructed in the case adapter. -/
instance [ConditionEvidence.{u} Facts] :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × ((ObjectId → FactStatus) × Facts)) Effect FactStatus)
      (SubjectRuleCase Facts) (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := query.tree.queryRule query.model query.field
    facts.scope (facts.subject, facts.localFacts)
    (evidence := ConditionEvidence.withSubject (inferInstance : ConditionEvidence Facts))
    (agreement := none)

/-- Actual grammatical roles that may introduce independent condition evidence. -/
def conditionArgumentRoles : List UD.DepRel := [.nsubj, .csubj, .obj, .iobj, .obl, .advmod, .advcl]

/-- A case provider may distinguish facts by their actual dependency role.
The compiler still resolves the actual typed condition object and occurrence;
there is no author-supplied table of node names or positional operands. -/
structure RoleConditionEvidence where
  observe : UD.DepRel → ObjectId → FactStatus

instance : ConditionEvidence RoleConditionEvidence (ObjectId → FactStatus) where
  reader source _ key := do
    let bound ← (source.boundCondition key).toOption
    let (role, address) ← source.conditionAttachment? key conditionArgumentRoles
    source.checkConditionArgument? key role address
    return fun facts => facts.observe role bound.object
  input source _ observations := source.objectObservationInput observations

def RoleConditionEvidence.subjectAndTrigger (subject trigger : ObjectId → FactStatus) :
    RoleConditionEvidence :=
  ⟨fun role => match role with
    | .nsubj | .csubj => subject
    | .advmod | .advcl => trigger
    | _ => fun _ => .undetermined⟩

/-- Use the same generated rule query when a case supplies subject and
local trigger facts through separate evidence providers. -/
def SourceQuery.subjectTriggerStatus
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (scope : FactStatus) (subject trigger : ObjectId → FactStatus) : Except ConditionError FactStatus :=
  (query.evaluate (RuleCase.mk scope (RoleConditionEvidence.subjectAndTrigger subject trigger))).map (·.status)

/-- Paired evidence has a certified source map. Keeping this case result
as a status retains the existing kernel proof for arbitrary providers,
rather than rechecking applicability by a decision on supplied facts. -/
structure PairedRuleCase where
  scope : FactStatus
  observe : ObjectId → ObjectId → FactStatus

instance :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus)
      PairedRuleCase (Except ConditionError FactStatus) where
  evaluate query facts :=
    if valid : (query.tree.matchesReading query.reading &&
        (query.tree.pairedObjectBindings (sourceNode query.name)).toOption.isSome) = true then
      .ok (query.tree.derivePairedQuery query.model query.field facts.scope valid facts.observe)
    else .error .invalidScope

/-- Once the static source map is certified by the kernel, the public
evaluation is definitionally the same observed rule. Proofs about all case
facts need not normalize an entire structural error branch. -/
private theorem checkedAnd {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem SourceQuery.evaluatePaired_eq
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (facts : PairedRuleCase)
    (valid : ((query.hasSelectedProvision && query.resolved.hasSelectedProvision) &&
      (query.resolved.tree.matchesReading query.resolved.reading &&
       (query.resolved.tree.pairedObjectBindings (sourceNode query.resolved.name)).toOption.isSome)) = true) :
    query.evaluate facts = .ok
      (query.resolved.tree.derivePairedQuery query.resolved.model query.resolved.field facts.scope
        (checkedAnd valid).2 facts.observe) := by
  have origins := (checkedAnd valid).1
  have source := (checkedAnd valid).2
  change (if query.hasSelectedProvision && query.resolved.hasSelectedProvision then
    (if h : (query.resolved.tree.matchesReading query.resolved.reading &&
      (query.resolved.tree.pairedObjectBindings (sourceNode query.resolved.name)).toOption.isSome) = true then
        Except.ok (query.resolved.tree.derivePairedQuery query.resolved.model query.resolved.field facts.scope h facts.observe)
      else Except.error ConditionError.invalidScope) else Except.error ConditionError.invalidScope :
        Except ConditionError FactStatus) = _
  rw [ite_eq_left origins,dite_eq_left source]

/-- The authority of a selected content clause is the overt subject of
its actual governing verb. A relative, adverbial or other unmodeled
attachment cannot inherit an outer authority. -/
private def SourceQuery.governingSubject? (query : SourceQuery Component Value) : Option ObjectId := do
  let some (path, _, _) := (query.tree.ruleOccurrence (sourceNode query.name)).toOption | none
  let some clause := query.tree.enclosingClauseAt? path | none
  if clause.depth == 0 then return ← ClauseTree.subjectObject? query.tree clause
  let some selected := query.tree.subtreeAt clause | none
  guard (selected.value.cat.dependency == some .ccomp || selected.value.cat.dependency == some .xcomp)
  let parentPath : GornAddress := ⟨clause.toList.dropLast⟩
  let some parent := query.tree.subtreeAt parentPath | none
  guard (parent.value.cat.linguistic == some (.lex .VERB))
  let some outer := query.tree.enclosingClauseAt? parentPath | none
  ClauseTree.subjectObject? query.tree outer

/-- The actual party and independently assessable case observations.
The source's stipulated authority is resolved from the clause, never supplied
by the author of the query or guessed from an identity spelling. -/
structure ScopedAuthorityCase where
  scope : FactStatus
  party : ObjectId
  evidence : ScopedPredicateEvidence

instance :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus)
      ScopedAuthorityCase (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := do
    let some authority := query.governingSubject? | throw .invalidScope
    query.tree.queryRule query.model query.field
      (Observation.partyScope facts.scope authority facts.party) facts.evidence (agreement := none)

/-- A typed action case selects facts about its own actor, action and
matter. The actual rule already supplies the allowed tuples. -/
structure RelationActionCase (Actor Action Matter : Type) where
  actor : Actor
  action : Action
  matter : Matter
  facts : Matter → ObjectId → FactStatus

structure DatedRelationActionCase (Instant : Type) where
  evidence : RelationClaims.EvidenceAt Instant
  action : RelationClaims.ActionCase

private def SourceQuery.hasRuleSource (query : SourceQuery Component Value) : Bool :=
  query.tree.matchesReading query.reading && (query.tree.ruleOccurrence (sourceNode query.name)).isOk

instance [BEq Actor] [BEq Action] [BEq Matter] :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × Actor × List (Action × Matter × Qualifiers)) FactStatus)
      (RelationActionCase Actor Action Matter) (Except ConditionError (Option FactStatus)) where
  evaluate query facts :=
    if query.hasRuleSource then
      .ok (RelationClaims.inScope query.value facts.actor facts.action facts.matter facts.facts)
    else .error .invalidScope

/-- A concrete source proof lets the kernel reduce arbitrary case facts
without repeatedly normalizing the source check. -/
theorem SourceQuery.evaluateRelation_eq [BEq Actor] [BEq Action] [BEq Matter]
    (query : SourceQuery Component
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × Actor × List (Action × Matter × Qualifiers)) FactStatus))
    (facts : RelationActionCase Actor Action Matter)
    (valid : ((query.hasSelectedProvision && query.resolved.hasSelectedProvision) && query.resolved.hasRuleSource) = true) :
    query.evaluate facts = .ok (RelationClaims.inScope query.resolved.value facts.actor facts.action facts.matter facts.facts) := by
  have origins := (checkedAnd valid).1
  have source := (checkedAnd valid).2
  change (if query.hasSelectedProvision && query.resolved.hasSelectedProvision then
    (if query.resolved.hasRuleSource then _ else _) else _) = _
  simp [origins,source]

instance :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × ObjectId × List (ObjectId × ObjectId × Qualifiers)) FactStatus)
      (DatedRelationActionCase Instant) (Except ConditionError (Option FactStatus)) where
  evaluate query facts :=
    if query.hasRuleSource then .ok (RelationClaims.inScopeAt query.value facts.evidence facts.action)
    else .error .invalidScope

/-- A model question asks for the selected source model itself, before
any case-specific facts are supplied. The same entry supports other
typed structural and legal case evaluations. -/
inductive SourceModelCase where
  | selected

instance : SourceQueryEvaluation.{u} (LegalModel Model) SourceModelCase
    (Except ConditionError (LegalModel Model)) where
  localOccurrence := true
  evaluate query
    | .selected =>
      if query.tree.matchesReading query.reading && query.value.reading.source == query.reading.source then
        .ok query.value
      else .error .invalidScope

/-- Select an existing competing interpretation by its declared key,
not by a caller-reconstructed list of source endpoints. -/
structure SyntaxChoiceCase where
  choice : Option Lean.Name

instance {defaultModel : Model} {observe : Model → Input → Output} :
    SourceQueryEvaluation.{u} (SyntaxModelAlternative defaultModel observe) SyntaxChoiceCase
      (Except SyntaxSelectionError Model) where
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidCandidateTree
    query.selectSyntaxModel facts.choice

end CnLaw.Syntax
