import Lean.Data.Name
import CnLaw.Kernel.Normative.RulePair

/-! Shared condition algebra for legal norm generation and case evaluation. -/
namespace CnLaw.Syntax

open CnLaw.Organization

/-- A checked condition grouping; interpretation selects its operation. -/
inductive ConditionGrouping where
  | all | any | not (operand : ConditionGrouping)
  deriving DecidableEq, Repr

inductive ConditionError where
  | invalidScope | incompatibleEffects
  | missingRoot | missingOperand | ungroupedOperands | nonLeafOperand
  | unresolvedInput (key : Lean.Name) | duplicateInput
  deriving DecidableEq, Repr

open CnLaw.Organization in
/-- A source fact may be evaluated against any evidence context. Missing facts stay unknown. -/
structure CompiledCondition (Facts : Type) (Result : Type := FactStatus) (Input : Type := Lean.Name) where
  evaluate : Facts → Result
  inputs : List Input

open CnLaw.Organization in
/-- One three-valued operation for the realized tree and for rules
generated while elaborating that tree. Negation covers the entire group. -/
def ConditionGrouping.evaluate (group : ConditionGrouping)
    (first : FactStatus) (rest : List FactStatus) : FactStatus :=
  match group with
  | .not inner => (inner.evaluate first rest).not
  | .all => rest.foldl FactStatus.and first
  | .any => rest.foldl FactStatus.or first

/-- A source condition is immutable first-order data. A grouping reading
can therefore be compared symbolically without re-evaluating the selected
archive or enumerating any factual domain. -/
inductive ConditionFormula where
  | atom (name : Lean.Name)
  | conjunction (left right : ConditionFormula)
  | disjunction (left right : ConditionFormula)
  | negation (value : ConditionFormula)
  deriving DecidableEq, Repr

namespace ConditionFormula

def evaluate (facts : Lean.Name → FactStatus) : ConditionFormula → FactStatus
  | .atom name => facts name
  | .conjunction a b => (evaluate facts a).and (evaluate facts b)
  | .disjunction a b => (evaluate facts a).or (evaluate facts b)
  | .negation a => (evaluate facts a).not

def group : ConditionGrouping → ConditionFormula → List ConditionFormula → ConditionFormula
  | .all, head, rest => rest.foldl .conjunction head
  | .any, head, rest => rest.foldl .disjunction head
  | .not inner, head, rest => .negation (group inner head rest)

def withException (premise exception : ConditionFormula) : ConditionFormula :=
  .conjunction premise (.negation exception)

private theorem evaluate_conjunction_fold (facts : Lean.Name → FactStatus)
    (head : ConditionFormula) (rest : List ConditionFormula) :
    evaluate facts (rest.foldl .conjunction head) =
      (rest.map (evaluate facts)).foldl FactStatus.and (evaluate facts head) := by
  induction rest generalizing head with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    rfl

private theorem evaluate_disjunction_fold (facts : Lean.Name → FactStatus)
    (head : ConditionFormula) (rest : List ConditionFormula) :
    evaluate facts (rest.foldl .disjunction head) =
      (rest.map (evaluate facts)).foldl FactStatus.or (evaluate facts head) := by
  induction rest generalizing head with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    rfl

/-- Symbolic construction commutes with the original three-valued group
algebra for arbitrary facts and any operand list. -/
theorem evaluate_group (facts : Lean.Name → FactStatus) (operation : ConditionGrouping)
    (head : ConditionFormula) (rest : List ConditionFormula) :
    evaluate facts (group operation head rest) =
      operation.evaluate (evaluate facts head) (rest.map (evaluate facts)) := by
  induction operation with
  | all => exact evaluate_conjunction_fold facts head rest
  | any => exact evaluate_disjunction_fold facts head rest
  | not inner ih =>
    simp only [group, evaluate, ConditionGrouping.evaluate, ih]

theorem evaluate_exception (facts : Lean.Name → FactStatus) (premise exception : ConditionFormula) :
    evaluate facts (withException premise exception) =
      (evaluate facts premise).and (evaluate facts exception).not := rfl

end ConditionFormula

/-- Status and the source observations needed to explain an unresolved
condition. Resolved subgroups contribute no pending premises. -/
structure ConditionAssessment where
  status : FactStatus
  observations : List (Lean.Name × FactStatus)
  pending : List Lean.Name
  deriving BEq

namespace ConditionAssessment

def atom (input : Lean.Name) (status : FactStatus) : ConditionAssessment :=
  ⟨status, [(input,status)], if status == .undetermined then [input] else []⟩

def group (op : ConditionGrouping) (head : ConditionAssessment)
    (rest : List ConditionAssessment) : ConditionAssessment :=
  let status := op.evaluate head.status (rest.map (·.status))
  ⟨status, head.observations ++ rest.flatMap (·.observations),
    if status == .undetermined then head.pending ++ rest.flatMap (·.pending) else []⟩

def withException (premise exception : ConditionAssessment) : ConditionAssessment :=
  group .all premise [group (.not .all) exception []]

/-- An assessment is the same truth algebra with additional observations. -/
theorem group_status (op : ConditionGrouping) (head : ConditionAssessment)
    (rest : List ConditionAssessment) :
    (group op head rest).status = op.evaluate head.status (rest.map (·.status)) := rfl

theorem exception_status (premise exception : ConditionAssessment) :
    (withException premise exception).status = premise.status.and exception.status.not := rfl

end ConditionAssessment

/-- Combine the resolved children of one source node in source order. -/
def CompiledCondition.ofChildren {Facts Result Input Op : Type}
    (applyGroup : Op → Result → List Result → Result) (group : Option Op)
    (parts : List (CompiledCondition Facts Result Input)) :
    Except ConditionError (Option (CompiledCondition Facts Result Input)) :=
  match group, parts with
  | some _, [] => .error .missingOperand
  | some op, first :: rest =>
    .ok (some ⟨fun facts => applyGroup op (first.evaluate facts) (rest.map (·.evaluate facts)),
      first.inputs ++ rest.flatMap (·.inputs)⟩)
  | none, [] => .ok none
  | none, [part] => .ok (some part)
  | none, _ => .error .ungroupedOperands

def ConditionGrouping.combinePair (group : ConditionGrouping) (a b : FactStatus) : FactStatus :=
  group.evaluate a [b]

/-- The caller has already evaluated this input in the selected context.
It may itself be the applicability of a provision with no other conditions. -/
def CompiledCondition.fact : CompiledCondition FactStatus := ⟨id, []⟩

/-- When the premise is another rule, keep its own applicability and
exceptions. The conclusion of the new rule is independent of its effect. -/
def CompiledCondition.ofRule (rule : RulePair.Rule Facts Effect FactStatus) :
    CompiledCondition Facts :=
  ⟨rule.activeStatus, []⟩

/-- Combine observations from independent parts of the same case using
the relation bound to their governing node. Each side keeps its own
evidence type and source keys. -/
def CompiledCondition.combine (left : CompiledCondition A)
    (link : FactStatus → FactStatus → FactStatus) (right : CompiledCondition B) :
    CompiledCondition (A × B) :=
  ⟨fun facts => link (left.evaluate facts.1) (right.evaluate facts.2),
    left.inputs ++ right.inputs⟩

/-- Read a requirement from a larger case without changing its input identities.
The same case can provide distinct evidence for the main plan and its exception. -/
def CompiledCondition.contramap {Result Input : Type} (plan : CompiledCondition Facts Result Input) (read : Case → Facts) :
    CompiledCondition Case Result Input :=
  ⟨plan.evaluate ∘ read, plan.inputs⟩

/-- Both observations must be made in the same context. The caller
provides a single case reader, already scoped to the event and parties. -/
def CompiledCondition.sameCase (left : CompiledCondition Facts)
    (link : FactStatus → FactStatus → FactStatus) (right : CompiledCondition Facts) :
    CompiledCondition Facts :=
  (left.combine link right).contramap fun facts => (facts, facts)

/-- Combine a separately observed fact with a requirement. Use the same
operation as the tree, with the original nesting and three-valued logic. -/
def CompiledCondition.prepend (plan : CompiledCondition Facts) (group : ConditionGrouping) :
    CompiledCondition (FactStatus × Facts) :=
  CompiledCondition.fact.combine group.combinePair plan

/-- Refine the first observation by its bound binary relation. Keep the
remaining observations in their existing order, without regrouping them or
introducing a new source condition. -/
def CompiledCondition.splitFirst (plan : CompiledCondition (FactStatus × Facts))
    (link : FactStatus → FactStatus → FactStatus) :
    CompiledCondition (FactStatus × FactStatus × Facts) :=
  plan.contramap fun facts => (link facts.1 facts.2.1, facts.2.2)

/-- Supply evidence for the actual bound participant in this interpretation.
The caller still controls time, identity and the observation itself. -/
def CompiledCondition.atNode {α : Type} (plan : CompiledCondition Facts) (node : α) :
    CompiledCondition (α → Facts) :=
  plan.contramap fun observe => observe node

/-- Evaluate the same plan at each selected member. Only the bound
interpretation determines how to combine the resulting observations. -/
def CompiledCondition.atNodes {α : Type} (plan : CompiledCondition Facts)
    (nodes : List α) (reduce : List FactStatus → FactStatus) :
    CompiledCondition (α → Facts) :=
  ⟨fun observe => reduce (nodes.map fun key => (plan.atNode key).evaluate observe), plan.inputs⟩

/-- Restrict any compiled requirement to a separately established scope.
Preserve the operand identities and keep the actual evidence as the second
input. Scope alone cannot establish that evidence. -/
def CompiledCondition.withScope (plan : CompiledCondition Facts) :
    CompiledCondition (FactStatus × Facts) :=
  plan.prepend .all

/-- A plan may require a particular interpretation of its source. When
that reading is unavailable, its facts cannot decide the question. Keep
the input identities for review without claiming the rule is inapplicable. -/
def CompiledCondition.underReading (plan : CompiledCondition Facts) (supported : Bool) :
    CompiledCondition Facts :=
  if supported then plan else { plan with evaluate := fun _ => .undetermined }

/-- Apply the effect selected by the interpretation to the compiled
condition. Scope, actor and case checks come from the same observation.
An absent exception clause imposes no block. A declared exception is
evaluated in exactly the same context, preserving unresolved evidence. -/
def CompiledCondition.toRule (plan : CompiledCondition Facts)
    (effect : Effect) (scope : Facts → List FactStatus := fun _ => [])
    (exceptionPlan : Option (CompiledCondition Facts) := none) :
    RulePair.Rule Facts Effect FactStatus where
  applies facts := (scope facts).foldr FactStatus.and (plan.evaluate facts)
  blocked facts := match exceptionPlan with
    | none => .negated
    | some plan => plan.evaluate facts
  effect := effect

/-- A scoped effect has one observation of its own validity. A further
requirement is interpreted in the supplied case, never in the source's
default case. Exceptions share that case and retain unknown observations. -/
def ruleFor (effect : Effect) (requirement : Facts → FactStatus := by exact id)
    (exception : Option (Facts → FactStatus) := none) :
    RulePair.Rule Facts Effect FactStatus :=
  (CompiledCondition.fact.contramap requirement).toRule effect
    (exceptionPlan := exception.map (fun read => CompiledCondition.fact.contramap read))

/-- The first slot is reserved for source and party scope. The remaining
case may be a fact, a typed node lookup or an independently grouped relation. -/
def scopedRule (effect : Effect) (requirement : Facts → FactStatus := by exact id) :
    RulePair.Rule (FactStatus × Facts) Effect FactStatus :=
  ruleFor effect fun facts => facts.1.and (requirement facts.2)

end CnLaw.Syntax
