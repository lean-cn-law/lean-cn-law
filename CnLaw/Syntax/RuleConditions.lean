import CnLaw.Syntax.SharedAdjunct
import CnLaw.Kernel.Normative.RulePair
import CnLaw.Kernel.Norm
import CnLaw.Syntax.Projection

/-! Compile the explicitly marked part of a realized clause tree.
A lexical spelling, review sentence or mere grammatical edge is not an executable condition. -/
namespace CnLaw.Syntax

open CnLaw.Organization

open Objects (ObjectId)

/-- A prohibition can safeguard a right or constrain a power. The link needs
its own dated evidence. Its absence says nothing about the base rule alone. -/
def RelationClaims.linkedProhibition {Instant Facts : Type}
    (expected : NKind)
    (base : RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId) FactStatus)
    (restriction : Except ConditionError
      (RulePair.Rule Facts (NKind × ObjectId) FactStatus))
    (category : ObjectId)
    (inputs : FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
      (ObjectId → ObjectId → ObjectId → FactStatus) →
      (ObjectId → ObjectId → Objects.ObjectRef → ObjectId → FactStatus) → Facts)
    (evidence : RelationClaims.EvidenceAt Instant) (holder : ObjectId) :
    Except ConditionError (Except FactStatus (ObjectId × (NKind × ObjectId) ×
      (NKind × ObjectId) × (ObjectId → FactStatus))) := do
  let ban ← restriction
  let key : ObjectId ← match expected with
    | .right => pure ⟨"relation.safeguards"⟩
    | .power => pure ⟨"relation.restricts"⟩
    | _ => throw ConditionError.incompatibleEffects
  unless base.effect.1 == expected && ban.effect.1 == .prohibition do
    throw ConditionError.incompatibleEffects
  let scope := if evidence.hasUniqueMeaning base.effect.2 && evidence.hasUniqueMeaning ban.effect.2 then
      ((evidence.answer key [(⟨"role.interest"⟩, base.effect.2),
        (⟨"role.prohibited-action"⟩, ban.effect.2),
        (⟨"role.holder-category"⟩, category)]).map FactStatus.ofBool).getD .undetermined
    else FactStatus.undetermined
  let identity := fun who kind =>
    ((evidence.classificationAt Objects.RelationClaims.identitySystem who kind).map
      FactStatus.ofBool).getD .undetermined
  let observed := fun who event roles action =>
    ((evidence.answer action ((⟨"role.holder"⟩, who) :: (⟨"role.event"⟩, event) :: roles)).map
      FactStatus.ofBool).getD .undetermined
  return (base.conclusion (scope, identity holder category)).map fun interest =>
    (holder, interest, ban.effect, fun event => ban.activeStatus (inputs scope holder event identity
      (fun who e => observed who e [])
      (fun who e org => match org with
        | .category system kind => observed who e
            [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)]
        | .object id => observed who e [(⟨"role.authorityObject"⟩, id)]
        | .unidentified => fun _ => .undetermined)))

def ConditionGrouping.combinePair (group : ConditionGrouping) (a b : FactStatus) : FactStatus :=
  group.evaluate a [b]

/-- A distributive modifier is a condition of the group directly governing
it. Reuse the same occurrence paths as the sentence projection. A marker
buried inside a single conjunct cannot govern the other members. -/
private def ClauseTree.validConditionScopes (tree : ClauseTree Component) : Bool := Id.run do
  let scopes := tree.positionedSubtrees.filterMap fun (path, part) =>
    if let .phrase c .adjunction := part.value then
      if c.conditionInput.isSome then
        some path.toList
      else none
    else none
  if scopes.isEmpty then return true
  let some projected := tree.layout.tree? (tree.components.map (·.text)) | return false
  let edges := projected.sharedAdjunctAttachments
  return scopes.all fun path =>
    !path.isEmpty &&
    (tree.subtreeAt ⟨path.dropLast⟩).any (·.value.cat.conditionGrouping.isSome) &&
    edges.any (fun edge => edge.source == path && edge.distribution == .distributive)

/-- The authoring pass resolves the default conjunction at its own
scope. Do not group independent rules when inspecting the resulting tree. -/
private def ClauseTree.foldOperands (tree : ClauseTree Component)
    (combine : ConditionGrouping → Result → List Result → Result)
    (fact : ClauseCategory Component → Lean.Name → Option (Facts → Result))
    (subject : Option (Lean.Name × ClauseTree Component) := none) :
    Except ConditionError (CompiledCondition Facts Result) := do
  unless tree.validConditionScopes do throw .invalidScope
  let compile := fun (part : ClauseTree Component) => part.fold fun label children => do
    let resolved : List (Option (CompiledCondition Facts Result)) ← children.mapM id
    let parts := resolved.filterMap id
    if let some (.conditional, support, focus) := label.cat.link then
      let (some i, some j) := (support, focus) | throw .invalidScope
      unless i != j && j < resolved.length && parts.length == 1 &&
          (resolved[i]?).any Option.isSome do throw .invalidScope
    let note := label.cat.note
    let group := label.cat.conditionGrouping
    if let some name := label.cat.conditionInput then
      if let .phrase _ .adjunction := label then
        -- The scope and its one typed word are the same input. Consume
        -- the already resolved fact once, only inside its own modifier.
        let [part] := parts | throw .nonLeafOperand
        unless group.isNone && part.inputs == [name] &&
            note.any (·.adjunctDistribution == .distributive) do throw .invalidScope
        return some part
      unless (label.terminal?.isSome || label.cat.fields.contains name) && parts.isEmpty && group.isNone do
        throw .nonLeafOperand
      let some resolve := fact label.cat name | throw (.unresolvedInput name)
      return some ⟨resolve, [name]⟩
    CompiledCondition.ofChildren combine group parts
  let localPlan ← compile tree
  let compiled ← match subject with
    | none => pure localPlan
    | some (key, owner) => do
      unless owner.validConditionScopes do throw .invalidScope
      let some shared ← compile owner | throw .missingOperand
      unless shared.inputs == [key] do throw .invalidScope
      CompiledCondition.ofChildren combine (some .all) (shared :: localPlan.toList)
  match compiled with
  | none => throw .missingRoot
  | some condition =>
      unless condition.inputs.eraseDups.length == condition.inputs.length do throw .duplicateInput
      return condition


private def ClauseTree.compileOperands (tree : ClauseTree Component)
    (fact : ClauseCategory Component → Lean.Name → Option (Facts → FactStatus)) :
    Except ConditionError (CompiledCondition Facts) :=
  tree.foldOperands ConditionGrouping.evaluate fact

/-- A selected effect, its original condition scope and the observations
on this case. Pending keys point back into the tree; they do not form a
conjunction. In particular an unresolved disjunction stays a disjunction. -/
structure ConditionalConclusion (Effect : Type) where
  candidate : LegalModel Effect
  field : Lean.Name
  path : GornAddress
  subject : Option (GornAddress × Lean.Name)
  scope : FactStatus
  exception : FactStatus
  observations : List (Lean.Name × FactStatus)
  pending : List Lean.Name
  status : FactStatus

/-- Resolve a shared subject in the clause that actually owns this predicate.
A nominal head outside a relative clause cannot fill its subject slot. -/
private def ClauseTree.subjectFor (tree : ClauseTree Component) (path : GornAddress)
    (part : ClauseTree Component) : Except ConditionError (Option (GornAddress × Lean.Name)) := do
  let some key := part.value.cat.conditionSubject | return none
  let some clause := tree.enclosingClauseAt? path | throw .invalidScope
  let some args := tree.argumentsAt? clause | throw .invalidScope
  let [(role, address)] := args.filter (fun arg => arg.1 == .nsubj || arg.1 == .csubj) |
    throw .invalidScope
  let some owner := tree.subtreeAt address | throw .invalidScope
  let isClause := owner.value.cat.linguistic == some .S
  if isClause != (role == .csubj) then throw .invalidScope
  let scope := if isClause then address else clause
  unless owner.positionedSubtrees.any (fun (offset, node) =>
    node.value.cat.conditionInput == some key &&
      tree.enclosingClauseAt? (address * offset) == some scope) do throw .invalidScope
  return some (address, key)

/-- Locate the rule and its grammatical subject in one source realization.
Used by both rule construction and lookup of the returned condition source. -/
private def ClauseTree.ruleOccurrence (tree : ClauseTree Component) (name : Lean.Name) :
    Except ConditionError (GornAddress × ClauseTree Component × Option (GornAddress × Lean.Name)) := do
  let some (path, part) := tree.fieldOccurrence? name | throw .missingRoot
  match tree.subjectFor path part with
  | .ok subject => return (path, part, subject)
  | .error problem => throw problem

/-- Resolve on the selected realization only. A path alone does not
identify a condition across editions. The chosen reading stays on the candidate. -/
def ConditionalConclusion.conditions? (answer : ConditionalConclusion Effect)
    (model : LegalModel Model) (tree : ClauseTree Component) :
    Option (ClauseTree Component) := do
  if answer.candidate.reading.source != model.reading.source ||
      String.join (tree.components.map (·.text)) != model.reading.source.quotation then none
  else
    let .ok (path, part, subject) := tree.ruleOccurrence answer.field | none
    if path == answer.path && subject == answer.subject then some part else none

/-- Only established effects may be used without their requirements. -/
def ConditionalConclusion.established? (answer : ConditionalConclusion Effect) :
    Option (LegalModel Effect) :=
  if answer.status == .established then some answer.candidate else none

private structure Assessment where
  status : FactStatus
  observations : List (Lean.Name × FactStatus)
  pending : List Lean.Name

private def Assessment.group (op : ConditionGrouping) (head : Assessment)
    (rest : List Assessment) : Assessment :=
  let status := op.evaluate head.status (rest.map (·.status))
  ⟨status, head.observations ++ rest.flatMap (·.observations),
    if status == .undetermined then head.pending ++ rest.flatMap (·.pending) else []⟩

/-- Bind a source operand to its evidence reader before evaluating a case.
An unsupported role fails resolution even when another branch would suffice. -/
class ConditionEvidence (Facts : Type) (Input : Type := Facts) where
  /-- Adapt the resolved observations to the selected rule, without
  rereading any evidence or guessing an operand from its position. -/
  input : Facts → List (Lean.Name × FactStatus) → Option Input :=
    by exact fun facts _ => some facts
  reader {Component : Type u} : ClauseCategory Component → Lean.Name → Option (Facts → FactStatus)
  orderedKeys : Option (List Lean.Name) := none
  subjectReader : Option (ObjectId → Facts → FactStatus) := none

private def ConditionEvidence.compile {Component : Type u} (binding : ConditionEvidence.{u} Facts Input)
    (tree : ClauseTree Component) (combine : ConditionGrouping → Result → List Result → Result)
    (observe : Lean.Name → FactStatus → Result)
    (subject : Option (Lean.Name × ClauseTree Component) := none) :
    Except ConditionError (CompiledCondition Facts Result) := do
  let shared := subject.map Prod.fst
  if binding.subjectReader.isSome && shared.isNone then throw .invalidScope
  let plan ← tree.foldOperands combine (subject := subject) fun cat key => do
    let read ← match binding.subjectReader with
      | some byIdentity =>
        if shared == some key then byIdentity <$> cat.conditionObject else binding.reader cat key
      | none => binding.reader cat key
    return fun facts => observe key (read facts)
  if let some keys := binding.orderedKeys then
    let expected := if binding.subjectReader.isSome then shared.toList ++ keys else keys
    unless plan.inputs == expected do throw .missingOperand
  return plan

@[instance_reducible] private def ConditionEvidence.ofReaders (readers : List (Lean.Name × (Facts → FactStatus))) :
    ConditionEvidence.{u} Facts where
  reader _ key := readers.lookup key
  orderedKeys := some (readers.map Prod.fst)

@[instance_reducible] def ConditionEvidence.single (name : Lean.Name) (read : Facts → FactStatus) :
    ConditionEvidence.{u} Facts := .ofReaders [(name, read)]

/-- Evidence for a named condition is ordinarily one observation. When
the selected node itself denotes a rule, its existing case type and
applicability determine that observation, including any exception. -/
class ConditionOperand (Value : Type v) (Facts : outParam Type) where
  observe : Value → Facts → FactStatus

instance (priority := low) : ConditionOperand Value FactStatus where
  observe _ := id

instance : ConditionOperand (RulePair.Rule Facts Effect FactStatus) Facts where
  observe := RulePair.Rule.activeStatus

@[instance_reducible] def ConditionEvidence.product (left : ConditionEvidence.{u} A)
    (right : ConditionEvidence.{u} B) : ConditionEvidence.{u} (A × B) where
  reader cat key := match left.reader cat key, right.reader cat key with
    | some read, none => some (fun facts => read facts.1)
    | none, some read => some (fun facts => read facts.2)
    | _, _ => none
  orderedKeys := List.append <$> left.orderedKeys <*> right.orderedKeys

instance : ConditionEvidence (ObjectId → FactStatus) where
  reader category _ := do
    let key ← category.conditionObject
    return fun facts => facts key

/-- Read a coordinated collection using its source keys and bound objects. -/
@[instance_reducible] def ConditionEvidence.objects (keys : List Lean.Name) :
    ConditionEvidence.{u} (ObjectId → FactStatus) where
  reader category key := do
    guard (keys.contains key)
    (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader category key
  orderedKeys := some keys

/-- An identity lookup can supply a single status when the source has
exactly one bound operand. The source, not the caller, identifies it. -/
instance : ConditionEvidence (ObjectId → FactStatus) FactStatus where
  reader := (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader
  input _ observations := match observations with
    | [(_, status)] => some status
    | _ => none

instance : ConditionEvidence ((ObjectId → FactStatus) × (ObjectId → FactStatus)) where
  reader category _ := do
    let key ← category.conditionObject
    match category.dependency with
    | none | some .conj => return fun facts => facts.1 key
    | some .advmod | some .amod => return fun facts => facts.2 key
    | _ => none

/-- A shared subject is resolved by identity on its own source node.
Only the predicate's local slots belong to the positional interface. -/
@[instance_reducible] def ConditionEvidence.withSubject (binding : ConditionEvidence.{u} Facts) :
    ConditionEvidence.{u} ((ObjectId → FactStatus) × Facts) where
  reader cat key := do
    let read ← binding.reader cat key
    return fun facts => read facts.2
  orderedKeys := binding.orderedKeys
  subjectReader := some fun key facts => facts.1 key

/-- A generated sentence projection and its declaration refer to the
same node. Keep the complete sentence namespace. Projections on user
records are left alone. The tree must still contain that exact node. -/
private def sourceNode : Lean.Name → Lean.Name
  | .str (.str (.str sentence "model") "Shape") field => sentence.str field
  | node => node

/-- Resolving the evidence belongs to the selected source and its
reading. It cannot depend on the result we are about to construct. -/
private def ClauseTree.matchesReading (tree : ClauseTree Component) (reading : LegalModel.ConceptReading) : Bool :=
  String.join (tree.components.map (·.text)) == reading.source.quotation

private def ClauseTree.prepareConditions {Component : Type u} (tree : ClauseTree Component)
    (evidence : ConditionEvidence.{u} Facts Input) (name : Lean.Name) :
    Except ConditionError (GornAddress × Option (GornAddress × Lean.Name) ×
      CompiledCondition Facts Assessment) :=
  match tree.ruleOccurrence name with
  | .error problem => .error problem
  | .ok (path, part, subject) => do
    let owner := subject.bind fun (address, key) => (tree.subtreeAt address).map (key, ·)
    let plan ← evidence.compile part Assessment.group (subject := owner) fun key value =>
      ⟨value, [(key, value)], if value == .undetermined then [key] else []⟩
    return (path, subject, plan)

private theorem getPrepared_eq {result : Except ConditionError α} {value : α}
    (h : result = .ok value) (valid : result.toOption.isSome = true) :
    result.toOption.get valid = value := by subst result; rfl

/-- Bind a generated effect against the selected source, before any
sentence result exists. Reject invalid scopes during elaboration. -/
def ClauseTree.deriveRule {Component : Type u} (tree : ClauseTree Component)
    (reading : LegalModel.ConceptReading) (node : Lean.Name)
    (evidence : ConditionEvidence.{u} Facts) (effect : Effect)
    (valid : (tree.matchesReading reading && (tree.prepareConditions evidence node).toOption.isSome) = true := by decide +kernel) :
    RulePair.Rule (FactStatus × Facts) Effect FactStatus :=
  let ready := (tree.prepareConditions evidence node).toOption.get (Bool.and_eq_true_iff.mp valid).2
  { applies := fun (scope, facts) => scope.and (ready.2.2.evaluate facts).status
    blocked := fun _ => .negated
    effect }

@[simp] theorem ClauseTree.deriveRule_effect {Component : Type u} (tree : ClauseTree Component)
    (reading : LegalModel.ConceptReading) (node : Lean.Name)
    (evidence : ConditionEvidence.{u} Facts) (effect : Effect) (valid) :
    (tree.deriveRule reading node evidence effect valid).effect = effect := rfl

open Lean Elab Tactic Meta in
/-- Produce a kernel-checked specialization of a tree-derived applicability function. -/
def specializeApplicability : TacticM Unit := do
  let goal ← getMainGoal
  let type ← goal.getType
  let #[domain, predicate] := type.getAppArgs | throwError "expected a certified predicate"
  let some (_, _, rhs) := predicate.bindingBody!.eq? | throwError "expected applicability equality"
  let f ← withoutModifyingEnv do
    for operation in [``FactStatus.and, ``FactStatus.or, ``FactStatus.not] do
      setReducibilityStatus operation .irreducible
    -- Keep source operands as named references. Use dependencies of the
    -- closed inputs, so unrelated registered declarations are never scanned.
    let env ← getEnv
    let operands ← resolvedValueInputs rhs env.mainModule (formalizedNodePayloadTag.hasTag env)
    for name in operands do
      setReducibilityStatus name .irreducible
    withTransparency .default <| reduce rhs
  let ctor := mkConst ``Subtype.mk type.getAppFn.constLevels!
  goal.assign (mkAppN ctor #[domain, predicate, f, ← mkEqRefl f])

/-- Specialize the applicability of a source-derived rule at elaboration. The
kernel checks the specialization by reflexivity before erasing its certificate.
Case evidence stays an argument. -/
def ClauseTree.specializeRule (rule : RulePair.Rule Facts Effect FactStatus)
    (checked : { f : Facts → FactStatus // f = rule.applies } := by
      run_tac CnLaw.Syntax.specializeApplicability) :
    RulePair.Rule Facts Effect FactStatus :=
  { rule with applies := checked.val }

@[simp] theorem ClauseTree.specializeRule_effect (rule : RulePair.Rule Facts Effect FactStatus)
    (checked) : (ClauseTree.specializeRule rule checked).effect = rule.effect := rfl

/-- A proof concerns the applicability function of the actual field and
the evidence adapter selected for this query. It is erased before execution. -/
def ClauseTree.RuleAgrees [evidence : ConditionEvidence.{u} Facts Input] {Component : Type u}
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus)) : Prop :=
  ∀ valid scope facts supplied,
    let ready := (tree.prepareConditions evidence (sourceNode field.name)).toOption.get valid
    let trace := ready.2.2.evaluate facts
    evidence.input facts trace.observations = some supplied →
      (field.select model.expected).applies (scope, supplied) = scope.and trace.status

/-- Retain the selected field while elaborating its evidence parameter. -/
abbrev ClauseTree.FieldEvidence {Component : Type u} (_ : ClauseTree Component) (Facts : Type)
    (_ : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus)) :=
  ConditionEvidence.{u} Facts Input

open Lean Elab Tactic Meta in
/-- Obtain the existing evidence argument of a generated source rule. Its
type must accept the caller's facts. The supplied model is checked by
`queryRule` even when it differs from the default source model. -/
def sourceRuleEvidence : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let expected ← instantiateMVars (← goal.getType)
  let field := expected.getAppArgs.back!
  let key ← reduceEval (α := Name) (← mkAppM ``LegalModel.ClauseField.name #[field])
  let decl ← mkConstWithFreshMVarLevels (sourceNode key)
  let reader ← withoutModifyingEnv do
    setReducibilityStatus ``ClauseTree.specializeRule .irreducible
    setReducibilityStatus ``ClauseTree.deriveRule .irreducible
    let rule ← whnf decl
    let rule ← match_expr rule with
      | ClauseTree.specializeRule _ _ original _ => whnf original
      | _ => pure rule
    match_expr rule with
    | ClauseTree.deriveRule _ _ _ _ _ _ binding _ _ => pure binding
    | _ => throwError "the referenced node has no generated condition binding"
  unless ← isDefEq (← inferType reader) expected do
    throwError "the supplied facts do not match the source rule"
  goal.assign reader

/-- Query an already selected reading at the unique rule occurrence. Use
the supplied instance for both effect and applicability. A scope or
exception observation is separate from the facts at the source leaves. -/
def ClauseTree.queryRule {Component : Type u}
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (facts : Facts)
    (evidence : tree.FieldEvidence Facts field := by first | infer_instance | run_tac sourceRuleEvidence)
    (agreement : Option (PLift (tree.RuleAgrees (evidence := evidence) model field)) := by
      first
      | refine some ⟨?_⟩; intro valid scope facts supplied ready trace h; change some facts = some supplied at h; cases h; dsimp only [trace, ready]
        run_tac Lean.withoutModifyingEnv do
          Lean.setReducibilityStatus ``Option.get .irreducible
          Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))
      | refine some ⟨?_⟩; intro valid scope facts supplied ready trace h
        have sameInput := Option.some.inj h
        subst supplied
        rfl
      | exact none) :
    Except ConditionError (ConditionalConclusion Effect) :=
  if !tree.matchesReading model.reading then .error .invalidScope else
  match tree.prepareConditions evidence (sourceNode field.name) with
  | .error e => .error e
  | .ok (path, subject, plan) =>
    let rule := field.select model.expected
    do
      let trace := plan.evaluate facts
      let some supplied := evidence.input facts trace.observations | throw .missingOperand
      let input := (scope, supplied)
      let applicable := scope.and trace.status
      if agreement.isNone then
        unless rule.applies input == applicable do throw .incompatibleEffects
      let exception := rule.blocked input
      let status := applicable.and exception.not
      return ⟨⟨model.reading, rule.effect⟩, sourceNode field.name, path, subject, scope, exception, trace.observations,
        if status == .undetermined then trace.pending else [], status⟩

theorem ClauseTree.queryRule_status [evidence : ConditionEvidence.{u} Facts Input] {Component : Type u}
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    {agreement : Option (PLift (tree.RuleAgrees (evidence := evidence) model field))}
    (scope : FactStatus) (facts : Facts) (answer : ConditionalConclusion Effect)
    (h : tree.queryRule (evidence := evidence) model field scope facts (agreement := agreement) = .ok answer) :
    ∃ input, evidence.input facts answer.observations = some input ∧
      answer.status = (field.select model.expected).activeStatus (scope, input) ∧
      answer.candidate.expected = (field.select model.expected).effect := by
  unfold ClauseTree.queryRule at h
  split at h
  · contradiction
  cases hp : tree.prepareConditions evidence (sourceNode field.name) with
  | error err => rw [hp] at h; contradiction
  | ok ready =>
    obtain ⟨path, subject, plan⟩ := ready
    rw [hp] at h
    dsimp only at h
    cases hi : evidence.input facts (plan.evaluate facts).observations with
    | none => rw [hi] at h; contradiction
    | some input =>
      rw [hi] at h
      cases agreement with
      | some proof =>
        have hv : (tree.prepareConditions evidence (sourceNode field.name)).toOption.isSome = true := by rw [hp]; rfl
        have agreed := proof.down hv scope facts input
        dsimp only at agreed
        rw [getPrepared_eq hp] at agreed
        have ha := agreed hi
        simp [pure, Except.pure] at h
        subst answer
        exact ⟨input, hi, by simp [RulePair.Rule.activeStatus, ha], rfl⟩
      | none =>
        by_cases ha : (field.select model.expected).applies (scope, input) =
            scope.and (plan.evaluate facts).status
        · simp [ha, pure, Except.pure] at h
          subst answer
          exact ⟨input, hi, by simp [RulePair.Rule.activeStatus, ha], rfl⟩
        · simp [ha] at h

def ClauseTree.compileCondition (tree : ClauseTree Component)
    (fact : Lean.Name → Option (Facts → FactStatus)) :
    Except ConditionError (CompiledCondition Facts) :=
  tree.compileOperands fun _ => fact

/-- Compile marked conditions with the same typed evidence binding used
by rule queries. The case provider supplies observations for source operands. -/
def ClauseTree.compileBoundConditions {Component : Type u} (tree : ClauseTree Component)
    (evidence : ConditionEvidence.{u} Facts := by infer_instance)
    (withinClauseOf : Option Lean.Name := none) :
    Except ConditionError (CompiledCondition Facts) :=
  match withinClauseOf with
  | none => evidence.compile tree ConditionGrouping.evaluate fun _ => id
  | some field => do
    let some (path, _) := tree.fieldOccurrence? field | throw .missingRoot
    let some clause := tree.enclosingClauseAt? path | throw .invalidScope
    let some part := tree.subtreeAt clause | throw .invalidScope
    evidence.compile part ConditionGrouping.evaluate fun _ => id

/-- Read each bound predicate in its original role. -/
def ClauseTree.compilePredicates (tree : ClauseTree Component) :
    Except ConditionError (CompiledCondition ((ObjectId → FactStatus) × (ObjectId → FactStatus))) :=
  tree.compileBoundConditions

/-- Compile in source order and check all required inputs. -/
def ClauseTree.compileInputs (tree : ClauseTree Component)
    (readers : List (Lean.Name × (Facts → FactStatus))) :
    Except ConditionError (CompiledCondition Facts) :=
  tree.compileBoundConditions (.ofReaders readers)

/-- A nonempty positional evidence interface. The index counts the
remaining inputs after the first, so a single input is just a status. -/
def EvidenceTuple : Nat → Type
  | 0 => FactStatus
  | n + 1 => FactStatus × EvidenceTuple n

private def tupleReaders (first : Lean.Name) (rest : List Lean.Name) :
    List (Lean.Name × (EvidenceTuple rest.length → FactStatus)) :=
  match rest with
  | [] => [(first, id)]
  | next :: names =>
    (first, Prod.fst) :: (tupleReaders next names).map fun (key, read) =>
      (key, fun facts => read facts.2)

/-- A positional caller supplies a single independent slot contract for
both plain evaluation and queries retaining the unresolved conditions. -/
@[instance_reducible] def ConditionEvidence.tuple (first : Lean.Name) (rest : List Lean.Name) :
    ConditionEvidence.{u} (EvidenceTuple rest.length) :=
  .ofReaders (tupleReaders first rest)

/-- Check the caller's positional contract against the realized tree.
The names fix the meaning of the caller's slots independently of the
selected edition. Never assign slots by walking an unchecked tree. -/
def ClauseTree.compileTuple (tree : ClauseTree Component)
    (first : Lean.Name) (rest : List Lean.Name) :
    Except ConditionError (CompiledCondition (EvidenceTuple rest.length)) :=
  tree.compileBoundConditions (.tuple first rest)

/-- Compile the tree once, leaving the evidence context open. The observation
may use a dated relation, an authority check or a computed comparison.
An unresolved reference stays visible in the plan and is unknown when read.
Malformed scopes and repeated keys still fail during compilation. -/
def ClauseTree.conditionPlan (tree : ClauseTree Component)
    (resolve : Facts → Lean.Name → Option FactStatus) :
    Except ConditionError (CompiledCondition Facts) :=
  tree.compileCondition fun key => some fun facts => (resolve facts key).getD .undetermined

/-- Apply a condition to the participant and the action–object pairs of a
governed coordination. A different participant or event domain is outside
the rule, independently of what the evidence provider would answer. -/
def RelationClaims.inScope [BEq Actor] [BEq Action] [BEq Matter]
    (rule : RulePair.Rule (FactStatus × (ObjectId → FactStatus))
      (NKind × Actor × List (Action × Matter × Qualifiers)) FactStatus)
    (actor : Actor) (action : Action) (matter : Matter)
    (facts : Matter → ObjectId → FactStatus) : Option FactStatus :=
  let (_, subject, members) := rule.effect
  if actor == subject && members.any (fun entry => entry.1 == action && entry.2.1 == matter)
  then some (rule.activeStatus (.established, facts matter)) else none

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
def CompiledCondition.contramap (plan : CompiledCondition Facts) (read : Case → Facts) :
    CompiledCondition Case :=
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

/-- A bound object or ordered tuple supplies the arguments of an
observation. The case provider supplies its status, never the syntax. -/
class Observation (Args : Type) (Reader : outParam Type) where
  read : Args → Reader → FactStatus

instance : Observation ObjectId (ObjectId → FactStatus) where
  read key query := query key

instance [Observation Args Reader] : Observation (ObjectId × Args) (ObjectId → Reader) where
  read args query := Observation.read args.2 (query args.1)

/-- Intersect the caller's scope with the party stipulated by the source. -/
def Observation.partyScope (scope : FactStatus) (stipulated actual : ObjectId) : FactStatus :=
  scope.and (FactStatus.ofBool (actual == stipulated))

/-- Read each member against its own evidence path and one shared scope.
The binding supplies the reported key and the ordered operands of the evidence. -/
def Observation.forMembers [Observation Args Reader]
    (scope : FactStatus) (members : List Member) (bind : Member → Key × Args)
    (evidence : Reader) : List (Key × FactStatus) :=
  members.map fun member =>
    let (key, args) := bind member
    (key, scope.and (Observation.read args evidence))

/-- An observed action governing source-ordered groups of named members. -/
structure Observation.Grouped where
  action : ObjectId
  groups : List (ObjectId × List ObjectId)

def Observation.Grouped.members (model : Observation.Grouped) : List (ObjectId × ObjectId) :=
  model.groups.flatMap fun (group, members) => members.map fun member => (member, group)

def Observation.Grouped.forMember (model : Observation.Grouped) (scope : FactStatus)
    (evidence : ObjectId → FactStatus) : List (ObjectId × FactStatus) :=
  Observation.forMembers scope model.members (fun (member, _) => (member, member)) evidence

def Observation.Grouped.forParty (model : Observation.Grouped) (party : ObjectId)
    (scope : FactStatus) (actual : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus) :=
  Observation.forMembers (Observation.partyScope scope party actual) model.members
    (fun (member, group) => (member, (model.action, group, member))) evidence

/-- Coordinated duties can share one qualified target. Query its scope
and evidence once, then return the same assessment for each source action. -/
def Observation.dutiesFor (actions : List ObjectId)
    (goal : Objects.PropertyAttribution ObjectId ObjectId) (scope : FactStatus)
    (classify : ObjectId → FactStatus) (evidence : ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let within := scope.and (Observation.read goal.subject classify)
  let status := within.and (Observation.read (goal.subject, goal.property) evidence)
  actions.map fun action => (.duty, action, status)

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

/-- Two source-ordered members share the same interpreted relation to their head.
The coordination records directions of composition, independently of membership facts. -/
def coordinatedDuring (window : TemporalValidity.ProvisionWindow) (reading : LegalModel.ConceptReading)
    (clock : TemporalValidity.EditionClock Instant) (head : Identity) (kind : Kind)
    (members : Member × Member) :
    Objects.PropertyCoordination Identity (LegalModel.TemporalRelation Instant Identity Kind Member) :=
  let member := LegalModel.TemporalRelation.during window clock reading head kind
  ⟨head, member members.1, member members.2⟩

/-- The reference role is separate from the direction in which observations
may be recorded. Symmetry is an interpretation, never a lexical default. -/
inductive Orientation where
  | directed | symmetric
  deriving DecidableEq

structure RelationalModifier where
  reference : ObjectId × ObjectId
  orientation : Orientation
  key : ObjectId
  deriving DecidableEq

abbrev QualifiedObject := Objects.PropertyAttribution ObjectId RelationalModifier

instance : PhraseComposition ObjectId RelationalModifier QualifiedObject :=
  ⟨Objects.PropertyAttribution.mk⟩

/-- Merge observations of one proposition. Reversal is not an extra premise.
Silence adds no evidence and conflicting observations fail closed. -/
def qualification (target : QualifiedObject)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  let p := target.property
  let direct := observe target.subject p.key p.reference.2
  if p.orientation == .directed then direct else
    match direct, observe p.reference.2 p.key target.subject with
    | .undetermined, other | other, .undetermined => other
    | a, b => if a == b then a else .undetermined

def qualificationAt (target : QualifiedObject) (evidence : EvidenceAt Instant) : FactStatus :=
  let p := target.property
  let roles := fun (a b : ObjectId) => [((⟨"role.subject"⟩ : ObjectId), a), (p.reference.1, b)]
  let direct := roles target.subject p.reference.2
  let reverse := roles p.reference.2 target.subject
  -- Select both directions before collapsing evidence. A conflict on
  -- one side must not look like silence when the reverse side agrees.
  let relevant := evidence.records.filter fun record =>
    record.matchesRoles direct || (p.orientation == .symmetric && record.matchesRoles reverse)
  (({ evidence with records := relevant }.answer p.key []).map FactStatus.ofBool).getD .undetermined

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
def actionConclusions (actions : List Action) (authorization : Authorization)
    (consequence : Consequence) (target : Target)
    (combine onExercise : FactStatus → FactStatus → FactStatus)
    (applies performed : Action → FactStatus) :
    (Authorization × FactStatus) × (Consequence × Target × FactStatus) :=
  let observe := fun action =>
    let allowed := applies action
    (allowed, onExercise allowed (performed action))
  let (authorized, triggered) := match (actions.map observe) with
    | [] => (FactStatus.negated, FactStatus.negated)
    | first :: rest =>
      rest.foldl (fun summary (allowed, due) =>
        (combine summary.1 allowed, combine summary.2 due)) first
  ((authorization, authorized), (consequence, target, triggered))

end RelationClaims

end CnLaw.Syntax
