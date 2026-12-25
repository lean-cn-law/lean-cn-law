import CnLaw.Syntax.Tree.SharedAdjunct
import CnLaw.Kernel.Normative.RulePair
import CnLaw.Kernel.Norm
import CnLaw.Syntax.Tree.Projection

/-! Compile the explicitly marked part of a realized clause tree.
A lexical spelling, review sentence or mere grammatical edge is not an executable condition. -/
namespace CnLaw.Syntax

open CnLaw.Organization

open Objects (ObjectId)

def ConditionGrouping.combinePair (group : ConditionGrouping) (a b : FactStatus) : FactStatus :=
  group.evaluate a [b]

/-- A distributive modifier is a condition of the group directly governing
it. Reuse the same occurrence paths as the sentence projection. A marker
buried inside a single conjunct cannot govern the other members. -/
private def ClauseTree.validConditionScopes (tree : ClauseTree Component) : Bool := Id.run do
  let scopes := tree.positionedSubtrees.filterMap fun (path, part) =>
    if let .phrase c .adjunction := part.value then
      if c.conditionInput.any (fun name => !c.fields.contains name) then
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
        -- An attachment marker mirrors its child's input; an actual
        -- named semantic phrase is itself the input, not such a mirror.
        unless label.cat.fields.contains name do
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
    (part : ClauseTree Component) (predicate : Lean.Name) : Except ConditionError (Option (GornAddress × Lean.Name)) := do
  let some key := part.value.cat.conditionSubject | return none
  let some clause := tree.enclosingClauseAt? path | throw .invalidScope
  let some args := tree.argumentsAt? clause | throw .invalidScope
  let [(role, address)] := args.filter (fun arg => arg.1 == .nsubj || arg.1 == .csubj) |
    throw .invalidScope
  let some owner := tree.subtreeAt address | throw .invalidScope
  let isClause := owner.value.cat.linguistic == some .S
  if isClause != (role == .csubj) then throw .invalidScope
  let scope := if isClause then address else clause
  -- A lexical condition may use its local slot; an explicitly named
  -- phrase uses the exact declaration in the same sentence namespace.
  -- Resolve the real subject occurrence, never accept a suffix match.
  let canonical := if key.isAtomic then predicate.getPrefix ++ key else key
  let resolvedInputs : List Lean.Name := owner.positionedSubtrees.filterMap fun (offset, node) => do
    let input ← node.value.cat.conditionInput
    guard ((input == key || input == canonical) &&
      tree.enclosingClauseAt? (address * offset) == some scope)
    return input
  let [input] := resolvedInputs.eraseDups | throw .invalidScope
  return some (address, input)

/-- A model on the focal constituent of a conditional link also owns
its supporting clause. Select the existing parent occurrence; there is
no second condition tree or author-supplied list of sibling fields.
Do not climb through an intervening constituent or a nonconditional link. -/
private def ClauseTree.linkedRuleScope (tree : ClauseTree Component)
    (path : GornAddress) (part : ClauseTree Component) :
    GornAddress × ClauseTree Component := Id.run do
  let some index := path.toList.getLast? | return (path, part)
  let parentPath : GornAddress := ⟨path.toList.dropLast⟩
  let some parent := tree.subtreeAt parentPath | return (path, part)
  if let some (.conditional, some support, some focus) := parent.value.cat.link then
    if focus == index && support != focus && support < parent.children.length then
      return (parentPath, parent)
  return (path, part)

/-- Locate the rule and its grammatical subject in one source realization.
Used by both rule construction and lookup of the returned condition source. -/
private def ClauseTree.ruleOccurrence (tree : ClauseTree Component) (name : Lean.Name) :
    Except ConditionError (GornAddress × ClauseTree Component × Option (GornAddress × Lean.Name)) := do
  let some (path, part) := tree.fieldOccurrence? name | throw .missingRoot
  let (scope, source) := tree.linkedRuleScope path part
  match tree.subjectFor path part name with
  | .ok subject => return (scope, source, subject)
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

/-- A condition observation is bound to a source occurrence and its own
object. Arguments are the actual grammatical arguments of its enclosing
clause, not invented legal relation roles. Missing typed referents remain
unresolved; evidence providers cannot select them by a different node. -/
structure BoundCondition where
  occurrence : Lean.Name
  object : ObjectId
  arguments : List (UD.DepRel × Option Objects.ObjectRef)
  dependency : Option UD.DepRel := none
  localObjects : List (Lean.Name × ObjectId × Option UD.DepRel) := []

/-- Locate the unique typed condition occurrence in its selected source. -/
private def ClauseTree.conditionObjectAt? (tree : ClauseTree Component)
    (key : Lean.Name) : Option (GornAddress × ObjectId) := do
  let [found] := tree.positionedSubtrees.filterMap (fun (path, node) =>
    if node.value.cat.conditionInput == some key then
      node.value.cat.conditionObject.map (path, ·)
    else none) | none
  return found

/-- Resolve one condition from the realized tree, independent of the
evidence provider. A duplicate occurrence is not an unknown case fact. -/
private def ClauseTree.boundCondition (tree : ClauseTree Component) (key : Lean.Name) :
    Except ConditionError BoundCondition := do
  let some (path, action) := tree.conditionObjectAt? key | throw (.unresolvedInput key)
  let args ← match tree.enclosingClauseAt? path with
    | none => pure []
    | some clause => do
      let some roles := ClauseTree.argumentsAt? tree clause | throw .invalidScope
      roles.mapM fun (role, address) => do
        let some node := tree.subtreeAt address | throw .invalidScope
        return (role, node.value.cat.objectReferent)
  let some node := tree.subtreeAt path | throw .invalidScope
  let localObjects := Id.run do
    let some index := path.toList.getLast? | return []
    let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | return []
    return parent.children.zipIdx.filterMap fun (sibling, i) => do
      guard (i != index)
      let (name, object) ← sibling.value.cat.objectBinding
      return (name, object, sibling.value.cat.dependency)
  return ⟨key, action, args, node.value.cat.dependency, localObjects⟩

/-- An explicitly requested local paired observation comes from the
actual modifier or direct conjunct of the bound condition. Two candidates
are ambiguous; an unrelated sibling cannot supply the context. -/
private def BoundCondition.pairedObjects (bound : BoundCondition) : List ObjectId :=
  (bound.localObjects.filter (fun (_, _, role) =>
    [some .compound, some .nmod, some .amod].contains role ||
      (bound.dependency == some .conj && role.isNone))).map fun (_, object, _) => object

def BoundCondition.pairedObject? (bound : BoundCondition) : Option ObjectId := do
  let [object] := bound.pairedObjects | none
  return object

/-- The participant-aware specialization reads the same source binding.
Distinct occurrences may bind one action identity and different actors. -/
private def ClauseTree.conditionActorAt (tree : ClauseTree Component) (key : Lean.Name) :
    Except ConditionError (ObjectId × Objects.ObjectRef) := do
  let bound ← tree.boundCondition key
  let [(_, some actor)] := bound.arguments.filter (·.1 == .nsubj) | throw .missingOperand
  return (bound.object, actor)

/-- Bind a source operand to its evidence reader before evaluating a case.
An unsupported role fails resolution even when another branch would suffice. -/
class ConditionEvidence (Facts : Type) (Input : Type := Facts) where
  /-- Adapt the resolved observations to the selected rule, without
  rereading any evidence or guessing an operand from its position. -/
  input {Component : Type u} : ClauseTree Component → Facts →
    List (Lean.Name × FactStatus) → Option Input :=
    by exact fun _ facts _ => some facts
  reader {Component : Type u} : ClauseTree Component → ClauseCategory Component →
    Lean.Name → Option (Facts → FactStatus)
  orderedKeys : Option (List Lean.Name) := none
  subjectReader : Option (ObjectId → Facts → FactStatus) := none

private def ConditionEvidence.compile {Component : Type u} (binding : ConditionEvidence.{u} Facts Input)
    (tree : ClauseTree Component) (combine : ConditionGrouping → Result → List Result → Result)
    (observe : Lean.Name → FactStatus → Result)
    (subject : Option (Lean.Name × ClauseTree Component) := none)
    (source : ClauseTree Component := tree) :
    Except ConditionError (CompiledCondition Facts Result) := do
  let shared := subject.map Prod.fst
  if binding.subjectReader.isSome && shared.isNone then throw .invalidScope
  let plan ← tree.foldOperands combine (subject := subject) fun cat key => do
    let read ← match binding.subjectReader with
      | some byIdentity =>
        if shared == some key then byIdentity <$> cat.conditionObject else binding.reader source cat key
      | none => binding.reader source cat key
    return fun facts => observe key (read facts)
  if let some keys := binding.orderedKeys then
    let expected := if binding.subjectReader.isSome then shared.toList ++ keys else keys
    unless plan.inputs == expected do throw .missingOperand
  return plan

@[instance_reducible] private def ConditionEvidence.ofReaders (readers : List (Lean.Name × (Facts → FactStatus))) :
    ConditionEvidence.{u} Facts where
  reader _ _ key := readers.lookup key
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
  reader source cat key := match left.reader source cat key, right.reader source cat key with
    | some read, none => some (fun facts => read facts.1)
    | none, some read => some (fun facts => read facts.2)
    | _, _ => none
  orderedKeys := List.append <$> left.orderedKeys <*> right.orderedKeys

instance : ConditionEvidence (ObjectId → FactStatus) where
  reader _ category _ := do
    let key ← category.conditionObject
    return fun facts => facts key

/-- A provider may use the complete source binding, including multiple
grammatical arguments or unresolved referents. The same key is used for
generation, interpretation-specific query and returned observations. -/
instance : ConditionEvidence (BoundCondition → FactStatus) where
  reader source _ key := do
    let operand ← (source.boundCondition key).toOption
    return fun evidence => evidence operand

/-- Participant-aware observations use exactly the same compilation and
rule-query path as any other typed evidence. The case provider neither
selects an actor nor reconstructs the source. -/
instance : ConditionEvidence (ObjectId → Objects.ObjectRef → FactStatus) where
  reader source _ key := do
    let (action, actor) ← (source.conditionActorAt key).toOption
    return fun facts => facts action actor

/-- Use a participant-aware case provider with the general bound-condition
rule. The query still validates the actual source's subject before reading
any evidence, so a mistaken grammatical role is not an unknown case fact. -/
def BoundCondition.observeActor (read : ObjectId → Objects.ObjectRef → FactStatus)
    (bound : BoundCondition) : FactStatus :=
  match bound.arguments.filter (·.1 == .nsubj) with
  | [(_, some actor)] => read bound.object actor
  | _ => .undetermined

instance : ConditionEvidence (ObjectId → Objects.ObjectRef → FactStatus)
    (BoundCondition → FactStatus) where
  reader source _ key := do
    let (action, actor) ← (source.conditionActorAt key).toOption
    return fun facts => facts action actor
  input _ facts _ := some (BoundCondition.observeActor facts)

/-- Observe an explicitly interpreted local pair without a table of
node names. The requested facts are context object then selected object. -/
instance : ConditionEvidence (ObjectId → ObjectId → FactStatus) where
  reader source _ key := do
    let bound ← (source.boundCondition key).toOption
    let related ← bound.pairedObject?
    return fun facts => facts related bound.object

/-- Adapt paired source observations to an existing object-addressed
rule. The shared compiler already evaluated the actual pairs; project
its observed statuses without rereading facts or guessing their order.
Two occurrences of one object need the general occurrence-aware input. -/
private def ClauseTree.objectObservationInput (source : ClauseTree Component)
    (observations : List (Lean.Name × FactStatus)) : Option (ObjectId → FactStatus) := do
  let bindings ← observations.mapM fun (key, status) => do
    let (_, object) ← source.conditionObjectAt? key
    return (object, status)
  let objects := bindings.map Prod.fst
  guard (objects.eraseDups.length == objects.length)
  return fun object => (bindings.lookup object).getD .undetermined

instance : ConditionEvidence (ObjectId → ObjectId → FactStatus) (ObjectId → FactStatus) where
  reader := (inferInstance : ConditionEvidence (ObjectId → ObjectId → FactStatus)).reader
  input source _ observations := source.objectObservationInput observations

/-- Read a coordinated collection using its source keys and bound objects. -/
@[instance_reducible] def ConditionEvidence.objects (keys : List Lean.Name) :
    ConditionEvidence.{u} (ObjectId → FactStatus) where
  reader source category key := do
    guard (keys.contains key)
    (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader source category key
  orderedKeys := some keys

/-- An identity lookup can supply a single status when the source has
exactly one bound operand. The source, not the caller, identifies it. -/
instance : ConditionEvidence (ObjectId → FactStatus) FactStatus where
  reader := (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader
  input _ _ observations := match observations with
    | [(_, status)] => some status
    | _ => none

instance : ConditionEvidence ((ObjectId → FactStatus) × (ObjectId → FactStatus)) where
  reader _ category _ := do
    let key ← category.conditionObject
    match category.dependency with
    | none | some .conj => return fun facts => facts.1 key
    | some .advmod | some .amod => return fun facts => facts.2 key
    | _ => none

/-- A shared subject is resolved by identity on its own source node.
Only the predicate's local slots belong to the positional interface. -/
@[instance_reducible] def ConditionEvidence.withSubject (binding : ConditionEvidence.{u} Facts) :
    ConditionEvidence.{u} ((ObjectId → FactStatus) × Facts) where
  reader source cat key := do
    let read ← binding.reader source cat key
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
    let plan ← evidence.compile part Assessment.group (subject := owner) (source := tree) fun key value =>
      ⟨value, [(key, value)], if value == .undetermined then [key] else []⟩
    return (path, subject, plan)

/-- Compile the actual source pairs of an object-addressed rule. This is
an evidence adapter, not another condition plan; the selected rule still
evaluates its own operation and exceptions. Repeated object IDs need the
occurrence-addressed interface rather than ambiguous object lookup. -/
private def ClauseTree.pairedObjectBindings (tree : ClauseTree Component) (node : Lean.Name) :
    Except ConditionError (List (ObjectId × ObjectId)) := do
  let evidence : ConditionEvidence (ObjectId → ObjectId → FactStatus) := inferInstance
  let (_, _, plan) ← tree.prepareConditions evidence node
  let pairs ← plan.inputs.mapM fun key => do
    let bound ← tree.boundCondition key
    let some context := bound.pairedObject? | throw .missingOperand
    return (bound.object, context)
  let keys := pairs.map Prod.fst
  unless keys.eraseDups.length == keys.length do throw .duplicateInput
  return pairs

/-- For a fixed authored rule, certify the source pairing before exposing
a case query. The caller supplies only the case observations; the exact
source mapping and the rule's own applicability remain shared. -/
def ClauseTree.derivePairedQuery (tree : ClauseTree Component)
    (model : LegalModel Model)
    (field : LegalModel.ClauseField Model
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (scope : FactStatus)
    (valid : (tree.matchesReading model.reading &&
      (tree.pairedObjectBindings (sourceNode field.name)).toOption.isSome) = true := by decide +kernel) :
    (ObjectId → ObjectId → FactStatus) → FactStatus :=
  let bindings := (tree.pairedObjectBindings (sourceNode field.name)).toOption.get
    (Bool.and_eq_true_iff.mp valid).2
  let rule := field.select model.expected
  fun evidence => rule.activeStatus
    (scope, fun object => (bindings.lookup object).map (fun context => evidence context object) |>.getD .undetermined)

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
    evidence.input tree facts trace.observations = some supplied →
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
      let some supplied := evidence.input tree facts trace.observations | throw .missingOperand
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
    ∃ input, evidence.input tree facts answer.observations = some input ∧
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
    cases hi : evidence.input tree facts (plan.evaluate facts).observations with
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
    let some clause := ClauseTree.enclosingClauseAt? tree path | throw .invalidScope
    let some part := tree.subtreeAt clause | throw .invalidScope
    evidence.compile part ConditionGrouping.evaluate (source := tree) fun _ => id

/-- Assess a selected scope with one source node read by a separate
evidence provider. The grouping and the objects read come from the tree. -/
def ClauseTree.assessConditionsByObject (tree : ClauseTree Component)
    (scope basis : Lean.Name) :
    FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus :=
  let basisInput := (tree.fieldOccurrence? basis).bind fun (path, node) =>
    node.value.cat.conditionInput.map (path, ·)
  let readers : ConditionEvidence ((ObjectId → FactStatus) × (ObjectId → FactStatus)) :=
    { reader := fun _ category _ => do
        let object ← category.conditionObject
        let useBasis := category.fields.contains basis
        return fun (classify, prove) => if useBasis then prove object else classify object }
  let plan := tree.prepareConditions readers scope
  fun inForce classify prove =>
    inForce.and <| match plan, basisInput with
      | .ok (path, subject, condition), some (basisPath, key) =>
          let within := fun (root : GornAddress) =>
            basisPath.toList.take root.toList.length == root.toList
          if (within path || subject.any (within ·.1)) && condition.inputs.contains key then
            (condition.evaluate (classify, prove)).status
          else .undetermined
      | _, _ => .undetermined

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

/-- Compile the caller's evidence contract on the tree already selected
for a retained interpretation. -/
def RetainedModelContext.conditions [context : RetainedModelContext]
    (first : Lean.Name) (rest : List Lean.Name) :
    Except ConditionError (CompiledCondition (EvidenceTuple rest.length)) :=
  context.tree.compileTuple first rest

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

/-- Case facts, independently of the source's legal structure. Additional
roles describe this same event (for example its method or instrument).
They cannot replace another case's actor, action or matter. -/
structure RelationClaims.ActionCase where
  event : ObjectId
  actor : ObjectId
  action : ObjectId
  matter : ObjectId
  additionalRoles : List (ObjectId × ObjectId) := []

def RelationClaims.ActionCase.roles? (Case : ActionCase) :
    Option (List (ObjectId × ObjectId)) := do
  let roles := [(⟨"role.event"⟩, Case.event), (⟨"role.actor"⟩, Case.actor),
    (⟨"role.action"⟩, Case.action), (⟨"role.matter"⟩, Case.matter)] ++ Case.additionalRoles
  let keys := roles.map Prod.fst
  guard (keys.eraseDups.length == keys.length)
  return roles

/-- Match the source-derived actor and action–object membership first.
Each condition of the actual rule is then queried against the *same*
dated case roles. The author does not reassemble a role list per condition. -/
def RelationClaims.inScopeAt
    (rule : RulePair.Rule (FactStatus × (ObjectId → FactStatus))
      (NKind × ObjectId × List (ObjectId × ObjectId × Qualifiers)) FactStatus)
    (evidence : RelationClaims.EvidenceAt Instant) (Case : RelationClaims.ActionCase) :
    Option FactStatus := do
  let roles ← Case.roles?
  RelationClaims.inScope rule Case.actor Case.action Case.matter fun _ requirement =>
    ((evidence.answer requirement roles).map FactStatus.ofBool).getD .undetermined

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

instance : Observation (Objects.PropertyAttribution Subject Qualification)
    (Objects.PropertyAttribution Subject Qualification → FactStatus) where
  read key query := query key

instance : Observation (Option Value) (Option Value → FactStatus) where
  read key query := query key

instance [Observation Args Reader] : Observation (Key × Args) (Key → Reader) where
  read args query := Observation.read args.2 (query args.1)

/-- A rule's fact slots may still contain source-specific readers. Bind the
same case key to every slot before the selected rule uses its operands. -/
class Observation.CaseInputs (Key Facts : Type) (Readers : outParam Type) where
  bind : Key → Readers → Facts

instance : Observation.CaseInputs Key FactStatus (Key → FactStatus) where
  bind key read := read key

instance {Key Arg Result : Type} :
    Observation.CaseInputs Key (Arg → Result) (Key → Arg → Result) where
  bind key read := read key

instance [Observation.CaseInputs Key First FirstReader] [Observation.CaseInputs Key Rest RestReader] :
    Observation.CaseInputs Key (First × Rest) (FirstReader × RestReader) where
  bind key readers := (Observation.CaseInputs.bind key readers.1, Observation.CaseInputs.bind key readers.2)

/-- Apply the actual rule to one case. A reader's unknown status remains
unknown and the fact slot retains the rule's own choice of operands. -/
abbrev Observation.ruleAtCase [Observation.CaseInputs Key Facts Readers]
    (rule : RulePair.Rule Facts Effect FactStatus) (key : Key) (readers : Readers) : FactStatus :=
  rule.activeStatus (Observation.CaseInputs.bind key readers)

/-- Read a single retained alternative, rejecting absence and conflict. -/
def RetainedModelContext.exclusive (earlier later : Option Value) : Option Value :=
  match earlier, later with
  | some value, none | none, some value => some value
  | _, _ => none

/-- Evaluate a common legal basis against its bound source operands, then
qualify each case-specific observation without changing the source scope. -/
def Observation.withRequiredBasis
    (query : Scope → (ObjectId → FactStatus) → Result)
    (combine : FactStatus → FactStatus → FactStatus)
    (law provision : ObjectId) (scope : Scope)
    (prove : ObjectId → ObjectId → FactStatus) (observe : ObjectId → FactStatus) : Result :=
  query scope fun target => combine (Observation.read (law, provision) prove) (observe target)

/-- A query that asks about a provision may obtain its evidence from the
specified instrument. The provision still comes from the underlying query. -/
def Observation.withInstrument
    (query : Context → Input → (ObjectId → FactStatus) → Result)
    (instrument : ObjectId) (context : Context) (input : Input)
    (prove : ObjectId → ObjectId → FactStatus) : Result :=
  query context input fun provision => Observation.read (instrument, provision) prove

/-- A typed provision reference exposes the same two legal operands
whether the source already has a pair or a qualified provision model. -/
class Observation.ProvisionReference (Value : Type) where
  operands : Value → ObjectId × ObjectId

instance : Observation.ProvisionReference (ObjectId × ObjectId) where
  operands := id

instance : Observation.ProvisionReference (Objects.PropertyAttribution ObjectId ObjectId) where
  operands ref := (ref.property, ref.subject)

/-- A scope is supported by one provision of one instrument. The scope
head and its provision modifier supply the ordered evidence arguments. -/
def Observation.inProvision (scope : ObjectId) (provision : Value)
    [Observation.ProvisionReference Value]
    (covers : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  let (law, rule) := Observation.ProvisionReference.operands provision
  Observation.read (law, rule, scope) covers

/-- One case of a scoped predicate. These are independent observations,
not a manually ordered list of condition names. The selected source must
identify which kind of operand can use each provider. -/
structure ScopedPredicateEvidence where
  subject : ObjectId → FactStatus
  provision : ObjectId → ObjectId → ObjectId → FactStatus
  action : ObjectId → FactStatus

/-- A provision-qualified head has one direct nominal modifier. Its actual
typed compound and head are the instrument and provision respectively.
An unsupported or ambiguous modifier is not evidence of legal scope. -/
private def ClauseTree.provisionContext? (tree : ClauseTree Component)
    (path : GornAddress) : Option (ObjectId × ObjectId) := do
  guard (!path.toList.isEmpty)
  let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | none
  let [modifier] := parent.children.filter fun node =>
    node.value.cat.dependency == some .nmod | none
  let values := modifier.subtrees.filterMap fun node =>
    node.value.cat.objectBinding.map fun (_, key) => (node.value.cat.dependency, key)
  let [(_, law)] := values.filter (fun (role, _) =>
    [some .compound, some .nmod].contains role) | none
  let [(_, provision)] := values.filter (fun (role, _) => role.isNone) | none
  guard (values.length == 2)
  return (law, provision)

/-- The case provider's contract uses the actual enclosing grammatical
role and its bound objects. No source name is chosen by the author or the
caller. An ordinary adjective or unmatched adverb does not implement this
particular provision-scope contract. -/
private def ClauseTree.scopedPredicateReader (source : ClauseTree Component) (key : Lean.Name) :
    Option (ScopedPredicateEvidence → FactStatus) := do
  let (path, object) ← source.conditionObjectAt? key
  let clause ← source.enclosingClauseAt? path
  let ancestors := (List.range (path.depth + 1)).reverse.map path.take
  let attachment := (ancestors.filterMap fun address => do
    guard (address.depth > clause.depth)
    let some node := source.subtreeAt address | none
    let role ← node.value.cat.dependency
    guard ([.nsubj, .csubj, .advmod].contains role)
    return (role, address)).head?
  match attachment with
  | some (role, address) =>
    if role == .nsubj || role == .csubj then
      let args ← source.argumentsAt? clause
      guard (args.contains (role, address))
      return fun facts => facts.subject object
    else
      let (law, provision) ← source.provisionContext? path
      return fun facts => facts.provision law provision object
  | none =>
    let some node := source.subtreeAt path | none
    guard (node.value.cat.linguistic == some (.lex .VERB))
    return fun facts => facts.action object

instance : ConditionEvidence ScopedPredicateEvidence (ObjectId → FactStatus) where
  reader source _ key := source.scopedPredicateReader key
  input source _ observations := source.objectObservationInput observations

/-- Read evidence for a member of the selected source binding. The caller
supplies the meaning of absence, since some source lists leave cases open. -/
def Observation.onMember [BEq Member] (members : List Member) (requested : Member)
    (read : Member → FactStatus) (outside : FactStatus := .negated) : FactStatus :=
  if members.contains requested then read requested else outside

/-- Evidence belongs to its recorded witness. The case may supply a
domain-specific identity relation; a different or missing witness cannot
decide the requested fact. -/
def Observation.forWitness (same : Key → Key → Bool) (requested : Key)
    (evidence : Option (Key × FactStatus)) : FactStatus :=
  (evidence.filter (fun report => same requested report.1)).elim .undetermined Prod.snd

/-- Emit the selected effect only for established applicability. -/
def Observation.whenEstablished (status : FactStatus) (effect : Effect) : Option Effect :=
  if status == .established then some effect else none

/-- The query exposes applicability and the effect, when established. -/
abbrev Observation.OutcomeQuery (Context Evidence Effect : Type) :=
  Context → Evidence → FactStatus × Option Effect

/-- Keep applicability visible even when no effect has been established. -/
def Observation.conclusion (status : FactStatus) (effect : Effect) : FactStatus × Option Effect :=
  (status, Observation.whenEstablished status effect)

/-- The selected rule supplies both its scope members and applicability.
A request outside a closed scope cannot be established by case evidence.
Keep the rule application transparent to the authoring dependency check. -/
abbrev Observation.ruleOnMember [BEq Member] (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (requested : Member)
    (facts : Member → Facts) : FactStatus :=
  Observation.onMember (members rule.effect) requested (fun member => rule.activeStatus (facts member))

/-- A closed right or duty may cover a source-derived member and ask for
one separately observed qualification. -/
abbrev Observation.MemberQualification := ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus

abbrev Observation.qualifiedMember (rule : RulePair.Rule (FactStatus × FactStatus) Effect FactStatus)
    (members : Effect → List ObjectId) (qualification : ObjectId) : Observation.MemberQualification :=
  fun requested scope evidence =>
    Observation.ruleOnMember rule members requested
      (fun _ => (scope, Observation.read qualification evidence))

/-- Check case evidence supplied for one source-bound scope. -/
abbrev Observation.ScopeEvidence (Scope : Type) := Scope → (ObjectId → FactStatus) → FactStatus

/-- Identify a complete source-ordered pair. A caller may distinguish
absence of the bound pair from unresolved evidence of a valid pair. -/
def Observation.orderedPair? (members : List Member) : Option (Member × Member) :=
  match members with
  | [first, second] => some (first, second)
  | _ => none

/-- A malformed source pair leaves the assessment unknown. -/
abbrev Observation.withOrderedPair (members : List Member) (evaluate : Member → Member → FactStatus) : FactStatus :=
  ((Observation.orderedPair? members).map (Function.uncurry evaluate)).getD .undetermined

/-- Resolve an operand by one source binding. A second occurrence of the
same key is ambiguous even if both occurrences name the same operand. -/
def Observation.readBinding [BEq Key] (bindings : List (Key × Operand)) (requested : Key)
    (observe : Operand → FactStatus) : FactStatus :=
  match bindings.filter (fun entry => entry.1 == requested) with
  | [(_, operand)] => observe operand
  | _ => .undetermined

/-- Resolve each compiled action at its actual occurrence, then read the
overt subject of the clause owning that occurrence. Missing or ambiguous
structure is a compilation error, not a missing fact about the individual.
The returned keys and participants come from the same realized tree. -/
def ClauseTree.conditionActors (tree : ClauseTree Component) :
    Except ConditionError (List (Lean.Name × (ObjectId × Objects.ObjectRef))) := do
  let plan ← tree.compileBoundConditions (Facts := ObjectId → FactStatus)
  plan.inputs.mapM fun key => do
    return (key, ← tree.conditionActorAt key)

/-- A prohibition can safeguard a right or constrain a power. The link needs
its own dated evidence. Its procedural facts are routed by the subjects of
the actual source clauses, not by an author-provided argument list. -/
def RelationClaims.linkedProhibition {Instant Model : Type} {Component : Type u}
    (expected : NKind)
    (base : RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId) FactStatus)
    (source : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model
      (RulePair.Rule (FactStatus × (BoundCondition → FactStatus)) (NKind × ObjectId) FactStatus))
    (category : ObjectId)
    (evidence : RelationClaims.EvidenceAt Instant) (holder : ObjectId) :
    Except ConditionError (Except FactStatus (ObjectId × (NKind × ObjectId) ×
      (NKind × ObjectId) × (ObjectId → FactStatus))) := do
  let ban := field.select model.expected
  unless source.matchesReading model.reading do throw .invalidScope
  let actorEvidence : ConditionEvidence (ObjectId → Objects.ObjectRef → FactStatus)
      (BoundCondition → FactStatus) := inferInstance
  let _ ← source.prepareConditions actorEvidence (sourceNode field.name)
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
  let identity :=
    ((evidence.classificationAt holder (.category Objects.RelationClaims.identitySystem category)).map
      FactStatus.ofBool).getD .undetermined
  let observed := fun event roles action =>
    ((evidence.answer action ((⟨"role.holder"⟩, holder) :: (⟨"role.event"⟩, event) :: roles)).map
      FactStatus.ofBool).getD .undetermined
  return (base.conclusion (scope, identity)).map fun interest =>
    (holder, interest, ban.effect, fun event =>
      let read := fun action org => match org with
        | .category system kind => observed event
            [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)] action
        | .object id => observed event [(⟨"role.authorityObject"⟩, id)] action
        | .unidentified => .undetermined
      let result := source.queryRule model field
        (scope.and (identity.and (observed event [] ban.effect.2))) read
        (evidence := actorEvidence) (agreement := none)
      (result.toOption.map (·.status)).getD .undetermined)

/-- Read a complete pair by the keys that bind its two facts to the rule.
Source order can vary; missing, unrelated or duplicate keys leave the
assessment unknown. -/
def Observation.withNamedPair [BEq Key] (members : List Member) (key : Member → Key)
    (first second : Key) (evaluate : Member → Member → FactStatus) : FactStatus :=
  Observation.withOrderedPair members fun left right =>
    if first == second then .undetermined
    else if key left == first && key right == second then evaluate left right
    else if key right == first && key left == second then evaluate right left
    else .undetermined


/-- Intersect the caller's scope with the party stipulated by the source. -/
def Observation.partyScope (scope : FactStatus) (stipulated actual : ObjectId) : FactStatus :=
  scope.and (FactStatus.ofBool (actual == stipulated))

/-- Query one generated object-addressed predicate with the same validated
condition plan. The first scope is the authority/party check, independent
of the three case providers. No rule slots or node keys are authored. -/
def ClauseTree.scopedPredicateQuery (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (authority : ObjectId)
    (_valid : (tree.matchesReading model.reading &&
      (tree.prepareConditions
        (inferInstance : ConditionEvidence ScopedPredicateEvidence (ObjectId → FactStatus))
        (sourceNode field.name)).toOption.isSome) = true := by decide +kernel) :
    ObjectId → FactStatus → (ObjectId → FactStatus) →
      (ObjectId → ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus :=
  fun actual force belongs covers conduct =>
    (tree.queryRule model field (Observation.partyScope force authority actual)
      (⟨belongs, covers, conduct⟩ : ScopedPredicateEvidence)
      (agreement := none)).toOption.map (·.status) |>.getD .undetermined


/-- Assess a rule for one classified subject and qualify its effect using
the same applicability. Qualification evidence is independent of the rule. -/
def Observation.assessQualification (rule : RulePair.Rule (FactStatus × FactStatus) Effect FactStatus)
    (subject : ObjectId × ObjectId) (plan : CompiledCondition Facts)
    (observe : FactStatus → Evidence → Context → Facts) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) (evidence : Evidence)
    (context : Context) : FactStatus × FactStatus :=
  let applies := rule.activeStatus (scope, Observation.read subject classify)
  (applies, applies.and (plan.evaluate (observe applies evidence context)))

/-- Check the source-ordered alternatives for a linked classification.
The queried object and the authority of the link stay fixed across alternatives. -/
def Observation.linkedClass (members : List ObjectId) (authority : ObjectId)
    (refines : ObjectId → ObjectId → ObjectId → FactStatus) (object : ObjectId) : FactStatus :=
  FactStatus.any (members.map fun member => Observation.read (object, member, authority) refines)

/-- The case may supply assessed qualifications for particular bound classes.
Keep the original reader for every other class. -/
def Observation.refineClasses (classify : ObjectId → ObjectId → FactStatus)
    (refinements : List (ObjectId × (ObjectId → FactStatus)))
    (object category : ObjectId) : FactStatus :=
  match refinements.lookup category with
  | some assess => assess object
  | none => classify object category

/-- An eligible class can require several source facets of the same object. -/
def Observation.allClasses (classes : List ObjectId)
    (classify : ObjectId → ObjectId → FactStatus) (object : ObjectId) : FactStatus :=
  FactStatus.all (classes.map (classify object))

/-- Read each member against its own evidence path and one shared scope.
The binding supplies the reported key and the ordered operands of the evidence. -/
def Observation.forMembers [Observation Args Reader]
    (scope : FactStatus) (members : List Member) (bind : Member → Key × Args)
    (evidence : Reader) : List (Key × FactStatus) :=
  members.map fun member =>
    let (key, args) := bind member
    (key, scope.and (Observation.read args evidence))

/-- Adapt resolved observations to the generated positional rule input.
The rule's type fixes the size; no article provides a second list of slots. -/
class ObservedConditionInput (Input : Type) where
  fromStatuses : List FactStatus → Option Input

instance : ObservedConditionInput FactStatus where
  fromStatuses
    | [status] => some status
    | _ => none

instance [ObservedConditionInput Rest] : ObservedConditionInput (FactStatus × Rest) where
  fromStatuses
    | status :: rest => (status, ·) <$> ObservedConditionInput.fromStatuses rest
    | [] => none

/-- Identity-addressed observations adapt to a generated positional
input through the same source bindings, without an author-owned tuple map. -/
instance [ObservedConditionInput Rest] :
    ConditionEvidence (ObjectId → FactStatus) (FactStatus × Rest) where
  reader := (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader
  input _ _ observations := ObservedConditionInput.fromStatuses (observations.map (·.2))

/-- Independent case observations. A paired source qualification uses
the related source operand, whereas a shared member qualification uses the
current conjunct. The readers do not select or name any source nodes. -/
private structure QualifiedMemberEvidence where
  perMember : ObjectId → ObjectId → FactStatus
  paired : Option (ObjectId → ObjectId → FactStatus) := none

@[instance_reducible]
private def ConditionEvidence.forQualifiedMember [ObservedConditionInput Input]
    (member : ObjectId) (paired : Bool) : ConditionEvidence.{u} QualifiedMemberEvidence Input where
  reader source category key := do
    let object ← category.conditionObject
    if paired then
      let bound ← (source.boundCondition key).toOption
      match bound.pairedObjects with
      | [] => return fun facts => facts.perMember object member
      | [related] => return fun facts => (facts.paired.map (fun read => read object related)).getD .undetermined
      | _ => none
    else return fun facts => facts.perMember object member
  input _ _ observations := ObservedConditionInput.fromStatuses (observations.map (·.2))

/-- The positions come from the shared native coordination resolver, and
each member supplies its own object binding. The calling rule determines
whether repeated values are distinct legal occurrences. -/
private def ClauseTree.coordinationObjects (group : ClauseTree Component)
    (positions : List Nat) : Except ConditionError (List ObjectId) :=
  positions.mapM fun position => do
    let some member := group.children[position]? | throw .invalidScope
    let some (_, object) := member.value.cat.objectBinding | throw .invalidScope
    return object

/-- Read the semantic head of a realized nominal argument, not any
object mentioned inside a modifier. A directly bound nominal owns its value;
an otherwise unbound phrase must have exactly one actual nominal head. -/
private def ClauseTree.nominalObject? (node : ClauseTree Component) : Option ObjectId := do
  let category := node.value.cat
  guard (category.linguistic == some (.lex .NOUN) || category.linguistic == some (.lex .PROPN))
  if let some (_, object) := category.objectBinding then return object
  let .phrase _ .projection := node.value | none
  let [head] := node.children.filter (fun child =>
    child.value.cat.dependency.isNone &&
      (child.value.cat.linguistic == some (.lex .NOUN) ||
       child.value.cat.linguistic == some (.lex .PROPN) ||
       child.value.cat.linguistic == some (.lex .VERB)) &&
      (match child.value with | .phrase _ .adjunction => false | _ => true)) | none
  -- A coordinated object is not a single nominal head.
  guard (!node.children.any (fun child => child.value.cat.dependency == some .conj))
  head.value.cat.objectBinding.map Prod.snd

/-- A source clause's unique overt nominal subject. An absent or
ambiguous subject cannot silently become the caller's party. -/
private def ClauseTree.subjectObject? (tree : ClauseTree Component) (clause : GornAddress) : Option ObjectId := do
  let some roles := tree.argumentsAt? clause | none
  let [(_, path)] := roles.filter (fun (role, _) => role == .nsubj || role == .csubj) | none
  let some node := tree.subtreeAt path | none
  ClauseTree.nominalObject? node

/-- Gather actual shared subject/action/object frames from verbal
coordination with a direct object. A conjunction of complete clauses
or predicates that carry their own object is not this structure.
This operation supplies grammatical roles only, not a legal effect. -/
def ClauseTree.sharedPredicateArguments (tree : ClauseTree Component) :
    Except ConditionError (List (PredicateArguments ObjectId ObjectId ObjectId)) := do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | throw .invalidScope
  let groups := view.positionedSubtrees.filterMap fun (path, group) => do
    guard (!path.toList.isEmpty && group.value.cat.linguistic == some (.lex .VERB) &&
      group.value.cat.dependency.isNone)
    let positions ← Tree.coordinationMembers group
    let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | none
    guard (parent.value.cat.linguistic == some (.lex .VERB))
    guard (parent.children.any (fun child => child.value.cat.dependency == some .obj))
    return (path, positions)
  if groups.isEmpty then throw .missingRoot
  let rows ← groups.mapM fun (path, positions) => do
    let some group := tree.subtreeAt path | throw .invalidScope
    let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | throw .invalidScope
    let [target] := parent.children.filter (fun child => child.value.cat.dependency == some .obj)
      | throw .invalidScope
    let some object := ClauseTree.nominalObject? target | throw .invalidScope
    let some clause := ClauseTree.enclosingClauseAt? tree path | throw .invalidScope
    -- Do not borrow the actor of an outer clause through an unmodeled
    -- non-finite complement or modifier. Only the local predicate
    -- projection and its explicit conjunct can share this overt subject.
    unless ((List.range path.depth).filter (· > clause.depth)).all (fun depth =>
      (tree.subtreeAt (path.take depth)).any (fun (node : ClauseTree Component) =>
        node.value.cat.linguistic == some (.lex .VERB) &&
          (node.value.cat.dependency.isNone || node.value.cat.dependency == some .conj))) do
      throw .invalidScope
    let some subject := ClauseTree.subjectObject? tree clause | throw .invalidScope
    let actions ← ClauseTree.coordinationObjects group positions
    return actions.map fun action => PredicateArguments.mk subject action object
  return rows.flatten

/-- Validate one actual coordination under the selected rule.
Every local condition must be an explicitly distributive shared adjunct
of that coordination. A move into one member's subtree is not a shared
condition; a collective or unresolved reading must not be distributed. -/
private def ClauseTree.qualifiedMemberObjects (tree : ClauseTree Component)
    (field : Lean.Name) : Except ConditionError (List ObjectId) :=
  match tree.ruleOccurrence (sourceNode field) with
  | .error problem => .error problem
  | .ok (_, part, _) => do
    let some view := part.layout.tree? (part.components.map (·.text)) | throw .invalidScope
    let [(index, positions)] := view.children.zipIdx.filterMap (fun (node, i) =>
      (Tree.coordinationMembers node).map (i, ·)) | throw .invalidScope
    let some group := part.children[index]? | throw .invalidScope
    let members ← ClauseTree.coordinationObjects group positions
    unless members.eraseDups.length == members.length do throw .invalidScope
    let conditions := part.positionedSubtrees.filterMap fun (path, node) =>
      if node.value.cat.conditionInput.isSome then some path.toList else none
    if conditions.isEmpty then throw .missingOperand
    let edges := view.sharedAdjunctAttachments
    unless conditions.all (fun path => positions.all (fun target =>
      edges.any (fun edge => edge.distribution == .distributive && edge.target == [index, target] &&
        edge.source.length == 1 && edge.source == path.take 1))) do throw .invalidScope
    return members

/-- Apply the existing generated rule to the actual typed coordination.
The evidence provider sees the selected qualification and member. It
cannot choose source paths, overwrite the member collection, or move an
adjunct into another rule's scope. -/
private def ClauseTree.queryQualifiedMembersWith [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (facts : QualifiedMemberEvidence) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) := do
  let members ← tree.qualifiedMemberObjects field.name
  members.mapM fun member => do
    let paired := facts.paired.isSome
    let answer ← tree.queryRule model field scope facts
      (evidence := ConditionEvidence.forQualifiedMember member paired) (agreement := none)
    -- A caller supplying paired facts needs an actual paired source
    -- condition. A lost modifier must not degrade into a member lookup.
    if paired then
      unless answer.observations.any (fun (key, _) =>
        (tree.boundCondition key).toOption.any (fun bound => bound.pairedObject?.isSome)) do
        throw .invalidScope
    return (answer.candidate.expected, member, answer.status)

def ClauseTree.queryQualifiedMembers [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (observe : ObjectId → ObjectId → FactStatus) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) :=
  tree.queryQualifiedMembersWith model field scope ⟨observe, none⟩

/-- The same query with an overt stipulated party and independently
observed local source pairs. The party, paired modifier, and members come
from the selected rule's realized clause, not enumerated author operands. -/
def ClauseTree.queryQualifiedMembersForParty [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (party : ObjectId) (paired observe : ObjectId → ObjectId → FactStatus) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) :=
  match tree.ruleOccurrence (sourceNode field.name) with
  | .error problem => .error problem
  | .ok (path, _, _) => do
    let some clause := tree.enclosingClauseAt? path | throw .invalidScope
    let some subject := ClauseTree.subjectObject? tree clause | throw .invalidScope
    tree.queryQualifiedMembersWith model field
      (Observation.partyScope scope subject party) ⟨observe, some paired⟩

/-- A caller selects a factual case contract, not a source wiring
procedure. The ordinary and shared-member evaluations use the same
source rule and its actual node identity. -/
class SourceQueryEvaluation (Value Case : Type) (Result : outParam Type) where
  evaluate {Component : Type u} : SourceQuery Component Value → Case → Result

def SourceQuery.evaluate (query : SourceQuery Component Value) (facts : Case)
    [SourceQueryEvaluation.{u} Value Case Result] : Result :=
  SourceQueryEvaluation.evaluate query facts

structure RuleCase (Facts : Type) where
  scope : FactStatus
  facts : Facts

instance [ConditionEvidence.{u} Facts Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      (RuleCase Facts) (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := query.tree.queryRule query.model query.field
    facts.scope facts.facts (agreement := none)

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
theorem SourceQuery.evaluatePaired_eq
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (facts : PairedRuleCase)
    (valid : (query.tree.matchesReading query.reading &&
      (query.tree.pairedObjectBindings (sourceNode query.name)).toOption.isSome) = true) :
    query.evaluate facts = .ok
      (query.tree.derivePairedQuery query.model query.field facts.scope valid facts.observe) := by
  change (if h : _ = true then _ else _) = _
  rw [dite_eq_left valid]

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
    (valid : query.hasRuleSource = true) :
    query.evaluate facts = .ok (RelationClaims.inScope query.value facts.actor facts.action facts.matter facts.facts) := by
  change (if query.hasRuleSource then _ else _) = _
  simp [valid]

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
    let selected ← query.tree.selectSyntaxModel facts.choice defaultModel [query.value]
    if let some key := facts.choice then
      let some expected := query.syntaxOrigins | throw .invalidCandidateTree
      let some actual := query.tree.syntaxOrigins? | throw .invalidCandidateTree
      unless (expected.filter (·.key == key)) == (actual.filter (·.key == key)) &&
          (expected.filter (·.key == key)).length == 1 do
        throw .invalidCandidateTree
    return selected

/-- The actual nominal head of each listed constituent, including a
nested coordination. A modifier is not another member. -/
private def ClauseTree.nominalMembers? (node : ClauseTree Component) : Option (List ObjectId) :=
  (node.fold fun label (children : List (ClauseTree Component × Option (List ObjectId))) =>
    let current : ClauseTree Component := RoseTree.node label (children.map Prod.fst)
    let members : Option (List ObjectId) := do
      let view ← current.layout.tree? (current.components.map (·.text))
      match Tree.coordinationMembers view with
      | some positions =>
        let groups ← positions.mapM fun index => do
          let some child := children[index]? | none
          child.2
        return groups.flatten
      | none => return [← current.nominalObject?]
    (current, members)).2

/-- A locally realized verbal head. Unmarked competing predicate heads
are ambiguous; a bound verb in a dependent subtree cannot fill this role. -/
private def ClauseTree.predicateHead? (node : ClauseTree Component) : Option ObjectId := do
  let [head] := node.children.filter fun child =>
    child.value.cat.linguistic == some (.lex .VERB) &&
      child.value.cat.dependency.isNone && child.value.cat.objectBinding.isSome | none
  let (_, action) ← head.value.cat.objectBinding
  return action

/-- Read the actual nominal argument of a local oblique constituent. -/
private def ClauseTree.obliqueArgument? (node : ClauseTree Component) :
    Option (ClauseTree Component) := do
  let [oblique] := node.children.filter (fun child => child.value.cat.dependency == some .obl) | none
  if oblique.value.cat.linguistic == some (.lex .ADP) then
    let [argument] := oblique.children.filter (fun child =>
      child.value.cat.linguistic == some (.lex .NOUN) ||
      child.value.cat.linguistic == some (.lex .PROPN)) | none
    return argument
  else return oblique

/-- Read a local verb and its overt oblique argument. The inner nominal
of an adpositional phrase supplies the argument, never an arbitrary
object mentioned elsewhere under the modifier. -/
private def ClauseTree.obliquePredicate? (node : ClauseTree Component) : Option (ObjectId × ObjectId) := do
  let action ← node.predicateHead?
  let some oblique := node.obliqueArgument? | none
  let recipient ← ClauseTree.nominalObject? oblique
  return (action, recipient)

/-- A coordinated modifier owns its own ordered predicate / oblique
pairs. There is no caller-written list of goals or recipients. -/
private def ClauseTree.modifierGoalPairs? (node : ClauseTree Component) :
    Option (List (ObjectId × ObjectId)) := do
  let groups : List (ClauseTree Component × List Nat) := node.subtrees.filterMap fun (part : ClauseTree Component) => do
    if part.value.cat.linguistic != some (.lex .VERB) then none else do
    let some view := part.layout.tree? (part.components.map (·.text)) | none
    let some positions := Tree.coordinationMembers view | none
    return (part, positions)
  match groups with
  | [(group, positions)] =>
    positions.mapM fun index => do
      let some member := group.children[index]? | none
      ClauseTree.obliquePredicate? member
  | [] =>
    let [pair] := node.subtrees.filterMap ClauseTree.obliquePredicate? | none
    return [pair]
  | _ => none

/-- Ask about the fulfillment of the actual listed modifier goals under
a selected attachment reading. Non-covered members are not failures
and must remain absent. -/
structure ScopedModifierGoalsCase where
  choice : Option Lean.Name
  party : ObjectId
  observe : ObjectId → ObjectId → ObjectId → FactStatus

instance {defaultModel : Model} {observeModel : Model → Input → Output} :
    SourceQueryEvaluation.{u} (SyntaxModelAlternative defaultModel observeModel)
      ScopedModifierGoalsCase (Except SyntaxSelectionError (List (ObjectId × Option FactStatus))) where
  evaluate query facts := do
    let _ ← query.evaluate (⟨facts.choice⟩ : SyntaxChoiceCase)
    let some attachments := query.tree.resolvedSyntaxAttachments? | throw .invalidCandidateTree
    let [attachment] := attachments.filter (·.origin.key == query.value.key) | throw .invalidCandidateTree
    let [original] := (query.syntaxOrigins.getD []).filter (·.key == query.value.key) | throw .invalidCandidateTree
    unless original == attachment.origin do throw .invalidCandidateTree
    let [baseline] := attachment.fromTargets | throw .invalidCandidateTree
    let some origin := query.tree.subtreeAt baseline | throw .invalidCandidateTree
    let some allMembers := (ClauseTree.nominalMembers? origin) | throw .invalidCandidateTree
    let target := if facts.choice.isSome then attachment.target else baseline
    let some targeted := query.tree.subtreeAt target | throw .invalidCandidateTree
    let some covered := (ClauseTree.nominalMembers? targeted) | throw .invalidCandidateTree
    unless allMembers.eraseDups.length == allMembers.length && covered.all allMembers.contains do
      throw .invalidCandidateTree
    let [modifiers] := attachment.modifiers | throw .invalidCandidateTree
    let goals ← modifiers.mapM fun path => do
      let some modifier := query.tree.subtreeAt path | throw .invalidCandidateTree
      let some rows := (ClauseTree.modifierGoalPairs? modifier) | throw .invalidCandidateTree
      return rows
    let some clause := query.tree.enclosingClauseAt? attachment.host | throw .invalidCandidateTree
    let some party := query.tree.subjectObject? clause | throw .invalidCandidateTree
    if party != facts.party then return []
    return allMembers.map fun member =>
      (member, if covered.contains member then
        some (FactStatus.all (goals.flatten.map fun (action, recipient) =>
          facts.observe member action recipient)) else none)

/-- Nominal qualifications preserve the difference between a lexical
compound and a separately attached nominal modifier. They are source
roles, not a claim that the corresponding legal facts are established. -/
structure NominalArgument where
  object : ObjectId
  compounds : List ObjectId
  adjuncts : List ObjectId
  deriving Repr

private def ClauseTree.nominalArgument? (node : ClauseTree Component) : Option NominalArgument := do
  let object ← node.nominalObject?
  let compounds ← (node.children.filter (fun child =>
    child.value.cat.dependency == some .compound)).mapM fun child =>
      child.value.cat.objectBinding.map Prod.snd
  let adjuncts ← (node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .NOUN) ||
        category.linguistic == some (.lex .PROPN)
    | _ => false)).mapM fun child => do
      -- Membership inside a nominal adjunct is independent of its
      -- attachment to the external head. Inspect just its projection.
      let .phrase cat .adjunction := child.value | none
      let internal : ClauseTree Component := RoseTree.node (.phrase cat .projection) child.children
      ClauseTree.nominalMembers? internal
  return ⟨object, compounds, adjuncts.flatten⟩

/-- Actual source operands of a purpose-linked relational objective.
The implemented action, goal marker, and achieved relation are distinct. -/
structure RelationPurposeFrame where
  actor : ObjectId
  action : ObjectId
  argument : NominalArgument
  goal : ObjectId
  relation : ObjectId
  left : NominalArgument
  right : NominalArgument
  deriving Repr

private def ClauseTree.relationPurposeFrame? (tree : ClauseTree Component) :
    Option RelationPurposeFrame := do
  let links := tree.positionedSubtrees.filterMap fun (path, part) =>
    match part.value.cat.link with
    | some (.purpose, some support, some focus) => some (path, support, focus)
    | _ => none
  let [(path, support, focus)] := links | none
  let some parent := tree.subtreeAt path | none
  let some main := parent.children[focus]? | none
  let some goal := parent.children[support]? | none
  let some outer := tree.enclosingClauseAt? path | none
  let actor ← tree.subjectObject? outer
  let action ← ClauseTree.predicateHead? main
  let [object] := main.children.filter (fun child => child.value.cat.dependency == some .obj) | none
  let argument ← ClauseTree.nominalArgument? object
  let goalKey ← ClauseTree.predicateHead? goal
  let [embedded] := goal.children.filter (fun child =>
    child.value.cat.linguistic == some .S && child.value.cat.dependency == some .ccomp) | none
  let [subject] := embedded.children.filter (fun child =>
    child.value.cat.dependency == some .nsubj) | none
  let [predicate] := embedded.children.filter (fun child =>
    child.value.cat.linguistic == some (.lex .VERB) && child.value.cat.dependency.isNone) | none
  let left ← ClauseTree.nominalArgument? subject
  let relation ← ClauseTree.predicateHead? predicate
  let some counterpart := ClauseTree.obliqueArgument? predicate | none
  let right ← ClauseTree.nominalArgument? counterpart
  return ⟨actor, action, argument, goalKey, relation, left, right⟩

/-- Evidence may concern the already interpreted objects directly, or
their independently observed source qualifications. Neither form supplies
the source operands, and neither treats implementation as proof of the goal. -/
inductive RelationPurposeEvidence where
  | direct (present : ObjectId → FactStatus)
      (implements : ObjectId → ObjectId → FactStatus)
      (related : ObjectId → ObjectId → ObjectId → FactStatus)
  | qualified (observes : ObjectId → ObjectId → FactStatus)
      (includes : ObjectId → ObjectId → ObjectId → FactStatus)
      (implements : ObjectId → ObjectId → ObjectId → FactStatus)
      (related : ObjectId → ObjectId → ObjectId → FactStatus)

structure RelationPurposeCase where
  party : ObjectId
  evidence : RelationPurposeEvidence

private def RelationPurposeFrame.evaluate (frame : RelationPurposeFrame) (facts : RelationPurposeCase) :
    Option (FactStatus × FactStatus) := do
  let scope := FactStatus.ofBool (facts.party == frame.actor)
  match facts.evidence with
  | .direct present implements related =>
    return (scope.and (implements frame.action frame.argument.object),
      scope.and (FactStatus.all [present frame.left.object, present frame.right.object,
        related frame.relation frame.left.object frame.right.object]))
  | .qualified observes includes implements related =>
    -- These are roles of the actual qualified arguments. If a requisite
    -- source qualification is absent the detailed question is not defined.
    guard (!frame.left.adjuncts.isEmpty && !frame.right.compounds.isEmpty &&
      !frame.right.adjuncts.isEmpty && !frame.argument.compounds.isEmpty)
    let implementation := FactStatus.all (frame.argument.compounds.map
      (implements frame.action frame.argument.object))
    let left := FactStatus.all (frame.left.adjuncts.map (fun key => observes key frame.left.object))
    let right := FactStatus.all (frame.right.compounds.flatMap fun head =>
      frame.right.adjuncts.map (includes frame.right.object head))
    return (scope.and implementation, scope.and (FactStatus.all [left, right,
      related frame.relation frame.left.object frame.right.object]))

instance : SourceQueryEvaluation.{u} (LegalModel Model) RelationPurposeCase
    (Except ConditionError (FactStatus × FactStatus)) where
  evaluate query facts := do
    unless query.tree.matchesReading query.reading &&
        query.value.reading.source == query.reading.source do throw .invalidScope
    let some frame := query.tree.relationPurposeFrame? | throw .invalidScope
    let some value := frame.evaluate facts | throw .invalidScope
    return value

/-- Case evidence for an activity whose actor is qualified by a relation
and whose range is prescribed externally. The caller supplies a requested
action/object pair, never the legal list of available pairs. -/
structure ActivityRangeEvidence where
  eligible : ObjectId → ObjectId → ObjectId → FactStatus
  sourced : Option (ObjectId → ObjectId → FactStatus)
  within : ObjectId → ObjectId → ObjectId → FactStatus
  action : ObjectId
  target : ObjectId

/-- Find the local subject qualification, not an unrelated verb in the
sentence or a term with a similar name. -/
private def ClauseTree.qualificationPair? (node : ClauseTree Component) :
    Option (ObjectId × ObjectId) := do
  let [modifier] := node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .VERB)
    | _ => false) | none
  let relation ← ClauseTree.predicateHead? modifier
  let [argument] := modifier.children.filter (fun child => child.value.cat.dependency == some .obj) | none
  let object ← ClauseTree.nominalObject? argument
  return (relation, object)

/-- The authority of a prescribed range is its own overt, bound subject.
The prescription and the range's object are separate roles. -/
private def ClauseTree.rangePrescription? (node : ClauseTree Component) :
    Option (ObjectId × ObjectId) := do
  let [modifier] := node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .VERB)
    | _ => false) | none
  let prescription ← ClauseTree.predicateHead? modifier
  let [actor] := modifier.children.filter (fun child => child.value.cat.dependency == some .nsubj) | none
  let law ← ClauseTree.nominalObject? actor
  return (law, prescription)

/-- The common range must actually attach distributively to each local
activity condition. A move to one conjunct cannot establish all of them. -/
private def ClauseTree.distributedActivityRange (tree : ClauseTree Component)
    (range : GornAddress) : Bool := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return false
  let source := range.toList.dropLast
  let edges := view.sharedAdjunctAttachments.filter (fun edge => edge.source == source)
  let [groupPath] := (edges.map (·.target.dropLast)).eraseDups | return false
  let some group := view.subtreeAt ⟨groupPath⟩ | return false
  let some positions := Tree.coordinationMembers group | return false
  let paths := positions.map (fun position => groupPath ++ [position])
  return edges.length == paths.length && paths.all fun path =>
    edges.any (fun edge => edge.distribution == .distributive && edge.target == path) &&
      (tree.subtreeAt ⟨path⟩).any (fun constituent =>
        (constituent.children.filter (fun child => child.value.cat.linguistic == some (.lex .VERB) &&
          child.value.cat.conditionInput.isSome)).length == 1)

/-- Every selected activity has its own distributed legal-range attachment.
Check only that structural scope, not unrelated conditions of other clauses. -/
private def ClauseTree.activityRangeAttached (tree : ClauseTree Component)
    (activity : GornAddress) : Bool := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return false
  let target := activity.toList.dropLast
  let [edge] := view.sharedAdjunctAttachments.filter fun edge =>
    edge.distribution == .distributive && edge.target == target | return false
  let some source := tree.subtreeAt ⟨edge.source⟩ | return false
  let [(range, index)] := source.children.zipIdx.filter
    (fun (child, _) => child.value.cat.linguistic == some (.lex .NOUN) &&
      child.children.any (fun head => head.value.cat.conditionInput.isSome &&
        head.value.cat.conditionObject == ClauseTree.nominalObject? child)) | return false
  return (ClauseTree.rangePrescription? range).isSome &&
    tree.distributedActivityRange ⟨edge.source ++ [index]⟩

/-- Adapt the common rule's own condition observations, not a second
hand-built applicability expression or an independently supplied action list. -/
instance [ObservedConditionInput Input] : ConditionEvidence.{u} ActivityRangeEvidence Input where
  reader source _ key := do
    let (path, object) ← source.conditionObjectAt? key
    let some node := source.subtreeAt path | none
    let category := node.value.cat
    let parentPath : GornAddress := ⟨path.toList.dropLast⟩
    let some parent := source.subtreeAt parentPath | none
    if category.linguistic == some (.lex .NOUN) then do
      guard (ClauseTree.nominalObject? parent == some object)
      if parent.value.cat.dependency == some .nsubj then do
        let (relation, target) ← ClauseTree.qualificationPair? parent
        return fun facts => facts.eligible object relation target
      else do
        let (law, prescription) ← ClauseTree.rangePrescription? parent
        guard (source.distributedActivityRange parentPath)
        return fun facts =>
          let within := facts.within object facts.action facts.target
          match facts.sourced with
          | none => within
          | some read => (read law prescription).and within
    else if category.linguistic == some (.lex .VERB) then do
      guard (ClauseTree.predicateHead? parent == some object &&
        source.activityRangeAttached path)
      let [target] := parent.children.filter (fun child => child.value.cat.dependency == some .obj) | none
      let members ← ClauseTree.nominalMembers? target
      return fun facts => FactStatus.ofBool (object == facts.action && members.contains facts.target)
    else none
  input _ _ observations := ObservedConditionInput.fromStatuses (observations.map (·.2))

/-- When every source condition names an object, the generated rule is
identity-addressed. Preserve the same observed statuses through that input
rather than creating a new positional rule or rereading case facts. -/
instance : ConditionEvidence ActivityRangeEvidence (ObjectId → FactStatus) where
  reader := (inferInstance : ConditionEvidence ActivityRangeEvidence FactStatus).reader
  input source _ observations := source.objectObservationInput observations

/-- A question about the selected named word or phrase itself, distinct
from evaluation of a legal rule or any facts supplied by a caller. -/
inductive SourceNodeCase where
  | selected

structure SourceNodeConclusion (Value : Type) where
  model : LegalModel Value
  node : Lean.Name
  path : GornAddress
  quotation : String

instance : SourceQueryEvaluation.{u} Value SourceNodeCase
    (Except ConditionError (SourceNodeConclusion Value)) where
  evaluate query
    | .selected => do
      unless query.tree.matchesReading query.reading do throw .invalidScope
      let name := sourceNode query.name
      let some (path, part) := query.tree.fieldOccurrence? name | throw .missingRoot
      return ⟨query.model, name, path, String.join (part.components.map (·.text))⟩

/-- The sentence's structural query exposes actual grammatical frames;
the caller does not request a legal effect or choose source operands. -/
inductive SourceStructureCase where
  | predicateFrames

instance : SourceQueryEvaluation.{u} (LegalModel Model) SourceStructureCase
    (Except ConditionError (List (PredicateArguments ObjectId ObjectId ObjectId))) where
  evaluate query
    | .predicateFrames =>
      if query.tree.matchesReading query.reading then query.tree.sharedPredicateArguments else .error .invalidScope

structure QualifiedMemberCase where
  scope : FactStatus
  observe : ObjectId → ObjectId → FactStatus

structure PartyQualifiedMemberCase where
  scope : FactStatus
  party : ObjectId
  paired : ObjectId → ObjectId → FactStatus
  observe : ObjectId → ObjectId → FactStatus

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      QualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembers query.model query.field facts.scope facts.observe

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      PartyQualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembersForParty query.model query.field
    facts.scope facts.party facts.paired facts.observe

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

/-- Read the eligibility of each action's own classified recipient. Details
of performance are preserved on the source action and do not decide eligibility. -/
abbrev Observation.classifiedActions
    (actions : List Observation.ClassifiedAction) (scope : FactStatus)
    (eligible : ObjectId → FactStatus) : List (ObjectId × FactStatus) :=
  Observation.forMembers scope actions (fun member => (member.action, member.recipient)) eligible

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

/-- Apply a rule to the same two source classes and directed legal boundary
as the queried conduct. An unsupported reading leaves the query unresolved. -/
def Observation.onBoundRelation
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) Effect FactStatus)
    (classes : ObjectId × ObjectId) (action : ObjectId)
    (target : Objects.PropertyAttribution ObjectId (ObjectId × Boundary))
    (supports : Bool) (scope : FactStatus) (classify : ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → Boundary → FactStatus) : FactStatus :=
  ((CompiledCondition.ofRule rule).underReading supports).evaluate
    (scope, classify classes.1, classify classes.2,
      observe action target.subject target.property.1 target.property.2)

/-- Source interpretation is an independent precondition of assessment.
Even conclusive case evidence cannot supply a missing interpretation. -/
abbrev Observation.onReading (supported : Bool) (assessment : FactStatus) : FactStatus :=
  (CompiledCondition.fact.underReading supported).evaluate assessment

/-- The selected universal reading licenses this assessment. An unsupported
quantifier leaves it unresolved even when the evidence could decide the case. -/
abbrev Observation.onUniversal (quantifier : LegalModel.ScopeQuantifier)
    (assessment : FactStatus) : FactStatus :=
  Observation.onReading (quantifier == .universal) assessment

/-- Keep the selected rule and a report computed by that same rule together. -/
abbrev Observation.ruleWithReport (rule : RulePair.Rule Facts Effect FactStatus)
    (report : RulePair.Rule Facts Effect FactStatus → Report) : RulePair.Rule Facts Effect FactStatus × Report :=
  (rule, report rule)

/-- The class quantifier governs membership in that branch. One established
branch is sufficient; an unsupported quantifier leaves that branch unresolved. -/
def Observation.universalClassMembership (classes : List (LegalModel.ScopeQuantifier × ObjectId))
    (belongs : ObjectId → FactStatus) : FactStatus :=
  FactStatus.any <| classes.map fun (quantifier, category) =>
    Observation.onUniversal quantifier (belongs category)

/-- A norm can supply claims for multiple directed objects. Preserve the
distinction between unresolved applicability and a known empty result. -/
def Observation.directedConclusions (objects : List ObjectId) (effect : Effect)
    (supported : Bool) (status : FactStatus) : Option (List (Objects.PropertyAttribution ObjectId Effect)) :=
  match (CompiledCondition.fact.underReading supported).evaluate status with
  | .undetermined => none
  | .negated => some []
  | .established => some (objects.map fun object => ⟨object, effect⟩)

/-- The two identifiers follow the evidence interface's argument order.
Bind them once across the independent observations of that occurrence. -/
def Observation.inOccurrence [Observation (First × ObjectId × Args) Reader]
    (context : First × ObjectId) (keys : Args) (evidence : Reader) : FactStatus :=
  Observation.read (context.1, context.2, keys) evidence

/-- Retain the applicability and both raw reports for one case. Each
report keeps its own ordered operands and evidence reader. -/
def Observation.independentReports
    [Observation (First × ObjectId × Left) LeftReader]
    [Observation (First × ObjectId × Right) RightReader]
    (context : First × ObjectId) (applicable : FactStatus)
    (left : Left) (leftReader : LeftReader)
    (right : Right) (rightReader : RightReader) : FactStatus × FactStatus × FactStatus :=
  (applicable, Observation.inOccurrence context left leftReader,
    Observation.inOccurrence context right rightReader)

/-- Refine general applicability with the case conditions, and preserve
raw performance independently of fulfillment of the resulting requirement. -/
def Observation.assessPerformance (general : FactStatus) (conditions : List FactStatus)
    (performance : FactStatus) : FactStatus × FactStatus × FactStatus :=
  let applicable := conditions.foldl FactStatus.and general
  (applicable, performance, applicable.and performance)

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

/-- Apply the selected rule with its own ordering of the two observations. -/
abbrev Observation.subjectQualificationAt
    [Observation (ObjectId × Class) ClassReader]
    [Observation (Time × ObjectId × Key) RecordReader]
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus) Effect FactStatus)
    (order : FactStatus × FactStatus → FactStatus × FactStatus)
    (category : Class) (key : Key)
    (instant : Time) (subject : ObjectId) (scope : FactStatus)
    (classify : ClassReader) (record : RecordReader) : FactStatus :=
  rule.activeStatus (scope, order
    (Observation.subjectFactsAt category key instant subject scope classify record).2)

/-- Evaluate the selected rule for each source member. Membership and evidence
operands can depend on its actual effect. -/
abbrev Observation.memberStatuses (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (facts : Effect → Member → Facts) :
    List (Effect × Member × FactStatus) :=
  (members rule.effect).map fun member => (rule.effect, member, rule.activeStatus (facts rule.effect member))

/-- Bind the applicable class branches from the selected reading. The primary
branch is required; an absent later branch has no case evidence. An attached
branch with the wrong source classification invalidates the binding. -/
def Observation.retainedClassProtection [BEq Class]
    (classes : Class × Class × Class)
    (primary : ObjectId × Class) (additional extension : Option (ObjectId × Class))
    (objects : Objects.PropertyAttribution ObjectId (List ObjectId))
    (protection : Bool → Bool →
      RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) Effect FactStatus) :
    Option (ObjectId →
      RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) Effect FactStatus ×
      (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
        List (Effect × ObjectId × FactStatus))) := do
  guard (primary.2 == classes.1 && additional.all (fun entry => entry.2 == classes.2.1) &&
    extension.all (fun entry => entry.2 == classes.2.2))
  let rule := protection additional.isSome extension.isSome
  return fun holder =>
    (rule, fun scope actor classify lawful =>
      Observation.memberStatuses rule (fun _ => objects.property) (fun _ member =>
        (Observation.partyScope scope holder actor, classify primary.1,
          additional.elim .negated (classify ∘ Prod.fst),
          extension.elim .negated (classify ∘ Prod.fst),
          Observation.read (objects.subject, member) lawful)))

/-- Use the actual rule's effect members and one applicability status. -/
abbrev Observation.sharedApplicability (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (facts : Facts) : List (Member × FactStatus) :=
  let applies := rule.activeStatus facts
  (members rule.effect).map (·, applies)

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

/-- The qualifying relation keeps its source orientation, independently of
which participant owes the action and which participant receives it. -/
def Observation.relativeActionsAt
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus) (Effect × List ObjectId) FactStatus)
    (qualification : ObjectId) (relationOrder : ObjectId × ObjectId → ObjectId × ObjectId)
    (event actor recipient : ObjectId) (scope : FactStatus)
    (relation qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=
  let (subject, object) := relationOrder (actor, recipient)
  let related := Observation.inOccurrence (event, subject) object relation
  let qualified := Observation.inOccurrence (event, object) qualification qualify
  let due := rule.activeStatus (scope, qualified, related)
  (Observation.eventActions (rule.effect.2.map (·, recipient)) (event, actor) due none performed).map
    fun ((action, _), applies, observed) => (action, applies, observed)

/-- Applicability, procedural evidence, and fulfilled performance retain
their own results, even when the remaining inputs describe the same occurrence. -/
def Observation.fulfillment (duty procedure performance : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  (duty, procedure, duty.and (procedure.and performance))

/-- Check the selected occurrence. All observations use the same actor and
event, but class membership is an independent observation of the actor. -/
def Observation.fulfillmentAt
    [Observation (ObjectId × Subject) SubjectReader]
    [Observation (ObjectId × ObjectId × Trigger) TriggerReader]
    [Observation (ObjectId × ObjectId × Basis) BasisReader]
    [Observation (ObjectId × ObjectId × Performance) PerformanceReader]
    [Observation (ObjectId × ObjectId × Manner) MannerReader]
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus) Effect FactStatus)
    (subject : Subject) (trigger : Trigger) (basis : Basis) (performance : Performance) (manner : Manner)
    (scope : FactStatus) (actor event : ObjectId) (classify : SubjectReader)
    (occurred : TriggerReader) (authorized : BasisReader) (performed : PerformanceReader)
    (qualified : MannerReader) : FactStatus × FactStatus × FactStatus :=
  let duty := rule.activeStatus (scope, Observation.read (actor, subject) classify,
    Observation.inOccurrence (actor, event) trigger occurred)
  let basisEvidence := Observation.inOccurrence (actor, event) basis authorized
  let act := Observation.inOccurrence (actor, event) performance performed
  Observation.fulfillment duty basisEvidence (act.and (Observation.inOccurrence (actor, event) manner qualified))

/-- A classification-based duty can be assessed against one observed act
and its source operands without treating performance as a premise of duty. -/
def Observation.performanceOf [Observation (ObjectId × Action × Basis) Reader]
    (rule : RulePair.Rule (FactStatus × Eligible) Effect FactStatus) (action : Action) (basis : Basis)
    (scope : FactStatus) (actor : ObjectId) (eligible : Eligible) (performed : Reader) :
    Effect × FactStatus × FactStatus :=
  let assessed := Observation.fulfillment (rule.activeStatus (scope, eligible)) .established
    (Observation.read (actor, action, basis) performed)
  (rule.effect, assessed.1, assessed.2.2)

/-- One implementation case with its source report key, ordered conduct
operands and independently required facts. Both kinds of indexed facts are
read in the same actor context. -/
structure Observation.ActionEvidence (Qualification : Type) where
  action : ObjectId
  report : ObjectId
  object : ObjectId
  participant : ObjectId
  qualifications : List Qualification := []

def Observation.ActionEvidence.assess [Observation (ObjectId × Qualification) Reader]
    (rows : List (Observation.ActionEvidence Qualification)) (scope : FactStatus)
    (actor : ObjectId) (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : Reader) : List (ObjectId × ObjectId × FactStatus) :=
  rows.map fun row =>
    (row.action, row.report, scope.and (Observation.read (actor, row.action, row.object, row.participant) conduct
      |>.and (FactStatus.all (row.qualifications.map fun keys => Observation.read (actor, keys) qualifies))))

/-- A coordinated requirement contributes its report keys independently of
evidence needed for the implementation of that requirement. -/
structure Observation.ActionPlan where
  requirements : List (Option NKind × ObjectId)
  implementation : List (Observation.ActionEvidence (ObjectId × ObjectId × ObjectId)) := []

def Observation.ActionPlan.implementationOf (action : ObjectId) (target : ObjectId × ObjectId) :
    Observation.ActionPlan :=
  ⟨[(none, target.1)], [⟨action, target.2, target.1, target.2, []⟩]⟩

def Observation.ActionPlan.qualifiedAspects (action : ObjectId)
    (targets : (ObjectId × List ObjectId) × (ObjectId × ObjectId)) : Observation.ActionPlan :=
  let ((object, aspects), (role, participant)) := targets
  ⟨aspects.map (fun aspect => (none, aspect)),
    aspects.map fun aspect => ⟨action, aspect, object, aspect, [(aspect, role, participant)]⟩⟩

def Observation.ActionPlan.improvement (manner action : ObjectId) (targets : List (ObjectId × ObjectId)) :
    Observation.ActionPlan :=
  ⟨targets.map (fun (_, target) => (none, target)),
    targets.map fun (work, target) => ⟨action, work, target, work, [(action, target, manner)]⟩⟩

def Observation.ActionPlan.purpose (kind : NKind) (target : ObjectId) : Observation.ActionPlan :=
  ⟨[(some kind, target)], []⟩

def Observation.ActionPlan.responsibilities
    (plans : List Observation.ActionPlan) (defaultKind : NKind) (status : FactStatus) : List (NKind × ObjectId × FactStatus) :=
  plans.flatMap fun plan => plan.requirements.map fun (kind, target) => (kind.getD defaultKind, target, status)

def Observation.ActionPlan.assess (plans : List Observation.ActionPlan)
    (classification : ObjectId × ObjectId) (scope : FactStatus)
    (actor : ObjectId) (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct qualifies : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × ObjectId × FactStatus) :=
  Observation.ActionEvidence.assess (plans.flatMap (·.implementation))
    (scope.and (Observation.read (actor, classification) classify)) actor conduct qualifies

/-- A predicate's directed object and its participant have different
evidence roles. A coordinate object has separately reported alternatives;
qualifications stay attached to the object that supplies them. -/
structure Observation.ActionTarget where
  objects : List ObjectId
  participant : ObjectId
  qualifiers : List ObjectId := []
  reportObjects : Bool := false

def Observation.ActionTarget.direct (object participant : ObjectId) : Observation.ActionTarget :=
  ⟨[object], participant, [], false⟩

def Observation.ActionTarget.alternatives (objects : List ObjectId) (participant : ObjectId) :
    Observation.ActionTarget :=
  ⟨objects, participant, [], true⟩

def Observation.ActionTarget.modified (participant qualifier object : ObjectId) :
    Observation.ActionTarget :=
  ⟨[object], participant, [qualifier], false⟩

/-- An action and its own manner, independent of the qualifications of its object. -/
structure Observation.QualifiedAction where
  action : ObjectId
  target : Observation.ActionTarget
  manner : List ObjectId := []

def Observation.QualifiedAction.direct (action : ObjectId) (target : Observation.ActionTarget) :
    Observation.QualifiedAction :=
  ⟨action, target, []⟩

def Observation.QualifiedAction.withManner
    (manner action : ObjectId) (target : Observation.ActionTarget) : Observation.QualifiedAction :=
  ⟨action, target, [manner]⟩

def Observation.QualifiedAction.forParticipant (manner participant action : ObjectId) :
    Observation.QualifiedAction :=
  Observation.QualifiedAction.withManner manner action (.direct participant participant)

def Observation.QualifiedAction.mannerKeys (actions : List Observation.QualifiedAction) :
    List (ObjectId × ObjectId) :=
  actions.flatMap fun action => action.manner.map fun key => (action.action, key)

def Observation.QualifiedAction.responsibilities
    (actions : List Observation.QualifiedAction) (kind : NKind)
    (eligibility : FactStatus → (ObjectId → FactStatus) → FactStatus)
    (scope : FactStatus) (classify : ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let active := eligibility scope classify
  actions.flatMap fun action =>
    let subjects := if action.target.reportObjects then action.target.objects else [action.action]
    subjects.map fun subject => (kind, subject, active)

def Observation.QualifiedAction.assess
    (actions : List Observation.QualifiedAction)
    (eligibility : FactStatus → (ObjectId → FactStatus) → FactStatus)
    (scope : FactStatus) (person : ObjectId) (classify : ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × ObjectId × FactStatus) :=
  let active := eligibility scope (classify person)
  let rows := actions.flatMap fun action =>
    let qualifications := (action.manner ++ action.target.qualifiers).map fun key => (action.action, key)
    action.target.objects.map fun object =>
      (⟨action.action, object, object, action.target.participant, qualifications⟩ :
        Observation.ActionEvidence (ObjectId × ObjectId))
  Observation.ActionEvidence.assess rows active person conduct qualifies

/-- Coordinated duties can share one qualified target. Query its scope
and evidence once, then return the same assessment for each source action. -/
def Observation.dutiesFor (actions : List ObjectId)
    (goal : Objects.PropertyAttribution ObjectId ObjectId) (scope : FactStatus)
    (classify : ObjectId → FactStatus) (evidence : ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let within := scope.and (Observation.read goal.subject classify)
  let status := within.and (Observation.read (goal.subject, goal.property) evidence)
  actions.map fun action => (.duty, action, status)

/-- Coordinated duties share one classified target, but each action must
have its own evidence for the same implementation and legal basis. -/
def Observation.dutiesWithIndividualBasis (actions : List ObjectId)
    (target implementation basis : ObjectId) (scope : FactStatus)
    (classify : ObjectId → FactStatus)
    (prove : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let within := scope.and (Observation.read target classify)
  (Observation.forMembers within actions (fun action => (action, (implementation, action, basis))) prove)
    |>.map (fun (action, status) => (.duty, action, status))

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
