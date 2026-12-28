import CnLaw.Kernel.Syntax.Tree.SharedAdjunct
import CnLaw.Kernel.Normative.RulePair
import CnLaw.Kernel.Normative.Norm
import CnLaw.Kernel.Syntax.Tree.Projection

/-! Compile explicit condition structure and bind evidence to its exact tree occurrences. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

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
    (fact : Bool → ClauseCategory Component → Lean.Name → Option (Facts → Result))
    (subject : Option (SharedConditionSubject × ClauseTree Component) := none) :
    Except ConditionError (CompiledCondition Facts Result × List Lean.Name) := do
  unless tree.validConditionScopes do throw .invalidScope
  let compile := fun (part : ClauseTree Component) (shared : Bool) =>
    (part.fold fun label
      (children : List (PhraseStructure.Tree.Label (ClauseCategory Component) (LegalModel.SourceComponent Component) ×
        Except ConditionError (Option (CompiledCondition Facts Result)))) =>
      let result : Except ConditionError (Option (CompiledCondition Facts Result)) := do
        let resolved : List (Option (CompiledCondition Facts Result)) ← (children.map Prod.snd).mapM id
        let parts := resolved.filterMap id
        -- The actual child roots and their already-compiled operands are available
        -- in this fold. Never reconstruct a complete review subtree to validate a
        -- nominal choice; mixed lexical classes share the same direct geometry.
        if label.cat.isNominalConstituent && label.cat.conditionGrouping.isSome &&
            !parts.isEmpty && children.any (fun child =>
              child.1.cat.dependency == some .conj || child.1.cat.linguistic == some (.lex .CCONJ)) then
          let .phrase .. := label | throw .invalidScope
          let some layout := CoordinationLayout.fromLabels? ClauseCategory.linguistic ClauseCategory.dependency
            (fun cat => (cat.note.map (·.adjunctDistribution)).getD .unresolved)
            (children.map fun child => (child.1, true)) | throw .invalidScope
          unless layout.members.all (fun index => (resolved[index]?).any Option.isSome) do throw .invalidScope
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
          let some resolve := fact shared label.cat name | throw (.unresolvedInput name)
          return some ⟨resolve, [name]⟩
        CompiledCondition.ofChildren combine group parts
      (label, result)).2
  let localPlan ← compile tree false
  let selection : Except ConditionError (Option (CompiledCondition Facts Result) × List Lean.Name) := match subject with
    | none => pure (localPlan, [])
    | some (key, owner) => do
      unless owner.validConditionScopes do throw .invalidScope
      let some shared ← compile owner true | throw .missingOperand
      match key with
      | .operand name => unless shared.inputs == [name] do throw .invalidScope
      | .group => unless shared.inputs.length > 1 do throw .invalidScope
      let combined ← CompiledCondition.ofChildren combine (some .all) (shared :: localPlan.toList)
      return (combined, shared.inputs)
  let (compiled, sharedKeys) ← selection
  match compiled with
  | none => throw .missingRoot
  | some condition =>
      unless condition.inputs.eraseDups.length == condition.inputs.length do throw .duplicateInput
      return (condition, sharedKeys)


private def ClauseTree.compileOperands (tree : ClauseTree Component)
    (fact : ClauseCategory Component → Lean.Name → Option (Facts → FactStatus)) :
    Except ConditionError (CompiledCondition Facts) :=
  (tree.foldOperands ConditionGrouping.evaluate (fun _ => fact)).map Prod.fst

/-- A selected effect, its original condition scope and the observations
on this case. Pending keys point back into the tree; they do not form a
conjunction. In particular an unresolved disjunction stays a disjunction. -/
structure ConditionalConclusion (Effect : Type) where
  candidate : LegalModel Effect
  field : Lean.Name
  path : GornAddress
  subject : Option (GornAddress × SharedConditionSubject)
  scope : FactStatus
  exception : FactStatus
  observations : List (Lean.Name × FactStatus)
  pending : List Lean.Name
  status : FactStatus

/-- Resolve a shared subject in the clause that actually owns this predicate.
A nominal head outside a relative clause cannot fill its subject slot. -/
private def ClauseTree.subjectFor (tree : ClauseTree Component) (path : GornAddress)
    (part : ClauseTree Component) (predicate : Lean.Name) : Except ConditionError (Option (GornAddress × SharedConditionSubject)) := do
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
  let positioned := owner.positionedSubtrees
  let resolvedInputs : List Lean.Name := positioned.filterMap fun (offset, node) => do
    let input ← node.value.cat.conditionInput
    guard (tree.enclosingClauseAt? (address * offset) == some scope)
    return input
  match key with
  | .operand name =>
    let canonical := if name.isAtomic then predicate.getPrefix ++ name else name
    let [input] := (resolvedInputs.filter (fun input => input == name || input == canonical)).eraseDups |
      throw .invalidScope
    return some (address, .operand input)
  | .group =>
    unless resolvedInputs.eraseDups.length > 1 &&
        (positioned.filter (fun (_, node) => node.value.cat.conditionInput.isSome)).length == resolvedInputs.length do
      throw .invalidScope
    unless positioned.any (fun (offset, node) =>
      node.value.cat.conditionGrouping.isSome && tree.enclosingClauseAt? (address * offset) == some scope) do
      throw .invalidScope
    return some (address, .group)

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
def ClauseTree.ruleOccurrence (tree : ClauseTree Component) (name : Lean.Name) :
    Except ConditionError (GornAddress × ClauseTree Component × Option (GornAddress × SharedConditionSubject)) := do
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

def Assessment.group (op : ConditionGrouping) (head : Assessment)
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
  localObjects : List (SourceBinding ObjectId) := []

/-- Locate the unique typed condition occurrence in its selected source.
An object binding and a direct typed reference project different data from
this same actual source occurrence. -/
private def ClauseTree.conditionValueAt? (tree : ClauseTree Component) (key : Lean.Name)
    (project : ClauseCategory Component → Option Value) : Option (GornAddress × Value) := do
  let [found] := tree.positionedSubtrees.filterMap (fun (path, node) =>
    if node.value.cat.conditionInput == some key then (project node.value.cat).map (path, ·)
    else none) | none
  return found

def ClauseTree.conditionObjectAt? (tree : ClauseTree Component)
    (key : Lean.Name) : Option (GornAddress × ObjectId) :=
  tree.conditionValueAt? key ClauseCategory.conditionObject

/-- A non-object condition may name the actual declaration's direct typed
reference. Its referenced legal model is not an ObjectId. The selected
query resolves the value and edition later, rather than substituting a
case-supplied declaration or another source occurrence. -/
def ClauseTree.conditionReferenceAt? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (GornAddress × (Lean.Name × Lean.Name)) :=
  tree.conditionValueAt? key fun category => do
    let [reference] := category.directSourceReferences.filter (fun entry =>
      category.ownsConditionDeclaration entry.1 && category.fields.contains entry.1) | none
    return reference

/-- Resolve one condition from the realized tree, independent of the
evidence provider. A duplicate occurrence is not an unknown case fact. -/
def ClauseTree.boundCondition (tree : ClauseTree Component) (key : Lean.Name) :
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
      (sourceBindingOf ⟨path.toList.dropLast ++ [i]⟩ sibling.value).bind SourceBinding.object?
  return ⟨key, action, args, node.value.cat.dependency, localObjects⟩

/-- An explicitly requested local paired observation comes from the
actual modifier or direct conjunct of the bound condition. Two candidates
are ambiguous; an unrelated sibling cannot supply the context. -/
def BoundCondition.pairedObjects (bound : BoundCondition) : List ObjectId :=
  (bound.localObjects.filter (fun binding =>
    [some .compound, some .nmod, some .amod].contains binding.dependency ||
      (bound.dependency == some .conj && binding.dependency.isNone))).map (·.value)

def BoundCondition.pairedObject? (bound : BoundCondition) : Option ObjectId := do
  let [object] := bound.pairedObjects | none
  return object

/-- The participant-aware specialization reads the same source binding.
Distinct occurrences may bind one action identity and different actors. -/
def ClauseTree.conditionActorAt (tree : ClauseTree Component) (key : Lean.Name) :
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
    List (Lean.Name × FactStatus) → Option (GornAddress × SharedConditionSubject) → Option Input :=
    by exact fun _ facts _ _ => some facts
  reader {Component : Type u} : ClauseTree Component → ClauseCategory Component →
    Lean.Name → Option (Facts → FactStatus)
  orderedKeys : Option (List Lean.Name) := none
  subjectReader : Option (ObjectId → Facts → FactStatus) := none

private def ConditionEvidence.compile {Component : Type u} (binding : ConditionEvidence.{u} Facts Input)
    (tree : ClauseTree Component) (combine : ConditionGrouping → Result → List Result → Result)
    (observe : Lean.Name → FactStatus → Result)
    (subject : Option (SharedConditionSubject × ClauseTree Component) := none)
    (source : ClauseTree Component := tree) :
    Except ConditionError (CompiledCondition Facts Result) := do
  if binding.subjectReader.isSome && subject.isNone then throw .invalidScope
  let (plan, sharedKeys) ← tree.foldOperands combine (subject := subject) fun shared cat key => do
    let read ← match binding.subjectReader with
      | some byIdentity =>
        if shared then byIdentity <$> cat.conditionObject else binding.reader source cat key
      | none => binding.reader source cat key
    return fun facts => observe key (read facts)
  if let some keys := binding.orderedKeys then
    -- Reuse the exact shared inputs returned by the one structural fold,
    -- rather than guessing the subject prefix from the local arity.
    let expected := if binding.subjectReader.isSome then sharedKeys ++ keys else keys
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

/-- A realized condition may have its own observation identity even when
two distinct occurrences denote the same legal object. -/
instance : ConditionEvidence (Lean.Name → FactStatus) where
  reader _ category key := do
    let _ ← category.conditionObject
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
  input _ facts _ _ := some (BoundCondition.observeActor facts)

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
def ClauseTree.objectObservationInput (source : ClauseTree Component)
    (observations : List (Lean.Name × FactStatus)) : Option (ObjectId → FactStatus) := do
  let bindings ← observations.mapM fun (key, status) => do
    let (_, object) ← source.conditionObjectAt? key
    return (object, status)
  let objects := bindings.map Prod.fst
  guard (objects.eraseDups.length == objects.length)
  return fun object => (bindings.lookup object).getD .undetermined

instance : ConditionEvidence (ObjectId → ObjectId → FactStatus) (ObjectId → FactStatus) where
  reader := (inferInstance : ConditionEvidence (ObjectId → ObjectId → FactStatus)).reader
  input source _ observations _ := source.objectObservationInput observations

/-- A condition can bind its head leaf while the dependency attaches the
surrounding phrase. Read the closest applicable ancestor inside its own
clause. Validation is separate: an invalid subject is not an absent role. -/
def ClauseTree.conditionAttachment? (source : ClauseTree Component) (key : Lean.Name)
    (roles : List UD.DepRel) : Option (UD.DepRel × GornAddress) := do
  let (path, _) ← source.conditionObjectAt? key
  let clause ← source.enclosingClauseAt? path
  let ancestors := (List.range (path.depth + 1)).reverse.map path.take
  let (role, address) ← (ancestors.filterMap fun address => do
    guard (address.depth > clause.depth)
    let some node := source.subtreeAt address | none
    let role ← node.value.cat.dependency
    guard (roles.contains role)
    return (role, address)).head?
  return (role, address)

/-- Verify the selected subject against the actual clause arguments.
An absent attachment and a wrong subject are distinct structural cases. -/
def ClauseTree.checkConditionArgument? (source : ClauseTree Component) (key : Lean.Name)
    (role : UD.DepRel) (address : GornAddress) : Option Unit := do
  if [.nsubj, .csubj, .obj, .iobj].contains role then
    let (path, _) ← source.conditionObjectAt? key
    let clause ← source.enclosingClauseAt? path
    let args ← source.argumentsAt? clause
    guard (args.contains (role, address))
    let some argument := source.subtreeAt address | none
    -- The same actual category required by the native argument reader:
    -- a core nominal position cannot turn a lexical predicate into an
    -- atomic observation, and a clausal subject is a real clause.
    guard (if role == .csubj then argument.value.cat.linguistic == some .S
      else argument.value.cat.isNominalConstituent)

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
  input _ _ observations _ := match observations with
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
def sourceNode : Lean.Name → Lean.Name
  | .str (.str (.str sentence "model") "Shape") field => sentence.str field
  | node => node

/-- Resolving the evidence belongs to the selected source and its
reading. It cannot depend on the result we are about to construct. -/
def ClauseTree.matchesReading (tree : ClauseTree Component) (reading : LegalModel.ConceptReading) : Bool :=
  String.join (tree.components.map (·.text)) == reading.source.quotation

def ClauseTree.prepareConditions {Component : Type u} (tree : ClauseTree Component)
    (evidence : ConditionEvidence.{u} Facts Input) (name : Lean.Name) :
    Except ConditionError (GornAddress × Option (GornAddress × SharedConditionSubject) ×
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
def ClauseTree.pairedObjectBindings (tree : ClauseTree Component) (node : Lean.Name) :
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

/-- Fixed and retained rules use exactly the same prepared condition plan.
The retained caller receives failure rather than manufacturing a rule when a
selected edition has an invalid scope. -/
private def preparedRule (plan : CompiledCondition Facts Assessment) (effect : Effect) :
    RulePair.Rule (FactStatus × Facts) Effect FactStatus :=
  { applies := fun (scope, facts) => scope.and (plan.evaluate facts).status
    blocked := fun _ => .negated
    effect }

def ClauseTree.deriveRule? (tree : ClauseTree Component) (node : Lean.Name)
    (evidence : ConditionEvidence.{u} Facts) (effect : Effect) :
    Except ConditionError (RulePair.Rule (FactStatus × Facts) Effect FactStatus) := do
  let (_, _, plan) ← tree.prepareConditions evidence node
  return preparedRule plan effect

/-- The realized condition binding is an exact source signature; this is
only used to validate an existing retained evaluator, not to discover legal
conditions independently. -/
def ClauseTree.conditionSignature (tree : ClauseTree Component) :=
  tree.positionedSubtrees.map fun (path, node) =>
    let cat := node.value.cat
    (path.toList, cat.conditionInput, cat.conditionGrouping, cat.conditionCollection, cat.conditionSubject,
      cat.payloads, cat.fields, cat.directSourceReferences, cat.note.map PhraseReview.adjunctDistribution,
      cat.note.any PhraseReview.controlledSubject, cat.link)

/-- Bind a generated effect against the selected source, before any
sentence result exists. Reject invalid scopes during elaboration. -/
def ClauseTree.deriveRule {Component : Type u} (tree : ClauseTree Component)
    (reading : LegalModel.ConceptReading) (node : Lean.Name)
    (evidence : ConditionEvidence.{u} Facts) (effect : Effect)
    (valid : (tree.matchesReading reading && (tree.prepareConditions evidence node).toOption.isSome) = true := by decide +kernel) :
    RulePair.Rule (FactStatus × Facts) Effect FactStatus :=
  let ready := (tree.prepareConditions evidence node).toOption.get (Bool.and_eq_true_iff.mp valid).2
  preparedRule ready.2.2 effect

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
    evidence.input tree facts trace.observations ready.2.1 = some supplied →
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
      let some supplied := evidence.input tree facts trace.observations subject | throw .missingOperand
      let input := (scope, supplied)
      let applicable := scope.and trace.status
      if agreement.isNone then
        unless rule.applies input == applicable do throw .incompatibleEffects
      let exception := rule.blocked input
      let status := applicable.and exception.not
      return ⟨⟨model.reading, rule.effect⟩, sourceNode field.name, path, subject, scope, exception, trace.observations,
        if status == .undetermined then trace.pending else [], status⟩

/-- Public case observations of a checked prepared condition plan. The
private trace representation is not part of the caller's proof interface. -/
def CompiledCondition.caseStatus (plan : CompiledCondition Facts Assessment)
    (facts : Facts) : FactStatus :=
  (plan.evaluate facts).status

/-- Read the actual typed input from the prepared plan, using the same
source, observations and shared-subject binding as the rule query. -/
def ClauseTree.preparedInput {Component : Type u} (tree : ClauseTree Component)
    (evidence : ConditionEvidence.{u} Facts Input)
    (plan : CompiledCondition Facts Assessment)
    (facts : Facts) (subject : Option (GornAddress × SharedConditionSubject)) : Option Input :=
  evidence.input tree facts (plan.evaluate facts).observations subject

/-- Project a successful checked query without unfolding its concrete
source model in downstream proofs. Both plan selection and actual typed
input are hypotheses; incompatible rules or missing evidence do not pass. -/
theorem ClauseTree.queryRule_project {Component : Type u}
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (facts : Facts) (evidence : ConditionEvidence.{u} Facts Input)
    (path : GornAddress) (subject : Option (GornAddress × SharedConditionSubject))
    (plan : CompiledCondition Facts Assessment) (input : Input)
    (reading : tree.matchesReading model.reading = true)
    (prepared : tree.prepareConditions evidence (sourceNode field.name) = .ok (path, subject, plan))
    (supplied : tree.preparedInput evidence plan facts subject = some input)
    (agrees : (field.select model.expected).applies (scope, input) =
      scope.and (plan.caseStatus facts)) :
    (tree.queryRule model field scope facts (evidence := evidence) (agreement := none)).toOption.map
      (fun answer => (answer.status, answer.candidate.expected)) =
      some ((field.select model.expected).activeStatus (scope, input), (field.select model.expected).effect) := by
  unfold ClauseTree.preparedInput at supplied
  unfold CompiledCondition.caseStatus at agrees
  simp [ClauseTree.queryRule, reading, prepared, supplied, agrees, RulePair.Rule.activeStatus, pure, Except.pure, Except.toOption]

theorem ClauseTree.queryRule_status [evidence : ConditionEvidence.{u} Facts Input] {Component : Type u}
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    {agreement : Option (PLift (tree.RuleAgrees (evidence := evidence) model field))}
    (scope : FactStatus) (facts : Facts) (answer : ConditionalConclusion Effect)
    (h : tree.queryRule (evidence := evidence) model field scope facts (agreement := agreement) = .ok answer) :
    ∃ input, evidence.input tree facts answer.observations answer.subject = some input ∧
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
    cases hi : evidence.input tree facts (plan.evaluate facts).observations subject with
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

end CnLaw.Syntax
