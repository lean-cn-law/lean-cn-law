import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates

/-! Source queries: relations. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- A semantic slot retains its actual source occurrence and typed identity;
neither spelling, declaration name nor the order of the roles is semantic. -/
structure SourceRelationBinding where
  binding : SourceBinding ObjectId
  slot : SourceRelationSlot
  deriving BEq

def SourceRelationBinding.source (role : SourceRelationBinding) : GornAddress :=
  role.binding.source

def SourceRelationBinding.declaration (role : SourceRelationBinding) : Lean.Name :=
  role.binding.declaration

def SourceRelationBinding.identity (role : SourceRelationBinding) : ObjectId :=
  role.binding.value

structure SourceRelationFrame where
  relation : SourceRelationBinding
  participants : List SourceRelationBinding
  attributes : List SourceRelationBinding
  deriving BEq

/-- Select one relation in the actual constituent. Multiple identity
markers are ambiguous, duplicate named roles or attributes are rejected,
and an untyped marked node cannot fabricate an object. -/
def ClauseTree.relationFrameAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option SourceRelationFrame := do
  let some part := tree.subtreeAt path | none
  let mut bindings : List SourceRelationBinding := []
  for (relative, _, label) in sourceOccurrences part do
    if let some slot := label.cat.relationSlot then
      let some binding := (sourceBindingOf (path * relative) label).bind SourceBinding.object? | none
      guard (!(bindings.any (·.slot == slot)))
      bindings := bindings ++ [⟨binding, slot⟩]
  let [relation] := bindings.filter (·.slot == .identity) | none
  let participants := bindings.filter fun b => match b.slot with
    | .participant _ => true
    | _ => false
  guard !participants.isEmpty
  let attributes := bindings.filter fun b => match b.slot with
    | .attribute _ => true
    | _ => false
  return ⟨relation, participants, attributes⟩

/-- The source occurrence and interpretation produce the same temporal
relation representation as all other claims. No author repeats the
participants, attribute values or their source positions. -/
def SourceRelationFrame.interpretedDuring (frame : SourceRelationFrame)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant) :
    CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
      ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  CnLaw.Objects.TemporalObjectRelation.interpretedDuring clock window reading
    frame.relation.identity
    (frame.participants.filterMap fun b => match b.slot with
      | .participant role => some (role, b.identity)
      | _ => none)
    (frame.attributes.filterMap fun b => match b.slot with
      | .attribute key => some (key, b.identity)
      | _ => none)

/-- A fixed source declaration can certify the whole relation frame once;
a dynamic or amended source must independently resolve its own frame. -/
def ClauseTree.temporalRelation (tree : ClauseTree Component)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (valid : tree.matchesReading reading = true ∧ (tree.relationFrameAt? ⟨[]⟩).isSome = true) :
    (Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
      CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
        ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  (tree.relationFrameAt? ⟨[]⟩).get valid.2 |>.interpretedDuring reading window

/-- A condition-bound object, its actual governing predicate and the
local attributive predicates that qualify it. The caller receives the
named roles of each frame, not an author-assembled position tuple. -/
structure QualifiedPredicateFrame where
  governing : SourcePredicateFrame
  object : ObjectId
  qualifiers : List SourcePredicateFrame
  deriving BEq

def ClauseTree.qualifiedPredicateAt? (tree : ClauseTree Component) (path : GornAddress)
    (object : ObjectId) : Option QualifiedPredicateFrame := do
  guard (path.depth >= 2)
  let some target := tree.subtreeAt (path.take (path.depth - 1)) | none
  guard (target.value.cat.dependency == some .obj && ClauseTree.nominalObject? target == some object)
  let frame ← tree.predicateFrameAt? (path.take (path.depth - 2))
  guard (frame.predicate.isSome && frame.membersAt? .obj == some [object])
  let mut qualifiers := []
  for (child, index) in target.children.zipIdx do
    if child.value.cat.dependency == some .acl then
      let modifier ← tree.predicateFrameAt? ⟨(path.take (path.depth - 1)).toList ++ [index]⟩
      guard modifier.predicate.isSome
      qualifiers := qualifiers ++ [modifier]
    else if (!child.value.cat.objectBindings.isEmpty) then
      guard (child.value.cat.dependency.isNone && child.value.cat.objectBinding.any (·.2 == object))
    else
      guard (child.subtrees.all (·.value.cat.objectBindings.isEmpty))
  guard (!qualifiers.isEmpty)
  return ⟨frame, object, qualifiers⟩

/-- The legal interpretation selects the condition. The case provider
observes its qualified predicate or the actual subject classification.
A different argument cannot donate its modifier or satisfy the scope. -/
structure QualifiedPredicateEvidence where
  classify : ObjectId → FactStatus
  observe : QualifiedPredicateFrame → FactStatus

private def ClauseTree.qualifiedPredicateReader? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (QualifiedPredicateEvidence → FactStatus) := do
  let (path, object) ← tree.conditionObjectAt? key
  let clause ← tree.enclosingClauseAt? path
  let roles ← tree.argumentsAt? clause
  let subjects := roles.filter (·.1 == .nsubj)
  if subjects.any (fun (_, source) => path.take source.depth == source) then
    guard (subjects.length == 1)
    return fun facts => facts.classify object
  let frame ← tree.qualifiedPredicateAt? path object
  return fun facts => facts.observe frame

instance : ConditionEvidence QualifiedPredicateEvidence (ObjectId → FactStatus) where
  reader source _ key := source.qualifiedPredicateReader? key
  input source _ observations := source.objectObservationInput observations

instance [ObservedConditionInput Input] : ConditionEvidence QualifiedPredicateEvidence Input where
  reader := (inferInstance : ConditionEvidence QualifiedPredicateEvidence (ObjectId → FactStatus)).reader
  input _ _ observations := ObservedConditionInput.fromObservations observations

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
      let some frames := query.tree.predicateExtentFrames? path false | throw .invalidCandidateTree
      frames.mapM fun frame => do
        let some action := frame.predicate | throw .invalidCandidateTree
        let some recipient := (frame.singleBindingAt? .obl).bind (·.value) | throw .invalidCandidateTree
        return (action, recipient)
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

def RelationPurposeFrame.evaluate (frame : RelationPurposeFrame) (facts : RelationPurposeCase) :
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
  input _ _ observations := ObservedConditionInput.fromObservations observations

/-- When every source condition names an object, the generated rule is
identity-addressed. Preserve the same observed statuses through that input
rather than creating a new positional rule or rereading case facts. -/
instance : ConditionEvidence ActivityRangeEvidence (ObjectId → FactStatus) where
  reader := (inferInstance : ConditionEvidence ActivityRangeEvidence FactStatus).reader
  input source _ observations := source.objectObservationInput observations

end CnLaw.Syntax
