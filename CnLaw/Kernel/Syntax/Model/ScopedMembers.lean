import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates
import CnLaw.Kernel.Entity.Organization

namespace CnLaw.Syntax

open CnLaw.Organization

/-- Split one clause at its unique governing child. Conditions before the
governor and its target after it stay in this clause; an ambiguous governor
cannot be resolved by looking at a neighboring clause. -/
def SelectedNode.governedBranches
    (readGovernor : RoseTree (SelectedNode Operand) → List Governor)
    (clause : RoseTree (SelectedNode Operand)) :
    Option (List (RoseTree (SelectedNode Operand)) × List Governor ×
      RoseTree (SelectedNode Operand)) := do
  let children := clause.children
  let candidates := children.zipIdx.filterMap fun (child, index) =>
    match readGovernor child with
    | [] => none
    | governors => some (index, governors)
  let [(index, governors)] := candidates | none
  return (children.take index, governors, .node {} (children.drop (index + 1)))

/-- Read selected values within their grammatical owner. An owner token can
govern its parent phrase only through a modifying child. Competing owners in
one phrase and a member reached through the wrong owner are both rejected. -/
def SelectedNode.ownedMembers
    (classify : Operand → Owner ⊕ Member)
    (recognizes : String → Owner → Bool)
    (belongsTo : Owner → Member → Bool)
    (tree : RoseTree (SelectedNode Operand)) : Option (List (Owner × Member)) :=
  let interpret (node : SelectedNode Operand)
      (children : List (Option Owner × (Option Owner → Option (List (Owner × Member))))) :
      Option Owner × (Option Owner → Option (List (Owner × Member))) :=
    match node.binding.map classify with
    | some (.inl owner) =>
      (some owner, fun _ => do
        guard (recognizes node.spelling owner && children.isEmpty)
        return [])
    | some (.inr member) =>
      (none, fun inherited => do
        let owner ← inherited
        guard (belongsTo owner member && children.isEmpty)
        return [(owner, member)])
    | none =>
      let governing := if node.isModifier then
        match children with
        | [(some owner, _)] => some owner
        | _ => none
      else none
      (governing, fun inherited => do
        let owner ← match children.filterMap Prod.fst with
          | [] => some inherited
          | [owner] => some (some owner)
          | _ => none
        return (← children.mapM (fun (_, visit) => visit owner)).flatten)
  (tree.fold interpret).2 none

/-- Project the members when the caller already owns an independent check of the
expected owner. The traversal still computes ownership from the selected tree. -/
def SelectedNode.scopedMembers [BEq Owner]
    (classify : Operand → Owner ⊕ Member)
    (recognizes : String → Owner → Bool)
    (ownerOf : Member → Owner)
    (tree : RoseTree (SelectedNode Operand)) : Option (List Member) :=
  (SelectedNode.ownedMembers classify recognizes
    (fun owner member => owner == ownerOf member) tree).map (List.map Prod.snd)

/-- A personnel list denotes holders of its specified offices, with
the owner of each office supplied by its own numbered item. -/
structure ListedOfficeHolders (Owner Member : Type) where
  select : List (List (Owner × Member)) → Option (List (List (Owner × Member)))

/-- A closed list fixes the scope to the mentioned office-holder pairs.
A repeated pair cannot count as another person or another authorization. -/
def ListedOfficeHolders.exact [BEq (Owner × Member)] : ListedOfficeHolders Owner Member :=
  ⟨fun groups => do
    let pairs := groups.flatten
    guard (!pairs.isEmpty && pairs.eraseDups.length == pairs.length)
    return groups⟩

/-- Read the actual nominal heads and their uniquely attached owners, using
the same native source frames as other nominal queries. The selected words
must cover these occurrences exactly; repeated use of one distributive
modifier is counted once at its source address. -/
private def ClauseTree.numberedQualifiedMembersBy? (tree : ClauseTree Component)
    (source : NumberedSource Operand) (role : UD.DepRel)
    (identity : Operand → Option CnLaw.Objects.ObjectId) :
    Option (List (List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId))) := do
  let origin ← source.origin
  let some items := tree.numberedItemsAt? origin | none
  guard (items.map (fun (_, label, _) => label) == source.items.map Prod.fst)
  let groups ← items.zip source.items |>.mapM fun ((_, _, item), (_, selected)) => do
    let frames ← item.nominalFrames
    guard (!frames.isEmpty)
    let bindings ← frames.mapM fun frame => do
      let modifier ← frame.modifierAt? role
      return (modifier, frame.headBinding)
    let occurrences := (bindings.flatMap fun (owner, member) =>
      [(owner.source, owner.value), (member.source, member.value)]).eraseDups
    let selectedValues := selected.positionedSubtrees.filterMap fun (path, node) =>
      node.value.binding.map (path, ·)
    let expected ← selectedValues.mapM fun (path, value) =>
      (identity value).map (path, ·)
    guard (expected.length == occurrences.length &&
      expected.all (fun occurrence => occurrences.contains occurrence))
    return bindings.map (fun (owner, member) => (owner.value, member.value))
  return groups

def ClauseTree.numberedQualifiedMembers? (tree : ClauseTree Component)
    (source : NumberedSource CnLaw.Objects.ObjectId) (role : UD.DepRel) :
    Option (List (List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId))) :=
  tree.numberedQualifiedMembersBy? source role some

/-- The office-holder reading fixes the legal meaning of the nominal
modifier. The source tree (not a sum-type tag supplied by the author)
determines which owner governs each office. -/
instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × Mode) × (Anchor × Action) ×
      (Anchor × ListedOfficeHolders CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) × Unit)
    SourcePayloadBinding
    (CnLaw.Objects.ObjectId × Mode × Action × List (List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId))) where
  conclusion := "按统领句与各编号项的语法支配关系读取权限。"
  scopeNote := "保留各项的所属关系和顺序；不判断该行为是否已经发生。"
  evaluate
    | tree, ((subject, actor), (_, mode), (verb, action), (target, holders), ()), source => do
      guard (subject.role == .sentence && verb.role == .predicate && target.role == .nominal)
      let .object actorId := actor | none
      let groups ← tree.numberedQualifiedMembersBy? source .nmod (·.identity)
      return (actorId, mode, action, ← holders.select groups)

/-- Preserve each group, its office holders and its attached owner.
The context records the interpretation of the introductory phrase as well
as the actor, modality and action at their actual anchors. -/
instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × Mode) × (Anchor × Action) ×
      (Anchor × ListedOfficeHolders Owner Member) × Unit)
    (Owner ⊕ Member) (CnLaw.Objects.ObjectId × Mode × Action × List (List (Owner × Member))) where
  conclusion := "按统领句与各编号项的语法支配关系读取权限。"
  scopeNote := "保留各项的所属关系和顺序；不判断该行为是否已经发生。"
  evaluate
    | _, ((subject, actor), (_, mode), (verb, action), (target, holders), ()), source => do
      guard (subject.role == .sentence && verb.role == .predicate && target.role == .nominal)
      let .object actorId := actor | none
      let groups ← source.items.mapM fun (_, item) => do
        let members ← SelectedNode.ownedMembers id (fun _ _ => true) (fun _ _ => true) item
        guard (!members.isEmpty)
        pure members
      return (actorId, mode, action, ← holders.select groups)


/-- A node's object identity indexed by its grammatical or legal role.
This prevents implicit injections into a different slot of a selected clause.
The role is erased at runtime and does not establish a classification fact. -/
structure ClauseKey (role : Lean.Name) where
  id : CnLaw.Objects.ObjectId
  deriving DecidableEq, Repr

/-- The types on the clause's original nodes determine whether a binding
governs a branch, supplies a detail, or describes an open-ended clause. -/
inductive ClauseOperand (Action Detail Open : Type) where
  | action (value : Action)
  | detail (value : Detail)
  | openClause (value : Open)

/-- Inject or recover a value at its declared position in a list of distinct types.
This is only used by the scoped clause reader, not a global coercion on sums. -/
class ClauseAlternative (Value Choices : Type) where
  inject : Value → Choices
  project? : Choices → Option Value

instance : ClauseAlternative Value Value := ⟨id, some⟩
instance : ClauseAlternative Value (Value ⊕ Rest) := ⟨.inl, Sum.getLeft?⟩
instance [ClauseAlternative Value Rest] : ClauseAlternative Value (First ⊕ Rest) :=
  ⟨.inr ∘ ClauseAlternative.inject, fun value => value.getRight?.bind ClauseAlternative.project?⟩

instance [ClauseAlternative Value Action] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.action (ClauseAlternative.inject value)⟩

instance [ClauseAlternative Value Detail] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.detail (ClauseAlternative.inject value)⟩

instance [ClauseAlternative Value Open] (value : Value) : CoeDep Value value (ClauseOperand Action Detail Open) :=
  ⟨.openClause (ClauseAlternative.inject value)⟩

/-- The binding types, source location and original order of the parts of
a numbered item remain available to the provision's queries. -/
structure GovernedClause (Action Detail : Type) where
  conditions : List (RoseTree (SelectedNode Detail))
  actions : List Action
  /-- Keep qualifiers that modify the action phrase itself. -/
  actionScope : RoseTree (SelectedNode Detail)
  target : RoseTree (SelectedNode Detail)
  /-- Actual native frames for this grant; compatibility projections do not
  make an argument's order or printed spelling its grammatical role. -/
  sourceFrames : List SourcePredicateFrame := []
  /-- Independently typed contradictory restrictions connected by the
  actual clause link, not another affirmative grant or a condition. -/
  restrictions : List (RoseTree (SelectedNode Detail)) := []

/-- Read a single coordinated object phrase with shared initial modifiers.
Only explicit distributive readings justify applying the modifiers separately.
Keep each modifier subtree intact (including its own arguments), without
pooling bindings across unrelated phrases or adjacent numbered items. -/
def GovernedClause.distributedTargets? (clause : GovernedClause Action Detail) :
    Option (List (RoseTree (SelectedNode Detail)) × List Detail) := do
  let [(.node head children)] := clause.target.children | none
  guard (!head.isModifier && head.binding.isNone)
  let modifiers := children.takeWhile fun | .node node _ => node.isModifier
  guard (!modifiers.isEmpty && modifiers.all fun
    | .node node rest => node.adjunctDistribution == .distributive &&
        (node.binding.isSome || rest.any fun child => child.values.any (·.binding.isSome)))
  -- The entire coordinated group is the single sister of the modifiers.
  -- Never flatten nested restrictions or neighboring document groups.
  let [.node group members] := children.drop modifiers.length | none
  guard (!group.isModifier && group.binding.isNone && !group.isPunctuation && !group.isCoordinator)
  let mut targets := #[]
  for child in members do
    let .node node rest := child
    guard (!node.isModifier && rest.isEmpty)
    if !node.isPunctuation && !node.isCoordinator then
      let some value := node.binding | none
      targets := targets.push value
  guard (targets.size > 1)
  return (modifiers, targets.toList)

inductive GovernedItem (Action Detail Open : Type) where
  | governed (clauses : List (GovernedClause Action Detail))
  | openClause (basis : Open) (context : RoseTree (SelectedNode Detail))

structure NumberedAuthority (Mode Action Detail Open : Type) where
  actor : CnLaw.Objects.ObjectId
  exercise : CnLaw.Objects.ObjectId
  mode : Mode
  items : List (String × GovernedItem Action Detail Open)

/-- Preserve the original numbered address and clause boundaries. This is a
projection of the compiled authority, not another traversal of the syntax. -/
def NumberedAuthority.governedRows
    (authority : NumberedAuthority Mode Action Detail Open) :
    List (String × List (GovernedClause Action Detail)) :=
  authority.items.filterMap fun (address, item) =>
    match item with
    | .governed clauses => some (address, clauses)
    | .openClause _ _ => none

/-- Open clauses remain distinct from enumerated grants. -/
def NumberedAuthority.openRows
    (authority : NumberedAuthority Mode Action Detail Open) :
    List (String × Open × RoseTree (SelectedNode Detail)) :=
  authority.items.filterMap fun (address, item) =>
    match item with
    | .openClause basis context => some (address, basis, context)
    | .governed _ => none

/-- The original selected operands have already been validated against their
source occurrences. Legacy vocabulary projections may select identities without
reparsing words, positions, or the syntactic relations. -/
def GovernedClause.targetIdentities
    (clause : GovernedClause Action SourcePayloadBinding) : List CnLaw.Objects.ObjectId :=
  clause.target.values.filterMap fun node => node.binding.bind (·.identity)

def GovernedClause.conditionIdentities
    (clause : GovernedClause Action SourcePayloadBinding) : List CnLaw.Objects.ObjectId :=
  clause.conditions.flatMap fun branch =>
    branch.values.filterMap fun node => node.binding.bind (·.identity)

/-- Locate a unique unqualified grant. Never detach an action or a target
from its governing conditions, or silently pick one of two matching items. -/
def NumberedAuthority.simpleGrant? [DecidableEq Mode]
    (authority : NumberedAuthority Mode CnLaw.Objects.ObjectId SourcePayloadBinding Open)
    (mode : Mode) (verb target : CnLaw.Objects.ObjectId) : Option String := do
  guard (authority.mode = mode)
  let [address] := authority.items.filterMap fun (address, item) => do
    let .governed [clause] := item | none
    guard (clause.conditions.isEmpty && clause.restrictions.isEmpty)
    guard (clause.actionScope.values.all (·.binding.isNone))
    guard (clause.actions == [verb])
    let [frame] := clause.sourceFrames | none
    guard (frame.predicate == some verb)
    let [value] ← frame.memberBindingsAt? .obj | none
    guard (value.value == some target)
    let [selected] := clause.target.values.filterMap (·.binding) | none
    guard (selected.identity == some target &&
      selected.declaration == some value.declaration && selected.referent == value.referent &&
      selected.meaning == value.meaning)
    return address
    | none
  return address

/-- A source-selected binding is retyped without reconstructing its grammatical
metadata. This is an internal projection, not an additional author model. -/
private def SelectedNode.mapBindingAt (node : SelectedNode A) (binding : Option B) :
    SelectedNode B :=
  { spelling := node.spelling, binding := binding, isModifier := node.isModifier,
    adjunctDistribution := node.adjunctDistribution, sourceAddress := node.sourceAddress,
    isPunctuation := node.isPunctuation, isCoordinator := node.isCoordinator }

def SelectedNode.governedItem
    (item : RoseTree (SelectedNode (ClauseOperand Action Detail Open))) :
    Option (GovernedItem Action Detail Open) := do
  let detail (node : SelectedNode (ClauseOperand Action Detail Open)) : SelectedNode Detail :=
    node.mapBindingAt (node.binding.bind fun | .detail value => some value | _ => none)
  let acts (branch : RoseTree (SelectedNode (ClauseOperand Action Detail Open))) :=
    branch.values.filterMap fun node => node.binding.bind fun
      | .action value => some value
      | _ => none
  let openClauses := item.values.filterMap fun node => node.binding.bind fun
    | .openClause basis => some basis
    | _ => none
  match openClauses with
  | [basis] =>
    guard ((acts item).isEmpty)
    return .openClause basis (item.map detail)
  | [] =>
    let branches := item.children.filter (fun branch =>
      branch.values.any (·.binding.isSome))
    -- A distributive item-level modifier governs all clauses in this item.
    -- A modifier nested inside a clause remains local to that clause.
    let shared := branches.takeWhile fun branch =>
      match branch with
      | .node node _ => node.isModifier && node.adjunctDistribution == .distributive && (acts branch).isEmpty
    let clauses := branches.drop shared.length
    guard (!clauses.isEmpty)
    let parts ← clauses.mapM fun clause => do
      let (conditions, actions, target) ← SelectedNode.governedBranches acts clause
      let actionScope ← clause.children[conditions.length]?
      guard (!target.children.isEmpty)
      return { conditions := (shared ++ conditions).map (·.map detail)
               actions := actions
               actionScope := actionScope.map detail
               target := target.map detail }
    return .governed parts
  | _ => none

instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × CnLaw.Objects.ObjectId) × (Anchor × Mode) × Unit)
    (ClauseOperand Action Detail Open) (NumberedAuthority Mode Action Detail Open) where
  conclusion := "从统领句与各编号项确定主体、行为、对象和分句条件。"
  scopeNote := "项内各分句分别读取；这里只确定职权，不判断具体行权。"
  evaluate
    | _, ((subject, actor), (predicate, exercise), (nominal, mode), ()), source => do
      guard (subject.role == .sentence && predicate.role == .predicate && nominal.role == .nominal)
      let .object identity := actor | none
      return ⟨identity, exercise, mode,
        ← source.items.mapM fun (number, item) => (number, ·) <$> SelectedNode.governedItem item⟩


/-- Read the explicit openness of the nominal remainder from its actual
determiner and head. A failed predicate lookup never establishes openness. -/
private def ClauseTree.numberedOpenHead? (tree : ClauseTree Component) (path : GornAddress) :
    Option (GornAddress × CnLaw.Objects.ObjectId) := do
  let some (item : ClauseTree Component) := tree.subtreeAt path | none
  let [(nominal, index)] := item.children.zipIdx.filter fun (child, _) =>
    child.value.cat.linguistic == some (.lex .NOUN) | none
  let [frame] ← ClauseTree.nominalFrames nominal | none
  let extent ← frame.meaningBindingAt? frame.headBinding.source .det (fun meaning => match meaning with
    | .enumerationExtent value => some value
    | _ => none)
  guard (extent.value == .nonExhaustive)
  return (path * ⟨[index]⟩ * frame.headBinding.source, frame.headBinding.value)

/-- Access the selected payload at its actual absolute source occurrence. -/
private def selectedAt? (itemPath : GornAddress) (selected : RoseTree (SelectedNode A))
    (path : GornAddress) : Option (RoseTree (SelectedNode A)) := do
  guard (path.take itemPath.depth == itemPath)
  selected.subtreeAt ⟨path.toList.drop itemPath.depth⟩

private def sourceContains (outer inner : GornAddress) : Bool :=
  inner.take outer.depth == outer

/-- A selected lexical occurrence must preserve the actual typed source
payload, not merely the identity of another occurrence. Phrase-level
bindings are not lexical selections. -/
private def SourceBinding.matchesSelectedAt (binding : SourceBinding (Option CnLaw.Objects.ObjectId))
    (tree : ClauseTree Component) (itemPath : GornAddress)
    (selected : RoseTree (SelectedNode SourcePayloadBinding)) : Bool :=
  match tree.subtreeAt binding.source with
  | none => false
  | some node =>
    if node.value.terminal?.isNone then true else
      (selectedAt? itemPath selected binding.source).any fun occurrence =>
        occurrence.value.binding == some ⟨some binding.declaration, binding.value,
          binding.referent, binding.meaning⟩

private def SourceArgumentBinding.matchesSelectedAt (argument : SourceArgumentBinding)
    (tree : ClauseTree Component) (itemPath : GornAddress)
    (selected : RoseTree (SelectedNode SourcePayloadBinding)) : Bool :=
  let bindings := argument.bindings ++ (argument.adposition.bind Prod.snd).toList
  let matchesBinding := fun binding => binding.matchesSelectedAt tree itemPath selected
  bindings.all matchesBinding && argument.nominalFrames.all fun frame =>
    frame.attachments.all fun edge =>
      matchesBinding edge.governed.optionalObject &&
        match edge.facet with
        | .bound binding => matchesBinding binding
        | .predication interpretation => interpretation.all matchesBinding

/-- Keep native syntactic core arguments. A true oblique theme/patient
requires an independently typed semantic role on its actual adposition;
a bare oblique alone does not manufacture a target. -/
private def SourceArgumentBinding.governedTarget (argument : SourceArgumentBinding) : Bool :=
  ([.obj, .iobj, .ccomp, .xcomp] : List UD.DepRel).contains argument.role ||
    (argument.role == .obl && argument.adposition.any (fun (_, adposition) =>
      adposition.any (fun binding =>
        binding.meaning == some (.participantRole .theme) ||
          binding.meaning == some (.participantRole .patient))))

/-- Project the head's actual grammatical scope, omitting the separately
read argument/adjunct subtrees and the independently stored action heads. -/
private def selectedScope (part : RoseTree (SelectedNode SourcePayloadBinding))
    (root : GornAddress) (excluded clearBindings : List GornAddress) :
    Option (RoseTree (SelectedNode SourcePayloadBinding)) :=
  let project := part.fold
    (β := GornAddress → Option (RoseTree (SelectedNode SourcePayloadBinding)))
    fun node children => fun path =>
      if excluded.any (fun outer => sourceContains outer path) then none else
        some (.node (node.mapBindingAt (if clearBindings.contains path then none else node.binding))
          (children.zipIdx.filterMap fun (child, index) => child (path * ⟨[index]⟩)))
  project root

/-- Identify the two actual endpoints of a contrast link within this
numbered item. An unrelated clause with the same words cannot supply a
restriction, and mere contrast does not assert a prohibition. -/
private def ClauseTree.contrastEndpointsAt (tree : ClauseTree Component) (itemPath : GornAddress) :
    List (GornAddress × GornAddress) :=
  match tree.subtreeAt itemPath with
  | none => []
  | some item => item.positionedSubtrees.filterMap fun (localPath, node) => do
    let some (.contrast, some supporting, some focal) := node.value.cat.link | none
    guard (supporting != focal && supporting < node.children.length && focal < node.children.length)
    return (itemPath * localPath * ⟨[supporting]⟩, itemPath * localPath * ⟨[focal]⟩)

/-- Assemble the existing governed-clause model using native argument paths,
not a split at the position of a manually distinguished verb. -/
private def ClauseTree.governedFrames? (tree : ClauseTree Component)
    (itemPath : GornAddress) (selected : RoseTree (SelectedNode SourcePayloadBinding))
    (frames : List SourcePredicateFrame) (links : List (GornAddress × GornAddress))
    (grantOnly : Bool := true) :
    Option (List (GovernedClause CnLaw.Objects.ObjectId SourcePayloadBinding)) := do
  guard (!frames.isEmpty)
  -- An absent modality is not an ambiguous modality. Shared phrase modality
  -- stays on the source frame and is not distributed to its lexical heads.
  guard (frames.all fun frame => frame.modalityBindings.length <= 1)
  let actions ← frames.mapM fun frame => do
    let identity ← frame.predicate
    let head ← frame.headBinding
    guard (head.matchesSelectedAt tree itemPath selected)
    guard (frame.arguments.all (fun argument => argument.matchesSelectedAt tree itemPath selected))
    return (frame.headSource, identity)
  guard ((actions.map Prod.fst).eraseDups.length == actions.length)
  -- Coordinated lexical heads with the identical realized argument scope
  -- form one clause; distinct occurrences never merge by ObjectId.
  let key := fun (frame : SourcePredicateFrame) =>
    (frame.source, frame.arguments.map (fun argument => (argument.role, argument.source)),
      if grantOnly then none else frame.modalityBinding?.map (fun modal => (modal.source, modal.value)))
  -- The existing authority projection keeps its original grant boundary.
  -- The structural view instead retains each modality's own occurrence;
  -- it never pairs two norms merely because they form a contrast.
  let affirmative := if grantOnly then
    frames.filter (fun frame => frame.modality?.isNone || frame.modality? == some .power)
    else frames
  let restrictive := if grantOnly then frames.filter (fun frame => frame.modality? == some .prohibition)
    else []
  guard (!affirmative.isEmpty && affirmative.length + restrictive.length == frames.length)
  let groups := (affirmative.map key).eraseDups
  -- Resolve only the opposite actual endpoint. Do not interpret general
  -- contrast as a restriction or duplicate it across multiple grants.
  let assigned ← restrictive.mapM fun frame => do
    let [(restricted, restriction)] := links.filterMap fun (left, right) =>
      if sourceContains left frame.source then some (right, left)
      else if sourceContains right frame.source then some (left, right) else none | none
    let [group] := groups.filter (fun group => sourceContains restricted group.1) | none
    return (group, restriction, frame)
  let projections ← groups.mapM fun group => do
    let localFrames := affirmative.filter (fun frame => key frame == group)
    let restrictions := assigned.filter (fun entry => entry.1 == group)
    let restrictionPaths := (restrictions.map (·.2.1)).eraseDups
    let restrictionTrees ← restrictionPaths.mapM (selectedAt? itemPath selected)
    let some first := localFrames.head? | none
    let headPaths := localFrames.map (·.headSource)
    let targets := (first.arguments.filter SourceArgumentBinding.governedTarget).map (·.source)
    guard (!grantOnly || !targets.isEmpty)
    let targetTrees ← targets.mapM (selectedAt? itemPath selected)
    guard (targetTrees.all (fun target => target.values.any (·.binding.isSome)))
    let shared := tree.sharedPredicateScopesAt first.source
    let localScopes := (first.arguments.filter (fun argument =>
      !argument.governedTarget && !([.nsubj, .csubj] : List UD.DepRel).contains argument.role)).map (·.source)
    let scopes := (shared ++ localScopes).eraseDups
    let scopeTrees ← scopes.mapM (selectedAt? itemPath selected)
    -- A lexical head projection owns its actual local qualifiers; clause
    -- arguments and shared scopes are not duplicated inside it.
    let headParent : GornAddress := ⟨first.headSource.toList.dropLast⟩
    guard (headPaths.all (sourceContains headParent))
    let headTree ← selectedAt? itemPath selected headParent
    let actionScope ← selectedScope headTree headParent (targets ++ scopes ++ restrictionPaths) headPaths
    let clauseActions ← localFrames.mapM (·.predicate)
    -- Every interpreted source occurrence must be consumed by a head,
    -- target, actual shared scope or local lexical scope. An unmarked
    -- neighboring payload may not disappear under this projection.
    let coverage := headParent :: targets ++ scopes ++ restrictionPaths
    let clause : GovernedClause CnLaw.Objects.ObjectId SourcePayloadBinding :=
      ⟨scopeTrees, clauseActions, actionScope, .node {} targetTrees,
        localFrames ++ restrictions.map (·.2.2), restrictionTrees⟩
    return (clause, coverage)
  let sourceBindings := selected.positionedSubtrees.filterMap fun (path, node) =>
    if node.value.binding.isSome then some (itemPath * path) else none
  -- Shared scopes can deliberately be outside an individual predicate
  -- extent. Require coverage of the whole item, not just each local part.
  let covered := projections.flatMap Prod.snd
  guard (sourceBindings.all (fun path => covered.any (fun outer => sourceContains outer path)))
  return projections.map Prod.fst

/-- One item resolver for every numbered projection. Labels must be from
this actual item roster, including items without a predicate. -/
private def ClauseTree.numberedSelectedFrames? (tree : ClauseTree Component)
    (source : NumberedSource SourcePayloadBinding) :
    Option (List (GornAddress × String × Option (List SourcePredicateFrame) ×
      RoseTree (SelectedNode SourcePayloadBinding))) := do
  let origin ← source.origin
  let items ← tree.numberedPredicateItemsAt? origin
  guard (items.map (fun (_, label, _) => label) == source.items.map Prod.fst)
  return (items.zip source.items).map fun ((path, label, frames), (_, selected)) =>
    (path, label, frames, selected)

/-- Actual normative source groups, not a decision on legal applicability.
`none` groups means no predicate was resolved; it does not establish an open
or unrestricted norm. All local and scoped modality bindings remain in the
frames. A contrast is only a syntactic link; no restriction is thereby asserted. -/
structure NumberedNormativeGroups where
  item : GornAddress
  label : String
  groups : Option (List (GovernedClause CnLaw.Objects.ObjectId SourcePayloadBinding))
  contrasts : List (GornAddress × GornAddress)

/-- Reuse the exact same checked argument, scope, target, and source-coverage
projection as the authority reader. No group is an authorization by itself. -/
def ClauseTree.numberedNormativeGroups? (tree : ClauseTree Component)
    (source : NumberedSource SourcePayloadBinding) : Option (List NumberedNormativeGroups) := do
  let items ← tree.numberedSelectedFrames? source
  items.mapM fun (path, label, frames, selected) => do
    let links := tree.contrastEndpointsAt path
    let groups ← match frames with
      | none => pure none
      | some frames => some <$> tree.governedFrames? path selected frames links false
    return ⟨path, label, groups, links⟩

/-- Native source frames, not an author role sum, assemble each actual
numbered grant. Only the legacy typed reader uses its old projection. -/
def ClauseTree.numberedGovernedItems? (tree : ClauseTree Component)
    (source : NumberedSource SourcePayloadBinding) :
    Option (List (String × GovernedItem CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId)) := do
  let items ← tree.numberedSelectedFrames? source
  items.mapM fun (itemPath, label, frames, selected) => do
    let item ← match frames with
      | some frames => (.governed ·) <$> tree.governedFrames? itemPath selected frames (tree.contrastEndpointsAt itemPath)
      | none => do
        let (path, basis) ← tree.numberedOpenHead? itemPath
        let basisNode ← selectedAt? itemPath selected path
        guard (basisNode.value.binding.any (fun payload => payload.identity == some basis))
        let context ← selectedScope selected itemPath [] [path]
        pure (.openClause basis context)
    return (label, item)

instance : NumberedSentence
    ((Anchor × CnLaw.Objects.ObjectRef) × (Anchor × CnLaw.Objects.ObjectId) × (Anchor × Mode) × Unit)
    SourcePayloadBinding (NumberedAuthority Mode CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId) where
  conclusion := "从统领句与各编号项的原生语法关系确定主体、行为和对象。"
  scopeNote := "只确定职权及实际修饰范围，不判断个案行权。"
  evaluate
    | tree, ((subject, actor), (predicate, exercise), (nominal, mode), ()), source => do
      guard (subject.role == .sentence && predicate.role == .predicate)
      -- The modality is a nominal source, even when the lexical noun is
      -- directly attached to the introductory verb. The parent's review
      -- role is not the lexical category of its child.
      let [modeNode] := tree.subtrees.filter fun node =>
        node.value.cat.anchor.any (fun anchor => anchor.slot == nominal.slot) | none
      guard ([some (.lex .NOUN), some (.lex .PROPN)].contains modeNode.value.cat.linguistic)
      let .object identity := actor | none
      return ⟨identity, exercise, mode, ← tree.numberedGovernedItems? source⟩

end CnLaw.Syntax
