import CnLaw.Kernel.Syntax.Query.SourceQueries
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

/-- Locate a unique unqualified grant. Never detach an action or a target
from its governing conditions, or silently pick one of two matching items. -/
def NumberedAuthority.simpleGrant? [DecidableEq Mode] [DecidableEq Verb] [DecidableEq Target]
    [ClauseAlternative Verb Action] [ClauseAlternative Target Detail]
    (authority : NumberedAuthority Mode Action Detail Open)
    (mode : Mode) (verb : Verb) (target : Target) : Option String := do
  guard (authority.mode = mode)
  let [address] := authority.items.filterMap fun (address, item) => do
    let .governed [clause] := item | none
    guard clause.conditions.isEmpty
    guard (clause.actionScope.values.all (·.binding.isNone))
    let [action] := clause.actions | none
    let [value] := clause.target.values.filterMap (·.binding) | none
    guard (ClauseAlternative.project? action = some verb)
    guard (ClauseAlternative.project? value = some target)
    return address
    | none
  return address

def SelectedNode.governedItem
    (item : RoseTree (SelectedNode (ClauseOperand Action Detail Open))) :
    Option (GovernedItem Action Detail Open) := do
  let detail (node : SelectedNode (ClauseOperand Action Detail Open)) : SelectedNode Detail :=
    { spelling := node.spelling
      binding := node.binding.bind fun | .detail value => some value | _ => none
      isModifier := node.isModifier
      adjunctDistribution := node.adjunctDistribution
      sourceAddress := node.sourceAddress
      isPunctuation := node.isPunctuation
      isCoordinator := node.isCoordinator }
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


/-- A source-selected binding is retyped without reconstructing its grammatical
metadata. This is an internal projection, not an additional author model. -/
private def SelectedNode.mapBindingAt (node : SelectedNode A) (binding : Option B) :
    SelectedNode B :=
  { spelling := node.spelling, binding := binding, isModifier := node.isModifier,
    adjunctDistribution := node.adjunctDistribution, sourceAddress := node.sourceAddress,
    isPunctuation := node.isPunctuation, isCoordinator := node.isCoordinator }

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

/-- Use native source occurrences to validate the compatibility projection's
target boundary. The positional projection may not include a binding not
actually in a marked argument, or strip a binding from such an argument. -/
private def validateNumberedTarget (itemPath : GornAddress)
    (selected : RoseTree (SelectedNode SourcePayloadBinding))
    (frame : SourcePredicateFrame) : Bool := Id.run do
  let relative := frame.headSource.toList.drop itemPath.depth
  let clauseIndex :: headIndex :: _ := relative | return false
  let some clause := selected.children[clauseIndex]? | return false
  let targets := frame.arguments.filter fun arg =>
    ([.obj, .iobj, .ccomp, .xcomp] : List UD.DepRel).contains arg.role
  if targets.isEmpty then return false
  let bindings := clause.positionedSubtrees.filterMap fun (localPath, node) =>
    if node.value.binding.isSome then some (localPath.toList) else none
  let suffix := bindings.filter fun path => (path.head?).any (· > headIndex)
  let matched := bindings.filter fun path =>
    let actual : GornAddress := itemPath * ⟨clauseIndex :: path⟩
    targets.any fun arg => actual.take arg.source.depth == arg.source
  return suffix == matched && !matched.isEmpty

/-- The role-only operand union is now created solely by the source reader.
Reuse the existing governed-item projection until its legacy typed consumers
are migrated; the old author role types do not determine any native head. -/
def ClauseTree.numberedGovernedItems? (tree : ClauseTree Component)
    (source : NumberedSource SourcePayloadBinding) :
    Option (List (String × GovernedItem CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId)) := do
  let origin ← source.origin
  let items ← tree.numberedPredicateItemsAt? origin
  guard (items.map (fun (_, label, _) => label) == source.items.map Prod.fst)
  items.zip source.items |>.mapM fun ((itemPath, label, frames), (_, selected)) => do
    let roles : List (GornAddress × ClauseOperand CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId) ← match frames with
      | some frames => do
        guard (!frames.isEmpty && frames.all (validateNumberedTarget itemPath selected))
        frames.mapM fun frame => do
          let action ← frame.predicate
          return (frame.headSource, .action action)
      | none => do
        let (path, basis) ← tree.numberedOpenHead? itemPath
        pure [(path, ClauseOperand.openClause basis)]
    let bindings := selected.positionedSubtrees.filterMap fun (path, node) =>
      node.value.binding.map (fun payload => (itemPath * path, payload))
    guard (roles.all fun (path, role) =>
      match role with
      | .action value | .openClause value =>
        (bindings.filter fun (actual, payload) => actual == path && payload.identity == some value).length == 1
      | .detail _ => false)
    guard ((roles.map Prod.fst).eraseDups.length == roles.length)
    let project := selected.fold
      (β := GornAddress → RoseTree (SelectedNode
        (ClauseOperand CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId)))
      fun node children => fun path =>
        let value := node.binding.map fun payload =>
          (roles.find? (·.1 == path)).map Prod.snd |>.getD (.detail payload)
        .node (node.mapBindingAt value)
          (children.zipIdx.map fun (child, index) => child (path * ⟨[index]⟩))
    return (label, ← SelectedNode.governedItem (project itemPath))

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
