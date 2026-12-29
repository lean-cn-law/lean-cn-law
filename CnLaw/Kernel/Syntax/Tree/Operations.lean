import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Temporal.Edition.Prepared

/-! Operations consume typed facts supplied at a selected occurrence.
The source tree never stores an evidence provider. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects

variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

def Cursor.combineFacts (c : Cursor s) (facts : List FactStatus) : Except Failure FactStatus := do
  match ← c.operation, facts with
  | .negation, [one] => return one.not
  | .conjunction, first :: second :: rest =>
    return ConditionGrouping.all.evaluate first (second :: rest)
  | .disjunction, first :: second :: rest =>
    return ConditionGrouping.any.evaluate first (second :: rest)
  | _, _ => throw .invalidTree

/-- Evaluate the explicit grouping of a coordination against its actual
members. A punctuation mark, conjunction or shared modifier never supplies
a fact. The input function is caller evidence, absent from the static tree. -/
def Cursor.evaluateMembers (c : Cursor s) (fact : Cursor s → FactStatus) :
    Except Failure FactStatus := do
  let some op := c.node.row.group | throw .missingField
  let some parts := c.coordination | throw .invalidTree
  let first :: second :: rest := parts.members | throw .invalidTree
  return op.evaluate (fact first) ((second :: rest).map fact)

def Cursor.complement (c : Cursor s) (value : Bool) : Except Failure Bool := do
  let .booleanComplement ← c.operation | throw .wrongSource
  return !value

/-- Unknown identity is not an established difference. -/
def Cursor.sameObject (c : Cursor s) (left right : Option ObjectId) : Except Failure FactStatus := do
  let .sameObject ← c.operation | throw .wrongSource
  match left, right with
  | some x, some y => return FactStatus.ofBool (x == y)
  | _, _ => return .undetermined

/-- A typed diagnostic retains the binding between the statute, its
provision and the observed scope. -/
structure ProvisionScope (s : Selected db key) where
  authority : Cursor s
  provision : Cursor s
  scope : Cursor s

private def Cursor.nominalPair (c : Cursor s) : Except Failure (Cursor s × Cursor s) := do
  let some children := c.children | throw .invalidTree
  let relevant := children.filter (fun child =>
    ![PhraseStructure.Cat.lex .PUNCT, .lex .PART].contains child.node.row.grammar.category)
  let [mod,head] := relevant | throw .wrongSource
  let g := mod.node.row.grammar
  if !(g.dependency == some .nmod || (g.dependency.isNone && g.attachment == .adjunction)) ||
      head.node.row.grammar.dependency.isSome then
    throw .wrongSource
  return (mod,head)

/-- Follow only the one nominal complement of an adnominal phrase. -/
def Cursor.provisionScope (c : Cursor s) : Except Failure (ProvisionScope s) := do
  let .inProvision ← c.operation | throw .wrongSource
  let (qualifier,scope) ← c.nominalPair
  let some parts := qualifier.children | throw .invalidTree
  let source ← match parts.filter (·.node.row.grammar.category != .lex .PART) with
    | [child] => pure child
    | [_,_] => pure qualifier
    | _ => throw .wrongSource
  let (authority,provision) ← source.nominalPair
  return ⟨authority,provision,scope⟩

def ProvisionScope.evaluate (p : ProvisionScope s)
    (covers : ObjectId → ObjectId → ObjectId → FactStatus) : Except Failure FactStatus := do
  let some law := p.authority.identity | throw .missingEvidence
  let some rule := p.provision.identity | throw .missingEvidence
  let some scope := p.scope.identity | throw .missingEvidence
  return covers law rule scope

/-- An office and its owner must stay in the same printed item. -/
structure Office (s : Selected db key) where
  item : Cursor s
  owner : Cursor s
  member : Cursor s

private def Cursor.officeMembers (item phrase : Cursor s) : Except Failure (List (Office s)) := do
  let some owner := phrase.role .nmod | throw .wrongSource
  let some children := phrase.children | throw .invalidTree
  let [body] := children.filter (·.node.row.grammar.dependency.isNone) | throw .wrongSource
  unless children.length == 2 && owner.id < body.id do throw .wrongSource
  match body.coordination with
  | some group =>
    unless owner.node.row.grammar.distribution == .distributive do throw .missingEvidence
    return group.members.map fun member => ⟨item, owner, member⟩
  | none =>
    if !body.node.children.isEmpty then throw .invalidTree
    return [⟨item, owner, body⟩]

/-- Enumerate the selected numbered list, not a caller-chosen subset.
A distributed owner governs only the direct group in the same item. -/
def Cursor.exactOfficeHolders (c list : Cursor s) : Except Failure (List (Office s)) := do
  let .exactOfficeHolders ← c.operation | throw .wrongSource
  let some items := list.children | throw .invalidTree
  if items.isEmpty || c.id >= list.node.start then throw .wrongSource
  let mut linked := false
  for i in [list.id + 1:s.record.tree.index.nodes.size] do
    let some parent := Cursor.at? s i | throw .invalidTree
    if parent.node.children.contains list.id then
      let some siblings := parent.children | throw .invalidTree
      let some before := (siblings.filter (fun node => node.id < list.node.start &&
        node.node.row.grammar.category != .lex .PUNCT)).getLast? | throw .wrongSource
      linked := before.node.start ≤ c.id && c.id ≤ before.id
      break
  unless linked do throw .wrongSource
  let mut result := []
  let mut seen := []
  let mut location := none
  for item in items, n in [1:items.length + 1] do
    let some (.sentence p t [index]) := item.node.row.grammar.address | throw .wrongSource
    if index != n || !location.all (· == (p,t)) then throw .wrongSource
    location := some (p,t)
    let some children := item.children | throw .invalidTree
    let [group] := children.filter (·.node.row.grammar.category != .lex .PUNCT) | throw .wrongSource
    let phrases := match group.coordination with
      | some g => if g.modifiers.isEmpty then g.members else [group]
      | none => [group]
    for phrase in phrases do
      for office in ← item.officeMembers phrase do
        let some owner := office.owner.identity | throw .missingEvidence
        let some member := office.member.identity | throw .missingEvidence
        if seen.contains (owner,member) then throw .conflict
        seen := (owner,member) :: seen
        result := office :: result
  return result.reverse

/-- Project the roles actually marked in this subtree. A second relation
identity or two values for the same role cannot be resolved by list order.
The observation period retains the precision of the edition evidence. -/
def Cursor.relation {Time Instant : Type} [DecidableEq E] [Hashable E]
    (root : Cursor s) (windows : Edition.PreparedWindowLookup E Time)
    (clock : TemporalValidity.EditionClock Instant) (reading : LegalModel.ConceptReading) :
    Except Failure (TemporalObjectRelation Instant ObjectId (Option ObjectId)
      ObjectId ObjectId ObjectId LawSource.SourceText) := do
  unless reading.source == s.record.site.source do throw .wrongSource
  let some (ref, interval) := windows.resolve s.edition | throw .missingEvidence
  unless ref == s.ref do throw .wrongSource
  let some period := windows.clock.recordedWindow? interval | throw .missingEvidence
  let mut id := none
  let mut roles : List (ObjectId × ObjectId) := []
  let mut attributes : List (ObjectId × ObjectId) := []
  for i in [root.node.start:root.id+1] do
    let some c := Cursor.at? s i | throw .invalidTree
    let some slot := c.node.row.grammar.slot | continue
    let some value := c.identity | throw .missingEvidence
    match slot with
    | .identity =>
      if id.isSome then throw .conflict
      id := some value
    | .participant role =>
      if (roles.lookup role).isSome then throw .conflict
      roles := (role,value) :: roles
    | .attribute name =>
      if (attributes.lookup name).isSome then throw .conflict
      attributes := (name,value) :: attributes
  let some identity := id | throw .missingField
  let active : LegalModel.PropertyPeriod Instant :=
    ⟨fun instant => period.statusAt? clock instant == some .inForce⟩
  return ⟨fun role => roles.lookup role, ⟨identity,[reading],attributes.reverse.map fun (name,value) =>
    ⟨identity,name,value,active,.interpreted reading⟩⟩⟩

/-- A conclusion under a definition. The condition plan is compiled once
from the clause. Its input occurrences remain distinct even when two
objects happen to have the same identity. -/
structure DefinitionCase (s : Selected db key) where
  private mk ::
  effect : Cursor s
  result : Cursor s
  value : ObjectId
  inputs : List (Lean.Name × Cursor s × ObjectId)
  plan : CompiledCondition Facts

/-- Bind only conditions with real object identities. The conclusion must
come from the actual predicate of this clause, never a sibling clause. -/
def Hit.definitionCase {owner : Lean.Name} (clause : Hit s owner)
    (effect result : Cursor s) : Except Failure (DefinitionCase s) := do
  unless clause.node.row.grammar.category == .S &&
      clause.node.children.contains effect.id && effect.modality == some .definition &&
      effect.node.start ≤ result.id && result.id ≤ effect.id do throw .wrongSource
  let some value := result.identity | throw .missingEvidence
  let .ok plan := interpret clause | throw .invalidTree
  let bindings ← plan.inputs.mapM fun name => do
    let occurrence := (← query s name).cursor
    let some id := occurrence.identity | throw .missingEvidence
    return (name,occurrence,id)
  return ⟨effect,result,value,bindings,plan⟩

def DefinitionCase.evaluate (c : DefinitionCase s) (force : FactStatus)
    (observe : Cursor s → ObjectId → FactStatus) : FactStatus × Option ObjectId :=
  let facts : Facts := fun name =>
    match c.inputs.lookup name with
    | some (node,id) => observe node id
    | none => .undetermined
  let status := force.and (c.plan.evaluate facts)
  (status, if status == .established then some c.value else none)

theorem DefinitionCase.conclusion_iff (c : DefinitionCase s) (force : FactStatus)
    (observe : Cursor s → ObjectId → FactStatus) (id : ObjectId) :
    (c.evaluate force observe).2 = some id ↔
      (c.evaluate force observe).1 = .established ∧ c.value = id := by
  unfold evaluate
  simp only
  split <;> simp_all

end CnLaw.Syntax.Static
