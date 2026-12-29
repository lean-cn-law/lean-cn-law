import CnLaw.Kernel.Syntax.Tree.Threshold

/-! Evidence for collective decisions. Read the governing predicate once,
retain exact occurrences, and keep an observation separate from the rule. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.VotingThreshold
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Follow an explicit term in this edition, or read the direct typed value.
A category cannot masquerade as an individual or an organization. -/
def Cursor.objectId (c : Cursor s) : Except Failure ObjectId := do
  let terms := c.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  let value ← match terms with
    | [] => c.bound
    | [term] =>
      unless c.node.row.value.isNone do throw .conflict
      let source ← c.resolve term
      source.origin.bound
    | _ => throw .conflict
  match value.identity, value.referent with
  | some id, none | none, some (.object id) => return id
  | some id, some (.object other) =>
    if id == other then return id
    throw .conflict
  | _, _ => throw .missingEvidence

/-- A count may establish one alternative to an institutional act, or
measure an entire voting population. Each carries its own selected site. -/
inductive CountRoute where
  | alternative (institution : ObjectId)
  | ballot (population : Population)
  deriving DecidableEq

structure Collective (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  categories : List ObjectId
  owner : Option ObjectId
  action : ObjectId
  body : ObjectId
  member : ObjectId
  threshold : Threshold s
  route : CountRoute

private def Cursor.nominalHead (c : Cursor s) : Except Failure (Cursor s) := do
  let mut node := c
  for _ in [:c.id - c.node.start + 1] do
    if node.node.children.isEmpty then return node
    let some children := node.children | throw .invalidTree
    let [head] := children.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && g.attachment == .projection &&
        ![.lex .PUNCT,.lex .PART,.lex .CCONJ,.lex .DET].contains g.category) | throw .conflict
    node := head
  throw .invalidTree

private def Cursor.nominalOwner (c : Cursor s) : Except Failure (Option ObjectId) := do
  let h ← c.nominalHead
  let mut result := none
  for i in [h.id+1:c.id+1] do
    let some host := Cursor.at? s i | throw .invalidTree
    unless host.node.start ≤ h.id do continue
    let some children := host.children | throw .invalidTree
    for child in children do
      if child.node.row.grammar.dependency == some .nmod then
        if result.isSome then throw .conflict
        result := some (← (← child.nominalHead).objectId)
  return result

private def Cursor.argument (c : Cursor s) (d : UD.DepRel) : Except Failure (Cursor s) := do
  let some arg := c.role d | throw .missingField
  if arg.node.row.grammar.category != .lex .ADP then return arg
  let some noun := arg.role .obl | throw .missingField
  return noun

/-- The shared subject must govern this predicate through a verbal spine.
An embedded clause or another argument cannot supply the requested frame. -/
def Cursor.collective (frame : Cursor s) : Except Failure (Collective s) := do
  unless frame.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let some predicate := frame.head | throw .missingField
  unless predicate.node.row.grammar.category == .lex .VERB &&
      predicate.node.children.isEmpty do throw .wrongSource
  let action ← predicate.objectId
  let mut current := frame
  for i in [frame.id+1:s.record.tree.index.nodes.size] do
    let some node := Cursor.at? s i | throw .invalidTree
    unless node.node.children.contains current.id do continue
    let g := current.node.row.grammar
    unless g.attachment == .projection && [none,some UD.DepRel.conj].contains g.dependency do
      throw .wrongSource
    if node.node.row.grammar.category == .S then
      current := node
      break
    unless node.node.row.grammar.category == .lex .VERB do throw .wrongSource
    current := node
  unless current.node.row.grammar.category == .S do throw .wrongSource
  let some parts := current.children | throw .invalidTree
  let [subject] := parts.filter (fun p =>
    [some UD.DepRel.nsubj,some .obj].contains p.node.row.grammar.dependency) | throw .conflict
  let members := (subject.projectedGroup.map (·.members)).getD [subject]
  let categories ← members.mapM fun c => do (← c.nominalHead).objectId
  unless !categories.isEmpty && categories.eraseDups.length == categories.length do throw .conflict
  let owner ← if members.length == 1 then subject.nominalOwner else pure none
  let actor ← frame.argument .obl
  if let some group := actor.projectedGroup then
    let [institution, voters] := group.members | throw .conflict
    let some cs := actor.children | throw .invalidTree
    let [_] := cs.filter (·.node.row.grammar.category == .lex .CCONJ) | throw .missingField
    unless actor.node.row.group == some .any do throw .wrongSource
    let some body ← voters.nominalOwner | throw .missingEvidence
    let ratio ← frame.threshold
    unless voters.node.start ≤ ratio.phrase.id && ratio.phrase.id ≤ voters.id do throw .wrongSource
    return ⟨predicate,subject,categories,owner,action,body,← (← voters.nominalHead).objectId,
      ratio,.alternative (← (← institution.nominalHead).objectId)⟩
  let method ← frame.argument .advmod
  let vote ← frame.vote
  unless method.node.start ≤ vote.base.id && vote.base.id ≤ method.id &&
    method.node.start ≤ vote.threshold.phrase.id && vote.threshold.phrase.id ≤ method.id do
    throw .wrongSource
  return ⟨predicate,subject,categories,owner,action,← (← actor.nominalHead).objectId,
    ← (← vote.base.nominalHead).objectId,vote.threshold,.ballot vote.population⟩

/-- The key of a real-world observation. An action on another file, an
unrelated category or the wrong population supplies no evidence. -/
structure DecisionKey where
  site : Site
  occurrence : Nat
  matter : ObjectId
  action : ObjectId
  target : ObjectId
  owner : Option ObjectId
  actor : ObjectId
  member : Option ObjectId
  population : Option Population
  deriving DecidableEq

structure DecisionEvidence where
  institutional : List (DecisionKey × FactStatus) := []
  counts : List (DecisionKey × Nat × Nat) := []

private def observed {α : Type} (rows : List (DecisionKey × α)) (wanted : DecisionKey) :
    Option α := do
  let [(_,value)] := rows.filter (fun row => decide (row.1 = wanted)) | none
  return value

def Collective.demand (rule : Collective s) (matter target : ObjectId) : Option DecisionKey := do
  guard (rule.categories.contains target)
  let population := match rule.route with
    | .alternative _ => none
    | .ballot pop => some pop
  return ⟨s.record.site,rule.predicate.id,matter,rule.action,target,rule.owner,
    rule.body,some rule.member,population⟩

def Collective.institutionalDemand (rule : Collective s) (matter target : ObjectId) :
    Option DecisionKey := do
  let .alternative institution := rule.route | none
  return { (← rule.demand matter target) with actor := institution, member := none }

/-- A claimed actor can use only its own route. With no claimed actor
the alternatives are assessed as a disjunction of independent evidence. -/
def Collective.evaluate (rule : Collective s) (matter : ObjectId) (actor : Option ObjectId)
    (action target : ObjectId) (evidence : DecisionEvidence) : FactStatus := Id.run do
  if action != rule.action then return .negated
  let some key := rule.demand matter target | return .undetermined
  let status := match observed evidence.counts key with
    | some (count,total) => (rule.threshold.evaluate (some count) (some total)).toOption.getD .undetermined
    | none => .undetermined
  match rule.route with
  | .ballot _ => return if actor == some rule.body then status
      else if actor.isNone then .undetermined else .negated
  | .alternative institution =>
    let some request := rule.institutionalDemand matter target | return .undetermined
    let official := (observed evidence.institutional request).getD .undetermined
    if actor == some institution then return official
    if actor == some rule.body then return status
    return if actor.isNone then official.or status else .negated

/-- An alternative boundary may replace only the actual comparator of
this occurrence. It cannot rewrite an adjacent clause or the source. -/
def Collective.withBoundary (rule : Collective s) (field : Lean.Name) (kind : ThresholdKind) :
    Except Failure (Collective s) := do
  let h ← query s field
  let some (.ratioBoundary _) := h.cursor.binding.bind (·.meaning) | throw .wrongSource
  unless rule.threshold.operands.any (·.id == h.id) do throw .wrongSource
  let value := {rule.threshold.value with kind}
  if valid : value.valid then return {rule with threshold := {rule.threshold with value,valid}}
  throw .invalidTree

omit [DecidableEq E] in
/-- For any selected ballot and valid observation, evaluation uses
precisely the comparison on that occurrence and that population. -/
theorem Collective.ballot_known (rule : Collective s) (matter target : ObjectId)
    (population : Population) (key : DecisionKey)
    (ballot : rule.route = .ballot population)
    (requested : rule.demand matter target = some key)
    (count total : Nat) (pos : 0 < total) (within : count ≤ total) :
    rule.evaluate matter (some rule.body) rule.action target { counts := [(key,count,total)] } =
      FactStatus.ofBool (rule.threshold.value.meets count total) := by
  simp [Collective.evaluate, requested, observed, ballot,
    Threshold.evaluate_known _ count total (Nat.ne_of_gt pos) within]
  rfl

omit [DecidableEq E] in
theorem Collective.wrong_action (rule : Collective s) (matter target action : ObjectId)
    (actor : Option ObjectId) (facts : DecisionEvidence) (wrong : action ≠ rule.action) :
    rule.evaluate matter actor action target facts = .negated := by
  simp [Collective.evaluate, wrong]

end CnLaw.Syntax.Static
