import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Threshold

/-! Evidence for collective decisions. Read the governing predicate once,
retain exact occurrences, and keep an observation separate from the rule. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.VotingThreshold
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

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

private def Cursor.argument (c : Cursor s) (d : UD.DepRel) : Except Failure (Cursor s) := do
  let some arg := c.role d | throw .missingField
  if arg.node.row.grammar.category != .lex .ADP then return arg
  let some noun := arg.role .obl | throw .missingField
  return noun

def RatioCriterion.domainReference (criterion : RatioCriterion s) : Except Failure ObjectRef := do
  let some head := criterion.domainHead | throw .missingField
  head.objectReference

structure BoundRatio (s : Selected db key) where
  private mk ::
  criterion : RatioCriterion s
  evidence : SourceRatioObservation

/-- Both voting and counted alternatives use the same actual ratio and
population geometry, chosen within one actual argument of the governor.
A sibling institutional alternative cannot donate its identity. -/
def Cursor.ratioCriterionFor (governor : Cursor s) (role domainRole : UD.DepRel)
    (domain : ObjectRef) : Except Failure (BoundRatio s) := do
  let some predicate := governor.head | throw .missingField
  unless governor.node.row.grammar.category == .lex .VERB &&
      predicate.node.row.grammar.category == .lex .VERB &&
      predicate.node.children.isEmpty do throw .wrongSource
  let action ← predicate.actionIdentity
  let some argument := governor.role role | throw .missingField
  let scope ← if argument.node.row.grammar.category == .lex .ADP then do
      let some (_,complement) := argument.adposition .obl | throw .wrongSource
      pure complement
    else pure argument
  let criterion ← scope.ratioCriterion
  let some head := criterion.domainHead | throw .missingField
  let ref ← head.objectReference
  unless criterion.base.node.row.grammar.dependency == some domainRole && ref == domain
    do throw .wrongSource
  -- An actual single subject can qualify a non-subject ratio. A subject
  -- alternative is itself the counted scope, not another supplied actor.
  let actor ← if role == .nsubj then pure none else do
    let subject := governor.role .nsubj <|> (governor.parent?.bind fun parent =>
      if parent.node.row.grammar.category == .S &&
          governor.node.row.grammar.dependency.isNone && !governor.node.row.grammar.adjunction
        then parent.role .nsubj else none)
    match subject with
    | none => pure none
    | some subject => do
      let actor ← subject.nominalHead
      pure (some (⟨actor.id,← actor.objectReference⟩ : SourceObjectOccurrence ObjectRef))
  let baseMarker ← match criterion.populationMarker with
    | none => pure none
    | some marker => do
      let some value := marker.binding.bind (·.meaning) | throw .missingEvidence
      pure (some (marker.id,value))
  return ⟨criterion,⟨⟨predicate.id,some action⟩,argument.id,role,criterion.base.id,
    domainRole,⟨head.id,ref⟩,actor,baseMarker⟩⟩

omit [DecidableEq E] in
def BoundRatio.demand {T : Type} (ratio : BoundRatio s) (matter : T) : FactKey T :=
  ⟨s.record.site,ratio.evidence.predicate.occurrence,matter,.ratioObservation ratio.evidence⟩

omit [DecidableEq E] in
def BoundRatio.countStatus {T : Type} [DecidableEq T] (ratio : BoundRatio s) (matter : T)
    (rows : List (FactKey T × Nat × Nat)) : FactStatus :=
  match observed rows (ratio.demand matter) with
  | some (count,total) => (ratio.criterion.threshold.evaluate (some count) (some total)).toOption.getD .undetermined
  | none => .undetermined

omit [DecidableEq E] in
def BoundRatio.approvalStatus {T : Type} [DecidableEq T] (ratio : BoundRatio s) (matter : T)
    (base : Population) (rows : List (FactKey T × Option Tally)) : Option FactStatus := do
  guard (ratio.criterion.population == some base)
  let vote : Vote s := ⟨ratio.criterion.threshold,ratio.criterion.base,base⟩
  let some tally := (observed rows (ratio.demand matter)).join | return .undetermined
  return vote.approvalStatus tally

/-- Local counting geometry. The count-only proof needs these real
occurrences. Resolving legal identities is an additional step for
claims about an identified actor, action and matter. -/
inductive CountSyntax (s : Selected db key) where
  | alternative (institution voters : Cursor s) (threshold : Threshold s)
  | ballot (actor : Cursor s) (vote : Vote s)

omit [DecidableEq E] in
def Cursor.countSyntax (frame : Cursor s) : Except Failure (CountSyntax s) := do
  unless frame.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let actor ← frame.argument .obl
  if let some group := actor.projectedGroup then
    let [institution, voters] := group.members | throw .conflict
    let some cs := actor.children | throw .invalidTree
    let [_] := cs.filter (·.node.row.grammar.category == .lex .CCONJ) | throw .missingField
    unless actor.node.row.group == some .any do throw .wrongSource
    let ratio ← frame.threshold
    unless voters.node.start ≤ ratio.phrase.id && ratio.phrase.id ≤ voters.id do throw .wrongSource
    return .alternative institution voters ratio
  let method ← frame.argument .advmod
  let vote ← frame.vote
  unless method.node.start ≤ vote.base.id && vote.base.id ≤ method.id &&
    method.node.start ≤ vote.threshold.phrase.id && vote.threshold.phrase.id ≤ method.id do
    throw .wrongSource
  return .ballot actor vote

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
    unless !g.adjunction && [none,some UD.DepRel.conj].contains g.dependency do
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
  match ← frame.countSyntax with
  | .alternative institution voters ratio =>
    let some body ← voters.nominalOwner | throw .missingEvidence
    return ⟨predicate,subject,categories,owner,action,body,← (← voters.nominalHead).objectId,
      ratio,.alternative (← (← institution.nominalHead).objectId)⟩
  | .ballot actor vote =>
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
