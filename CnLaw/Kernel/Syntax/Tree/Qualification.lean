import CnLaw.Kernel.Syntax.Query.Evidence.Member
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Normative.RulePair

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Bind the participant in the event to the governing action and the
actual owner of the role. Sharing a patient does not share observations. -/
def Predication.demand (p : Predication s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let some owner ← p.object.nominalOwner | throw .missingEvidence
  let actor ← (← p.subject.nominalHead).objectId
  let target ← (← p.object.nominalHead).objectId
  return ⟨s.record.site,p.predicate.id,event,.action actor (← p.predicate.objectId) person target owner⟩

structure Qualification (s : Selected db key) where
  private mk ::
  action : Predication s
  role : ObjectId
  owner : ObjectId
  verb : ObjectId
  classes : List Objects.ObjectRef

omit [DecidableEq E] in
private def possessiveContent (modifier : Cursor s) : Except Failure (Cursor s) := do
  let some [owner,particle] := modifier.children | throw .wrongSource
  unless particle.node.row.grammar.category == .lex .PART &&
      particle.node.children.isEmpty && particle.node.row.value.isNone do throw .wrongSource
  return owner

omit [DecidableEq E] in
private def possessive (noun : Cursor s) : Except Failure (Cursor s) := do
  let some parts := noun.children | throw .invalidTree
  let [modifier] := parts.filter (·.node.row.grammar.adjunction) | throw .missingField
  possessiveContent modifier

/-- Read the category restriction from the patient's possessive modifier.
The subject supplies the membership condition, never the target list. -/
def Predication.qualification (p : Predication s) : Except Failure (Qualification s) := do
  unless p.modality == some .prohibition do throw .wrongSource
  let role ← (← p.subject.nominalHead).objectId
  let owner ← (← possessive p.subject).objectId
  let list ← possessive p.object
  let some group := list.projectedGroup | throw .missingField
  let classes ← group.members.mapM fun m => do
    let some ref := (← (← m.nominalHead).bound).referent | throw .missingEvidence
    let .category .. := ref | throw .wrongSource
    return ref
  unless !classes.isEmpty && classes.Nodup do throw .conflict
  return ⟨p,role,owner,← p.predicate.objectId,classes⟩

omit [DecidableEq E] in
def Qualification.membership (q : Qualification s) (atTime : T) (person : ObjectId) : FactKey T :=
  ⟨s.record.site,q.action.subject.id,atTime,.membership person q.owner q.role⟩

omit [DecidableEq E] in
def Qualification.holding (q : Qualification s) (atTime : T) (person : ObjectId)
    (category : Option Objects.ObjectRef) : FactKey T :=
  ⟨s.record.site,q.action.predicate.id,atTime,.holding person q.verb category⟩

omit [DecidableEq E] in
/-- A category outside the listed scope is excluded. With no identified
category, evidence of holding a post still cannot establish coverage. -/
def Qualification.evaluate [DecidableEq T] (q : Qualification s) (atTime : T)
    (person : ObjectId) (category : Option Objects.ObjectRef) (facts : Observations T) : FactStatus :=
  let scope := match category with
    | none | some .unidentified => FactStatus.undetermined
    | some (.object _) => .undetermined
    | some ref => .ofBool (q.classes.contains ref)
  ((q.membership atTime person).read facts).and
    (((q.holding atTime person category).read facts).and scope)

omit [DecidableEq E] in
private def includes (parent child : Cursor s) : Bool :=
  parent.node.start ≤ child.id && child.id < parent.id

/-- An externally assessed standard is not a measured number. Its body
lies in the clause's introductory adjunct, and the standard and group
must belong to the same complement under the duty. -/
def Cursor.assessment (duty body group standard : Cursor s) (event : T) :
    Except Failure (FactKey T) := do
  unless duty.modality == some .duty && duty.node.row.grammar.category == .lex .AUX do
    throw .wrongSource
  let some predicate := duty.parent? | throw .invalidTree
  let some clause := predicate.parent? | throw .invalidTree
  unless predicate.node.row.grammar.category == .lex .VERB &&
      clause.node.row.grammar.category == .S do throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let [scope] := parts.filter (·.node.row.grammar.adjunction)
    | throw .missingField
  let some arguments := predicate.children | throw .invalidTree
  let [target] := arguments.filter (·.node.row.grammar.category == .lex .NOUN)
    | throw .missingField
  let some modifier := standard.parent? | throw .invalidTree
  unless includes scope body && includes target modifier && includes target group &&
      modifier.node.row.grammar.adjunction && !includes modifier group &&
      standard.node.row.grammar.category == .lex .ADJ do throw .wrongSource
  return ⟨s.record.site,duty.id,event,.assessment (← body.objectId)
    (← group.objectId) (← standard.objectId)⟩

omit [DecidableEq E] in
theorem Qualification.excluded [DecidableEq T] (q : Qualification s) (atTime : T)
    (person system category : ObjectId) (facts : Observations T)
    (outside : q.classes.contains (.category system category) = false) :
    q.evaluate atTime person (some (.category system category)) facts = .negated := by
  simp only [Qualification.evaluate, outside, FactStatus.ofBool]
  cases (q.membership atTime person).read facts <;>
    cases (q.holding atTime person (some (.category system category))).read facts <;> rfl

/-- Independent source questions for a relative-clause qualification and
a distributed statutory scope. The latter is tested separately for each
(predicate, patient) pair. -/
structure ScopedDemand (T : Type) where
  private mk ::
  participation : FactKey T
  prescription : FactKey T
  application : FactKey T

def ScopedDemand.evaluate [DecidableEq T] (d : ScopedDemand T) (facts : Observations T) :
    FactStatus :=
  (d.participation.read facts).and ((d.prescription.read facts).and (d.application.read facts))

theorem ScopedDemand.established_iff [DecidableEq T] (d : ScopedDemand T)
    (facts : Observations T) :
    d.evaluate facts = .established ↔
      d.participation.read facts = .established ∧
      d.prescription.read facts = .established ∧ d.application.read facts = .established := by
  simp only [evaluate, FactStatus.and_eq_established_iff]

omit [DecidableEq E] in
/-- Bind only the direct argument of a restrictive relative clause. -/
def Cursor.relativeRelation (clause : Cursor s) (role : UD.DepRel) :
    Except Failure (Cursor s × Cursor s) := do
  let g := clause.node.row.grammar
  unless g.adjunction && g.dependency == some .acl && g.category == .lex .VERB do
    throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let [verb] := parts.filter (·.node.row.grammar.category == .lex .VERB) | throw .missingField
  let some arg := clause.role role | throw .missingField
  unless verb.node.children.isEmpty && verb.node.row.grammar.dependency.isNone &&
      !verb.node.row.grammar.adjunction && arg.node.row.grammar.category == .lex .NOUN &&
      parts.all (fun c => c.id == verb.id || c.id == arg.id ||
        c.node.row.grammar.category == .lex .PART) do throw .wrongSource
  return (verb,← arg.nominalHead)

omit [DecidableEq E] in
private def relative (noun : Cursor s) (role : UD.DepRel) :
    Except Failure (Cursor s × Cursor s) := do
  let some [clause,head] := noun.children | throw .missingField
  unless (← noun.nominalHead).id == head.id &&
      (noun.node.row.input.isSome || noun.node.row.group == some .all) do throw .wrongSource
  clause.relativeRelation role

def BoundTarget.scopedDemand (t : BoundTarget s) (event : T) : Except Failure (ScopedDemand T) := do
  let [scope] := t.modifiers | throw .missingField
  let g := scope.node.row.grammar
  unless g.category == .lex .ADP && g.dependency == some .obl &&
      g.distribution == .distributive && g.adjunction do throw .wrongSource
  let some parts := scope.children | throw .invalidTree
  let [range] := parts.filter (·.node.row.grammar.category != .lex .ADP) | throw .conflict
  unless range.node.row.grammar.category == .lex .NOUN do throw .wrongSource
  let (joins,org) ← relative t.frame.subject .obj
  let (prescribes,law) ← relative range .nsubj
  let actor ← (← t.frame.subject.nominalHead).objectId
  let limit ← (← range.nominalHead).objectId
  let member ← (← t.member.nominalHead).objectId
  let site := s.record.site
  return ⟨⟨site,joins.id,event,.relation actor (← joins.objectId) (← org.objectId)⟩,
    ⟨site,prescribes.id,event,.relation (← law.objectId) (← prescribes.objectId) limit⟩,
    ⟨site,t.member.id,event,.withinScope limit (← t.frame.predicate.objectId) member⟩⟩

/-- A category is not a particular actor. An explicitly conditioned
qualifier narrows the class, including through an edition-bound term. -/
private def declaredClass (n : Cursor s) : Except Failure (ObjectId × ObjectId) := do
  let some input := n.node.row.input | throw .missingEvidence
  let category ← (← n.nominalHead).objectId
  let hit ← query s input
  if hit.id == (← n.nominalHead).id then return (category,category)
  if let some modifier ← n.nominalModifier .amod then
    unless modifier.node.start ≤ hit.id && hit.id ≤ modifier.id do throw .wrongSource
    return (category,← hit.cursor.objectId)
  throw .wrongSource

private def Cursor.subjectClassIds (n : Cursor s) :
    Except Failure (Option (ObjectId × ObjectId)) := do
  let uses := n.node.row.grammar.references.filterMap fun link =>
    match link with | .exported name => some name | _ => none
  match uses with
  | [] => if n.node.row.input.isSome then return some (← declaredClass n) else return none
  | [name] =>
    let origin := (← n.resolve name).origin
    if origin.node.row.input.isSome then return some (← declaredClass origin)
    return none
  | _ => throw .conflict

def Cursor.membershipKey (n : Cursor s) (event : T) (actor : ObjectId) :
    Except Failure (FactKey T) := do
  let some (category,kind) ← n.subjectClassIds | throw .missingEvidence
  return ⟨s.record.site,n.id,event,.membership actor category kind⟩

/-- An activity in a statutory range needs a qualifying subject, an
applicable prescription, and coverage of this particular activity.
None of these attest that the activity has already occurred. -/
def Activity.scopedDemand (a : Activity s) (event : T) (actor : ObjectId) :
    Except Failure (ScopedDemand T) := do
  unless [some NKind.permission,some .right].contains a.modal.modality && a.predicate.node.row.input.isNone &&
      a.subject.node.row.input.isSome do throw .wrongSource
  let [scope] := a.distributed | throw .missingField
  let g := scope.node.row.grammar
  unless g.category == .lex .ADP && g.dependency == some .obl do throw .wrongSource
  let some (_,range) := scope.adposition .obl | throw .wrongSource
  unless scope.node.row.input.isSome != range.node.row.input.isSome do throw .wrongSource
  unless range.node.row.grammar.category == .lex .NOUN &&
      range.node.row.grammar.dependency == some .obl &&
      range.operation.toOption == some .inProvision do throw .wrongSource
  let some modifier ← range.nominalModifier .nmod | throw .missingField
  let prescription ← modifier.nominalHead
  let some law ← modifier.nominalModifier .nmod | throw .missingField
  let membership ← a.subject.membershipKey event actor
  let limit ← (← range.nominalHead).objectId
  let site := s.record.site
  return ⟨membership,
    ⟨site,prescription.id,event,.relation (← law.objectId) (← prescription.objectId) limit⟩,
    ⟨site,a.predicate.id,event,.withinScope limit (← a.predicate.objectId) actor⟩⟩

omit [DecidableEq E] in
/-- A nominal restriction denotes its head, not every example in its open
enumeration. A detached list with no following class head is ambiguous. -/
private def restriction (node : Cursor s) : Except Failure (Cursor s) := do
  let mut c := node
  for _ in [:node.id - node.node.start + 1] do
    if c.node.children.isEmpty then
      unless c.node.row.grammar.category == .lex .NOUN && c.identity.isSome do throw .missingEvidence
      return c
    let some parts := c.children | throw .invalidTree
    let rest := parts.dropWhile fun p => p.node.row.grammar.category != .lex .PART ||
      (p.binding.bind (·.meaning)) != some (.boolean true)
    let nouns := (if rest.isEmpty then parts else rest.drop 1).filter fun p =>
      p.node.row.grammar.category == .lex .NOUN && !p.node.row.grammar.adjunction &&
        p.node.row.grammar.dependency.isNone
    let [head] := nouns | throw .conflict
    c := head
  throw .invalidTree

/-- A legal source is a requirement, not evidence. A printed statute
can occur alone or with an explicit provision. Nominal restrictions
belong to the selected member or to its distributive modifiers. -/
structure StatutoryDemand (T : Type) where
  private mk ::
  principal : ObjectId
  authority : FactKey T
  subjectMatter : FactKey T
  restrictions : List (FactKey T)

/-- The same legal source reading is used for a distributed obligation
and a local nominally ascribed duty; the caller validates its scope. -/
private structure StatutorySource (s : Selected db key) where
  occurrence : Cursor s
  law : ObjectId
  provision : Option ObjectId

private def Cursor.statutorySource (scope : Cursor s) : Except Failure (StatutorySource s) := do
  let some (prep,basis) := scope.adposition .obl | throw .wrongSource
  unless (prep.binding.bind (·.meaning)) == some (.legalBasis .sourceRequired) do throw .wrongSource
  let basisHead ← (← basis.nominalHead).objectId
  let (law,provision) ← match ← basis.nominalModifier .nmod with
    | none => pure (basisHead,none)
    | some n => do pure (← (← n.nominalHead).objectId,some basisHead)
  return ⟨basis,law,provision⟩

def BoundTarget.statutoryDemand (t : BoundTarget s) (event : T) (holder item : ObjectId)
    (member : Option ObjectId := none) : Except Failure (StatutoryDemand T) := do
  unless t.frame.modality == some .duty do throw .wrongSource
  let [scope] := t.modifiers.filter (·.node.row.grammar.category == .lex .ADP)
    | throw .missingEvidence
  unless scope.node.row.grammar.dependency == some .obl &&
      scope.node.row.grammar.distribution == .distributive do throw .wrongSource
  let basis ← scope.statutorySource
  let operation ← t.frame.predicate.objectId
  let site := s.record.site
  let mut deps := t.modifiers.filter (·.id != scope.id)
  for child in ← t.member.nominalDependents (fun role => role == .nmod || role == .compound) do
    if child.node.row.grammar.category == .lex .NOUN && !deps.any (·.id == child.id) then
      deps := child :: deps
  let restrictions ← deps.mapM fun d => do
    let head ← restriction d
    let some id := head.identity | throw .missingEvidence
    return (⟨site,head.id,event,.association holder id item⟩ : FactKey T)
  let head ← t.member.nominalHead
  let (principal,required) ← match ← t.frame.subject.subjectClassIds, member with
    | none, none => do pure (← t.frame.subject.objectId,restrictions)
    | some (category,kind), some actor =>
      if actor == category || actor == kind || actor != holder then throw .wrongSource
      pure (actor,⟨site,t.frame.subject.id,event,.membership actor category kind⟩ :: restrictions)
    | _, _ => throw .missingEvidence
  return ⟨principal,
    ⟨site,basis.occurrence.id,event,.applicability basis.law basis.provision operation holder item⟩,
    ⟨site,head.id,event,.association holder (← head.objectId) item⟩,required⟩

omit [DecidableEq E] in
def StatutoryDemand.evaluate [DecidableEq T] (d : StatutoryDemand T)
    (actor : ObjectId) (facts : Observations T) : FactStatus :=
  if actor != d.principal then .negated else
    FactStatus.all ((d.authority :: d.subjectMatter :: d.restrictions).map (·.read facts))

omit [DecidableEq E] in
theorem StatutoryDemand.established_iff [DecidableEq T] (d : StatutoryDemand T)
    (actor : ObjectId) (facts : Observations T) :
    d.evaluate actor facts = .established ↔ actor = d.principal ∧
      ∀ k ∈ d.authority :: d.subjectMatter :: d.restrictions, k.read facts = .established := by
  by_cases h : actor = d.principal <;> simp [evaluate,h,FactStatus.all_eq_established_iff]

omit [DecidableEq E] in
/-- The definition supplies all restrictions. The subject and category
arguments identify the requested reading, never a subset of its premises. -/
def Cursor.assessClassification (definition subject category : Cursor s)
    (observe : Cursor s → Cursor s → FactStatus) : Except Failure (FactStatus × Option ObjectId) := do
  unless definition.modality == some .definition do throw .wrongSource
  let some clause := definition.parent? | throw .invalidTree
  let some first := clause.role .nsubj | throw .missingField
  unless clause.node.row.grammar.category == .S && first.id < definition.id &&
      (← first.nominalHead).id == subject.id && subject.identity.isSome &&
      definition.node.start ≤ category.id && category.id ≤ definition.id do throw .wrongSource
  let some host := category.parent? | throw .invalidTree
  unless host.node.row.grammar.adjunction &&
      host.node.row.grammar.references.any (fun link => match link with
        | .exported .. => true | _ => false) do throw .wrongSource
  let some members := host.children | throw .invalidTree
  unless members.getLast?.map (·.id) == some category.id do throw .wrongSource
  let some value := category.identity | throw .missingEvidence
  let mut scope := []
  for i in [first.node.start:first.id] do
    let some part := Cursor.at? s i | throw .invalidTree
    let some parent := part.parent? | throw .invalidTree
    if parent.node.start ≤ subject.id && subject.id ≤ parent.id &&
        !(part.node.start ≤ subject.id && subject.id ≤ part.id) then
      let g := part.node.row.grammar
      unless g.adjunction || g.dependency == some .compound do throw .wrongSource
      scope := (← restriction part) :: scope
  if scope.isEmpty then throw .missingEvidence
  let status := FactStatus.all (scope.reverse.map fun feature => observe feature subject)
  return (status, if status == .established then some value else none)

/-- One condition input at its actual occurrence. A class observation and
a transitive action require different evidence even if their IDs agree. -/
structure ConductInput (s : Selected db key) where
  private mk ::
  field : Lean.Name
  occurrence : Cursor s
  meaning : ObjectId
  action : Bool
  qualifies : Option ObjectId

structure ConductCase (s : Selected db key) where
  private mk ::
  condition : CompiledCondition Facts
  inputs : List (ConductInput s)

omit [DecidableEq E] in
/-- Reuse the native condition plan. All action branches must agree on
the participants and the exact modal occurrence. A different independent
clause or an unrelated observation cannot enter the same case. -/
def Hit.conductCase {name : Lean.Name} (hit : Hit s name) : Except Failure (ConductCase s) := do
  let .ok plan := interpret hit | throw .invalidTree
  let mut common : Option (Predication s) := none
  let inputs ← plan.inputs.mapM fun field => do
    let c := (← query s field).cursor
    unless hit.node.start ≤ c.id && c.id ≤ hit.id do throw .wrongSource
    let some id := c.identity | throw .missingEvidence
    let action := c.node.row.grammar.category == .lex .VERB
    let qualifies ← if c.node.row.grammar.category == .lex .ADV then do
        unless c.node.row.grammar.dependency == some .advmod && c.node.children.isEmpty do
          throw .wrongSource
        let some branch := c.parent? | throw .invalidTree
        let some children := branch.children | throw .invalidTree
        let [verb] := children.filter (·.node.row.grammar.category == .lex .VERB)
          | throw .conflict
        let some input := verb.node.row.input | throw .missingEvidence
        unless branch.node.row.group == some .all && !branch.node.row.grammar.adjunction &&
            verb.node.row.grammar.dependency.isNone && verb.node.children.isEmpty &&
            plan.inputs.contains input && (← query s input).id == verb.id do throw .wrongSource
        let some op := verb.identity | throw .missingEvidence
        pure (some op)
      else pure none
    return (⟨field,c,id,action,qualifies⟩ : ConductInput s)
  for input in inputs do
    unless input.action do continue
    let p ← input.occurrence.predication
    let some modal := p.modal | throw .missingEvidence
    unless hit.node.start ≤ modal.id && modal.id ≤ hit.id do throw .wrongSource
    if let some first := common then
      unless first.subject.id == p.subject.id && first.object.id == p.object.id &&
          first.modal.map (·.id) == some modal.id do throw .conflict
    common := some p
  let some p := common | throw .missingField
  for input in inputs do
    if input.action || input.qualifies.isSome then continue
    let i := input.occurrence.id
    unless (p.subject.node.start ≤ i && i ≤ p.subject.id) ||
        (p.object.node.start ≤ i && i ≤ p.object.id) do throw .wrongSource
  return ⟨plan,inputs⟩

omit [DecidableEq E] in
def ConductCase.demands (c : ConductCase s) (event : T) (actor item : ObjectId) :
    List (Lean.Name × FactKey T) :=
  c.inputs.map fun input =>
    let role := match input.qualifies with
      | some op => FactRole.qualifiedRelation actor op input.meaning item
      | none => if input.action then FactRole.relation actor input.meaning item
        else FactRole.association actor input.meaning item
    (input.field,⟨s.record.site,input.occurrence.id,event,role⟩)

omit [DecidableEq E] in
def ConductCase.evaluate [DecidableEq T] (c : ConductCase s) (event : T)
    (actor : ObjectId) (item : Option ObjectId) (facts : Observations T) : FactStatus :=
  match item with
  | none => .undetermined
  | some target =>
    let keys := c.demands event actor target
    (bindConditionObservations c.condition keys).evaluate facts


/-- A class-qualified ascription binds the qualifier and its category at
one occurrence. The right or duty is distinct from the covered activity. -/
structure PositionScope (s : Selected db key) where
  private mk ::
  holder : Cursor s
  authority : ObjectId
  category : ObjectId
  head : ObjectId
  kind : NKind
  contents : List (AscribedContent s)
  input : Lean.Name
  plan : CompiledCondition Facts

def Hit.positionScope {name : Lean.Name} (root : Hit s name) :
    Except Failure (PositionScope s) := do
  let some positions := root.cursor.ascriptions | throw .wrongSource
  let first :: _ := positions | throw .missingField
  let some contents := positions.mapM (·.content) | throw .missingField
  unless positions.all (fun p => p.nominal.id == first.nominal.id && p.kind == first.kind)
    do throw .conflict
  unless (contents.map (·.action)).eraseDups.length == contents.length &&
    (contents.map (·.identity)).eraseDups.length == contents.length &&
    contents.all (fun c => !(contents.any (·.identity == c.action))) do throw .conflict
  let some [authority,category] := first.holder.children | throw .wrongSource
  unless authority.node.row.grammar.dependency == some .nmod &&
    (← first.holder.nominalHead).id == category.id do throw .wrongSource
  let some input := first.holder.node.row.input | throw .missingEvidence
  let .ok plan := interpret root | throw .wrongSource
  unless plan.inputs == [input] && (← query s input).id == category.id do throw .wrongSource
  let some values := first.nominal.node.row.value | throw .missingField
  let [head] := values.filterMap (·.identity) | throw .conflict
  return ⟨first.holder,← authority.objectId,← category.objectId,head,first.kind,contents,input,plan⟩

structure PositionReport where
  kind : NKind
  identity : ObjectId
  eligible : FactStatus
  incident : FactStatus

namespace PositionScope

omit [DecidableEq E] in
def rule (p : PositionScope s) (force : FactStatus) : RulePair.Rule Facts (List ObjectId) FactStatus :=
  p.plan.toRule (p.contents.map (·.identity)) (fun _ => [force])

omit [DecidableEq E] in
def membership (p : PositionScope s) (event : T) (person : ObjectId) : FactKey T :=
  ⟨s.record.site,p.holder.id,event,.membership person p.authority p.category⟩

omit [DecidableEq E] in
def demand (p : PositionScope s) (event : T) (person action : ObjectId) : Option (ObjectId × FactKey T) := do
  let [c] := p.contents.filter (·.action == action) | none
  return (c.identity,⟨s.record.site,c.occurrence.id,event,
    .qualifiedRelation person action p.head c.identity⟩)

omit [DecidableEq E] in
/-- Eligibility does not certify a specific incident. Missing, conflicting
and misaddressed observations remain unknown. -/
def assess (p : PositionScope s) [DecidableEq T] (event : T) (person action : ObjectId)
    (force : FactStatus) (observations : Observations T) :
    Option PositionReport := do
  let (identity,incident) ← p.demand event person action
  let eligible := Observation.ruleOnMember (p.rule force) id identity fun _ k =>
    if k == p.input then (p.membership event person).read observations else .undetermined
  return ⟨p.kind,identity,eligible,eligible.and (incident.read observations)⟩

omit [DecidableEq E] in
/-- An established incident needs both applicability and the specific
observation keyed by the selected action, person and event. -/
theorem incident_iff (p : PositionScope s) [DecidableEq T] (event : T)
    (person action right : ObjectId) (force : FactStatus) (facts : Observations T)
    (key : FactKey T) (report : PositionReport)
    (selected : p.demand event person action = some (right,key))
    (found : p.assess event person action force facts = some report) :
    report.incident = .established ↔
      report.eligible = .established ∧ key.read facts = .established := by
  simp [assess, selected] at found
  subst report
  exact FactStatus.and_eq_established_iff _ _

end PositionScope


/-- An observation of a procedural step is attributed to the actor of
its own clause and concerns the same person and event as the main act. -/
structure ProcedureStep (s : Selected db key) where
  private mk ::
  input : Lean.Name
  predicate : Cursor s
  action : ObjectId
  actor : ObjectRef

structure Procedure (s : Selected db key) where
  private mk ::
  subject : Cursor s
  focus : Cursor s
  kind : NKind
  action : ObjectId
  steps : List (ProcedureStep s)
  plan : CompiledCondition Facts

/-- A marked conditional precedes a single normative predicate. Read
only the plan's actual observations, preserving grouping and negation. -/
def Hit.procedure {name : Lean.Name} (root : Hit s name) : Except Failure (Procedure s) := do
  unless root.node.row.grammar.category == .S do throw .wrongSource
  let some subject := root.cursor.role .nsubj | throw .missingEvidence
  let some parts := root.cursor.children | throw .invalidTree
  let [body] := parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) | throw .wrongSource
  let some branches := body.children | throw .invalidTree
  let [condition,focus] := branches.filter (·.node.row.grammar.category != .lex .PUNCT)
    | throw .wrongSource
  unless condition.node.row.grammar.link == some .conditional &&
    condition.node.row.grammar.category == .S && focus.node.row.grammar.category == .lex .VERB &&
    !focus.node.row.grammar.adjunction && focus.node.row.grammar.dependency.isNone do throw .wrongSource
  let some kind := focus.modality | throw .missingField
  unless focus.normativeOperator do throw .wrongSource
  let some words := focus.children | throw .invalidTree
  let [act] := words.filter (·.node.row.grammar.category == .lex .VERB) | throw .conflict
  unless act.node.children.isEmpty && act.node.row.grammar.dependency.isNone do throw .wrongSource
  let .ok plan := interpret root | throw .wrongSource
  if plan.inputs.isEmpty then throw .missingEvidence
  let steps ← plan.inputs.mapM fun input => do
    let predicate := (← query s input).cursor
    unless includes condition predicate do throw .wrongSource
    let actor ← predicate.conditionSubject
    unless includes condition actor do throw .wrongSource
    let binding ← actor.bound
    let who ← match binding.referent with
      | some .unidentified => throw .missingEvidence
      | some ref => pure ref
      | none => pure (.object (← actor.objectId))
    return ProcedureStep.mk input predicate (← predicate.objectId) who
  return ⟨subject,act,kind,← act.objectId,steps,plan⟩

namespace Procedure

omit [DecidableEq E] in
def demands (p : Procedure s) (event : T) (person : ObjectId) : List (Lean.Name × FactKey T) :=
  p.steps.map fun step => (step.input,⟨s.record.site,step.predicate.id,event,
    .performance person step.action step.actor⟩)

omit [DecidableEq E] in
def rule (p : Procedure s) [DecidableEq T] (event : T) (person : ObjectId)
    (scope eligible occurrence : FactStatus) :
    RulePair.Rule (Observations T) (NKind × ObjectId) FactStatus :=
  let keys := p.demands event person
  let bound := bindConditionObservations p.plan keys
  bound.toRule (p.kind,p.action) (fun _ => [scope,eligible,occurrence])

omit [DecidableEq E] in
/-- The occurrence is an independent premise, even when all procedural
steps are known. No completed procedure by itself supplies a permission. -/
theorem active (p : Procedure s) [DecidableEq T] (event : T) (person : ObjectId)
    (scope eligible occurrence : FactStatus) (facts : Observations T) :
    (p.rule event person scope eligible occurrence).activeStatus facts =
      scope.and (eligible.and (occurrence.and (p.plan.evaluate fun field =>
        (((p.demands event person).lookup field).map (·.read facts)).getD .undetermined))) := by
  exact FactStatus.and_established _

end Procedure

/-- A holder's qualified nominal identifies a class, not the person who
performed the conduct. The observations are keyed at its actual source. -/
def Cursor.objectOccurrence (c : Cursor s) : Except Failure SourceObjectOccurrence := do
  return ⟨c.id,← c.objectId⟩

/-- A condition is not another nominal relation facet. This private view
is produced only by the selected beneficiary scope compiler, after its
actual condition inputs and observation demands have been matched. -/
private structure OwnedNominalCondition (s : Selected db key) where
  head : Cursor s
  attachment : Cursor s

private def OwnedNominalCondition.owns (condition : OwnedNominalCondition s)
    (head attachment : Nat) : Bool :=
  condition.head.id == head && condition.attachment.id == attachment

/-- Expand only recognized nominal attachments. A nested qualifier is
visited through its actual nominal spine; shared qualifiers are distributed
only through the existing coordination layout. Collective attachments and
unsupported nested clauses remain unresolved. -/
private def nominalQualificationEdges (fuel : Nat) (governor : Nat) (c : Cursor s)
    (condition : Option (OwnedNominalCondition s) := none) :
    Except Failure (List SourceQualificationOccurrence) := do
  match fuel with
  | 0 => throw .invalidTree
  | n+1 =>
    let some relation := c.node.row.grammar.dependency | throw .wrongSource
    unless [UD.DepRel.nmod,.amod,.compound].contains relation do throw .wrongSource
    let group := c.projectedGroup
    if group.any (fun g => g.modifiers.any (fun m =>
        m.node.row.grammar.distribution != .distributive)) then throw .missingEvidence
    let members := group.map (·.members) |>.getD [c]
    let rows ← members.mapM fun member => do
      let (head,attached) ← member.nominalStructure
      let occurrence ← head.objectOccurrence
      let shared ← match group with
        | none => pure []
        | some g => do
          let some shared := g.modifiersFor member | throw .wrongSource
          pure shared
      let nested ← ((shared ++ attached).filter (fun attachment =>
        !condition.any (fun verified => verified.owns head.id attachment.id))).mapM
          (fun attachment => nominalQualificationEdges n head.id attachment condition)
      return ({ governor, attachment := c.id, relation, member := occurrence } : SourceQualificationOccurrence) :: nested.flatten
    return rows.flatten
termination_by structural fuel

/-- Nominal source observations do not require inventing a governing verb.
Use exactly the same selection and qualifier-edge interpretation as
predicate participation. -/
def Cursor.nominalGroupQualifications (nominal : Cursor s) :
    Except Failure (List (SourceObjectOccurrence × List SourceQualificationOccurrence)) := do
  let members ← nominal.nominalSelections
  members.mapM fun member => do
    if member.collective then throw .missingEvidence
    let head ← member.head.objectOccurrence
    let edges ← (member.shared ++ member.dependents).mapM fun attachment =>
      nominalQualificationEdges (attachment.id - attachment.node.start + 1) head.occurrence attachment
    return (head,edges.flatten)

def AscribedAction.qualifiedHolder (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let holder := a.position.holder
  let some input := holder.node.row.input | throw .missingEvidence
  let hit ← query s input
  let (head,attached) ← holder.nominalStructure
  unless holder.projectedGroup.isNone do throw .wrongSource
  let some categoryId := head.identity | throw .missingEvidence
  let category : SourceObjectOccurrence := ⟨head.id,categoryId⟩
  let edges ← attached.mapM fun attachment => nominalQualificationEdges
    (attachment.id - attachment.node.start + 1) head.id attachment
  let qualifications := edges.flatten
  unless hit.id == head.id || qualifications.any (fun q => q.member.occurrence == hit.id) do throw .wrongSource
  if hit.id == head.id then
    if let [q] := qualifications then
      if q.relation == .nmod && q.governor == head.id && attached.any (·.id == q.attachment) then
        return ⟨s.record.site,holder.id,event,.membership person q.member.identity category.identity⟩
  unless !qualifications.isEmpty do throw .missingEvidence
  return ⟨s.record.site,holder.id,event,.qualifiedMembership person category qualifications⟩

/-- Explicit evidence of a holder performing one actual coordinated object member.
The member must come from the action, never a sibling or another norm. -/
def AscribedAction.memberConduct (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (List (FactKey T)) := do
  unless a.subject.isNone do throw .wrongSource
  let some obj := a.object | throw .missingEvidence
  let some group := obj.projectedGroup | throw .missingEvidence
  group.members.mapM fun member => do
    let target ← (← member.nominalHead).objectId
    return ⟨s.record.site,member.id,event,.relation person (← a.predicate.objectId) target⟩

/-- An external statutory matter is not a direct syntactic object. Identify
    the expressly marked legal basis before asking separate questions about
    applicability and conduct. Neither question certifies the other. -/
structure AscribedStatutoryConduct (T : Type) where
  private mk ::
  authority : FactKey T
  applicability : FactKey T
  performance : FactKey T

def AscribedAction.statutoryConduct (a : AscribedAction s) (event : T)
    (person provision matter : ObjectId) : Except Failure (AscribedStatutoryConduct T) := do
  unless a.position.kind == .duty && a.subject.isNone && a.object.isNone do throw .wrongSource
  let [scope] := a.modifiers | throw .missingEvidence
  let g := scope.node.row.grammar
  unless g.adjunction && g.category == .lex .ADP && g.dependency == some .advmod do throw .wrongSource
  let basis ← scope.statutorySource
  if basis.provision.any (· != provision) then throw .wrongSource
  let op ← a.predicate.objectId
  return ⟨⟨s.record.site,basis.occurrence.id,event,.statutoryBasis basis.law provision matter⟩,
    ⟨s.record.site,basis.occurrence.id,event,.applicability basis.law (some provision) op person matter⟩,
    ⟨s.record.site,a.predicate.id,event,.qualifiedRelation person op provision matter⟩⟩

/-- No global identity is inferred from a date, spelling or declaration
name. A valid source-only predicate has a unique modality binding with no
object/referent. Conflicting or unresolved references are not absence. -/
def Cursor.predicateOccurrence (c : Cursor s) : Except Failure SourcePredicateOccurrence := do
  unless c.node.children.isEmpty && c.node.row.grammar.category == .lex .VERB do
    throw .wrongSource
  if let .ok id := c.objectId then return ⟨c.id,some id⟩
  unless !c.node.row.grammar.references.any (fun link =>
      match link with | .exported .. => true | _ => false) do throw .wrongSource
  let binding ← c.bound
  unless binding.identity.isNone && binding.referent.isNone && c.modality.isSome do
    throw .wrongSource
  return ⟨c.id,none⟩

/-- The same nominal edge geometry used by participation also qualifies
premise targets. Do not detach nested owners or promote them to the head. -/
def Cursor.qualifiedConditionObject (obj : Cursor s) :
    Except Failure (SourceObjectOccurrence × List SourceQualificationOccurrence) := do
  let (head,attached) ← obj.nominalStructure
  let target ← head.objectOccurrence
  let edges ← attached.mapM fun attachment => nominalQualificationEdges
    (attachment.id - attachment.node.start + 1) head.id attachment
  return (target,edges.flatten)

/-- A single direct ascribed object retains its actual action and all
nominal qualifications. An observed action is not part of eligibility. -/
def AscribedAction.conductDemand (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  unless a.subject.isNone && a.modifiers.isEmpty do throw .wrongSource
  let some obj := a.object | throw .missingEvidence
  let (target,nominal) ← obj.qualifiedConditionObject
  let some parent := a.predicate.parent? | throw .wrongSource
  let some parts := parent.children | throw .invalidTree
  let manner ← (parts.filter fun part => part.node.row.grammar.dependency == some .advmod).mapM fun part => do
    unless part.node.children.isEmpty && !part.node.row.grammar.adjunction &&
        part.node.row.grammar.category == .lex .ADV do throw .wrongSource
    let member ← part.objectOccurrence
    pure (⟨a.predicate.id, part.id, .advmod, member⟩ : SourceQualificationOccurrence)
  let qualifications := nominal ++ manner
  let action ← a.predicate.objectId
  let role := match qualifications with
    | [] => FactRole.relation person action target.identity
    | _ => FactRole.qualifiedCondition person ⟨a.predicate.id,some action⟩ target qualifications
  return ⟨s.record.site,a.predicate.id,event,role⟩

/-- Read the actual marked group branch. The compiler already projects an
explicit grouped observation to the named head; it does not observe objects
of a verbal branch as independent conditions. -/
private def Cursor.circumstanceDemand (branch : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (Lean.Name × FactKey T) := do
  let mut inputs := []
  for id in [branch.node.start:branch.id+1] do
    let some c := Cursor.at? s id | throw .invalidTree
    if let some input := c.node.row.input then inputs := (input,c) :: inputs
  let [(input,source)] := inputs | throw .missingEvidence
  let hit ← query s input
  let some parts := branch.children | throw .invalidTree
  let (role,occurrence) ← match branch.node.row.grammar.category with
    | .lex .ADJ | .lex .NOUN => do
      let head ← if parts.isEmpty then pure branch else do
        let [head] := parts | throw .wrongSource
        pure head
      unless hit.id == head.id && [head.id,branch.id].contains source.id &&
          head.node.children.isEmpty do throw .wrongSource
      pure (FactRole.state person (← head.objectId),head.id)
    | .lex .VERB => do
      let [head] := parts.filter (fun c =>
        c.node.children.isEmpty && c.node.row.grammar.category == .lex .VERB &&
          c.node.row.grammar.dependency.isNone && !c.node.row.grammar.adjunction)
        | throw .missingField
      let some obj := branch.role .obj | throw .missingField
      let (target,qualifiers) ← obj.qualifiedConditionObject
      let atHead := hit.id == head.id && [head.id,branch.id].contains source.id
      let atObject := hit.id == target.occurrence && source.id == branch.id
      unless atHead || atObject do throw .wrongSource
      let extra := parts.filter (fun part => part.id != head.id && part.id != obj.id)
      unless extra.isEmpty || (atObject && extra.length == 1 && extra.all (fun part =>
        part.id < head.id && part.node.children.isEmpty && part.node.row.grammar.category == .lex .DET &&
          part.node.row.input.isNone)) do throw .wrongSource
      let op ← head.objectId
      let role ← match qualifiers with
        | [] => pure (FactRole.relation person op target.identity)
        | _ => pure (FactRole.qualifiedCondition person ⟨head.id,some op⟩ target qualifiers)
      pure (role,if atObject then target.occurrence else head.id)
    | _ => throw .wrongSource
  return (input,⟨s.record.site,occurrence,event,role⟩)

private def Cursor.groupedConditionDemands (group : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (List (Lean.Name × FactKey T)) := do
  unless group.node.row.group.isSome do throw .wrongSource
  let some members := group.children | throw .invalidTree
  let eligible := fun part : Cursor s =>
    [.lex .ADJ,.lex .NOUN,.lex .VERB].contains part.node.row.grammar.category
  let selected ← match members with
    | [member] => do
      unless eligible member && !member.node.row.grammar.adjunction &&
          member.node.row.grammar.dependency.isNone do throw .wrongSource
      pure [member]
    | _ => do
      let some layout := Cursor.directLayout members eligible | throw .wrongSource
      unless layout.shared.isEmpty do throw .conflict
      layout.members.mapM fun index => do
        let some member := members[index]? | throw .invalidTree
        return member
  selected.mapM (fun branch => branch.circumstanceDemand event person)

/-- A circumstance adjunct carries its own explicitly grouped condition
under its nominal complement. A lexical conjunction alone is not enough.
An unhandled adjunct is not silently discarded. -/
private def Cursor.circumstanceDemands (scope : Cursor s) (event : T) (person : ObjectId) :
    Except Failure (List (Lean.Name × FactKey T)) := do
  let g := scope.node.row.grammar
  unless g.adjunction && g.category == .lex .ADP && g.dependency == some .advmod do throw .wrongSource
  let some (_,body) := scope.adposition .obl | throw .wrongSource
  let some parts := body.children | throw .invalidTree
  let [modifier] := parts.filter (·.node.row.grammar.adjunction) | throw .missingField
  let head ← body.nominalHead
  unless parts.map (·.id) == [modifier.id,head.id] do throw .wrongSource
  let some nested := modifier.children | throw .invalidTree
  let [group] := nested.filter (·.node.row.group.isSome) | throw .missingField
  unless nested.all (fun child => child.id == group.id ||
      (child.node.row.grammar.category == .lex .PART && child.node.children.isEmpty))
    do throw .wrongSource
  group.groupedConditionDemands event person

/-- Resolve the actual premise plan and exact observation keys from the same
selected ascription. Condition evaluation remains the common interpreter. -/
structure AscribedEligibility (T : Type) (Result : Type := FactStatus) where
  private mk ::
  plan : CompiledCondition Facts Result
  demands : List (Lean.Name × FactKey T)

private def AscribedAction.eligibilityUsing {name : Lean.Name} {Result : Type}
    (a : AscribedAction s)
    (compile : Hit s name → Except ConditionError (CompiledCondition Facts Result))
    (root : Hit s name) (event : T) (person : ObjectId) :
    Except Failure (AscribedEligibility T Result) := do
  let actual ← root.cursor.ascribedAction a.predicate
  unless actual.position.holder.id == a.position.holder.id &&
      actual.position.nominal.id == a.position.nominal.id do throw .wrongSource
  let some parts := root.cursor.children | throw .invalidTree
  let .ok plan := compile root | throw .wrongSource
  let some input := a.position.holder.node.row.input | throw .missingEvidence
  let key ← a.qualifiedHolder event person
  let groups ← (parts.filter (·.node.row.grammar.adjunction)).mapM
    (fun scope => scope.circumstanceDemands event person)
  let keys := (input,key) :: groups.flatten
  unless plan.inputs == keys.map Prod.fst do throw .missingEvidence
  return ⟨plan,keys⟩

def AscribedAction.eligibilityDemands {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) :
    Except Failure (AscribedEligibility T) :=
  a.eligibilityUsing interpret root event person

def AscribedEligibility.evaluate [DecidableEq T] (d : AscribedEligibility T)
    (force : FactStatus) (facts : Observations T) : FactStatus :=
  force.and ((bindConditionObservations d.plan d.demands).evaluate facts)

/-- The same actual grouped condition supplies the source observations and
prunes only resolved subgroups. The external rule force is not a source atom. -/
def AscribedAction.assessEligibility {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] : Except Failure ConditionAssessment := do
  let d ← a.eligibilityUsing interpretAssessment root event person
  let report := (bindConditionObservations d.plan d.demands).evaluate facts
  let status := force.and report.status
  return {report with status, pending := if status == .undetermined then report.pending else []}

/-- Return the selected ascribed position only when its actual conditional plan is established. -/
def AscribedAction.conclusion {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] :
    Except Failure (Except FactStatus (Position s)) := do
  let d ← a.eligibilityDemands root event person
  -- Eligibility's existing plan already includes declared exception scope.
  let rule : CnLaw.RulePair.Rule (Observations T) (Position s) FactStatus :=
    ⟨d.evaluate force,fun _ => .negated,a.position⟩
  return rule.conclusion facts

theorem AscribedAction.conclusion_status {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] (d : AscribedEligibility T)
    (h : a.eligibilityDemands root event person = .ok d) :
    (a.conclusion root event person force facts).map (fun answer => answer.toOption.isSome) =
      .ok (d.evaluate force facts == .established) := by
  unfold AscribedAction.conclusion
  rw [h]
  cases status : d.evaluate force facts <;>
    simp [RulePair.Rule.conclusion, RulePair.Rule.activeStatus, status, FactStatus.not, FactStatus.and] <;> rfl


/-- Shared holder and any recognized source circumstances, with no invented
actor or discarded adjunct. -/
def AscribedAction.holderEligibility {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] : Except Failure FactStatus := do
  let d ← a.eligibilityDemands root event person
  return d.evaluate force facts

/-- The ascribed holder's intransitive activity is observed independently
of eligibility; the actual person is supplied by the case. -/
def AscribedAction.intransitiveConduct (a : AscribedAction s) (event : T)
    (person : ObjectId) : Except Failure (FactKey T) := do
  unless a.subject.isNone && a.object.isNone && a.modifiers.isEmpty do throw .wrongSource
  return ⟨s.record.site,a.predicate.id,event,.performance person (← a.predicate.objectId) (.object person)⟩

private def Cursor.obliqueOccurrence (c : Cursor s) : Except Failure SourceObliqueOccurrence := do
  let g := c.node.row.grammar
  unless g.dependency == some .obl do throw .wrongSource
  let (prep,body) ← if g.adjunction then do
    let some (prep,body) := c.adposition .obl | throw .wrongSource
    pure (some prep.id,body)
  else pure (none,c)
  let members ← if let some group := body.projectedGroup then do
      unless group.modifiers.isEmpty do throw .missingEvidence
      group.members.mapM fun m => do (← m.nominalHead).objectOccurrence
    else pure [← (← body.nominalHead).objectOccurrence]
  unless !members.isEmpty do throw .missingEvidence
  return ⟨c.id,prep,members⟩

/-- Project one embedded clause with one reader for its actual nominal
arguments. Both the ordinary and qualified view share this construction. -/
private def EmbeddedPredication.sourceOccurrenceUsing (p : EmbeddedPredication s)
    (nominal : Cursor s → Except Failure (SourceObjectOccurrence × List SourceQualificationOccurrence)) :
    Except Failure (SourceClauseOccurrence × List SourceQualificationOccurrence × List SourceQualificationOccurrence) := do
  let subject ← p.subject.mapM nominal
  let object ← p.object.mapM nominal
  let source : SourceClauseOccurrence := ⟨p.clause.id,← p.predicate.predicateOccurrence,
    subject.map Prod.fst,object.map Prod.fst,← p.obliques.mapM Cursor.obliqueOccurrence⟩
  return (source,(subject.map Prod.snd).getD [],(object.map Prod.snd).getD [])

def EmbeddedPredication.sourceOccurrence (p : EmbeddedPredication s) :
    Except Failure SourceClauseOccurrence := do
  let (source,_,_) ← p.sourceOccurrenceUsing fun c => do
    return (← (← c.nominalHead).objectOccurrence,[])
  return source

/-- A qualified observation never silently reduces a coordinated nominal
argument to its first head. Retain both the actual head and its edges. -/
def EmbeddedPredication.qualifiedSourceOccurrence (p : EmbeddedPredication s) :
    Except Failure (SourceClauseOccurrence × List SourceQualificationOccurrence × List SourceQualificationOccurrence) :=
  p.sourceOccurrenceUsing Cursor.qualifiedConditionObject

/-- A conditional clause's accepted observations name its actual lexical
predicate and object. A missing/misattached object cannot be supplied by a
positive case observation or by a governing predicate's target. -/
def EmbeddedPredication.observationDemand (p : EmbeddedPredication s) (event : T) :
    Except Failure (FactKey T) := do
  let (clause,_,qualifications) ← p.qualifiedSourceOccurrence
  let some target := clause.object | throw .missingEvidence
  return ⟨s.record.site,p.predicate.id,event,.predicateObservation
    ⟨clause.subject,clause.predicate,target,qualifications,none⟩⟩

private def EmbeddedPredication.relativeQualification (p : EmbeddedPredication s) :
    Except Failure SourceRelativeQualification := do
  let mut nested := []
  for scope in p.modifiers do
    if p.obliques.any (·.id == scope.id) then continue
    for child in ← scope.clausalModifierPredications do
      unless child.modifiers.all (fun m => child.obliques.any (·.id == m.id)) do throw .missingEvidence
      nested := nested ++ [← child.sourceOccurrence]
  return ⟨← p.sourceOccurrence,nested⟩

/-- Read the actual local predicate's lexical manner modifiers once per
predication; these are separate from the nominal target qualifiers. -/
private def Predication.mannerOccurrences (frame : Predication s) :
    Except Failure (List SourceObjectOccurrence) := do
  let some host := frame.predicate.parent? | throw .wrongSource
  let some parts := host.children | throw .invalidTree
  (parts.filter fun c => c.node.row.grammar.dependency == some .advmod &&
      !c.node.row.grammar.adjunction).mapM fun c => do
    unless c.node.children.isEmpty && c.node.row.grammar.category == .lex .ADV do throw .wrongSource
    c.objectOccurrence

private def BoundTarget.participationUsing (target : BoundTarget s)
    (op : SourcePredicateOccurrence) (actors : List SourceObjectOccurrence) (event : T)
    (beneficiary : Option ObjectId) (manners : List SourceObjectOccurrence)
    (condition : Option (OwnedNominalCondition s) := none) : Except Failure (List (FactKey T)) := do
  if target.hasCollectiveNominalAttachment then throw .missingEvidence
  let patient ← target.head.objectOccurrence
  let mut qualifications := []
  let mut relative := []
  for attachment in target.nominalAttachments do
    if condition.any (fun verified => verified.owns target.head.id attachment.id) then continue
    if attachment.node.row.grammar.dependency == some .acl then
      for clause in ← attachment.relativePredications do
        relative := relative ++ [← clause.relativeQualification]
    else
      qualifications := qualifications ++ (← nominalQualificationEdges
        (attachment.id - attachment.node.start + 1) patient.occurrence attachment condition)
  let groups := if relative.isEmpty then [[]] else relative.map (fun q => [q])
  return groups.flatMap fun clause => actors.map fun actor => ⟨s.record.site,target.member.id,event,.participation {
    predicate := op, subject := actor, role := .grammaticalSubject,
    participant := actor, target := patient, nominalQualifications := qualifications, beneficiary, relative := clause, manner := manners }⟩

/-- One actual typed adpositional source observation, shared by ordinary
predicate observations and qualified statutory member reports. -/
private def Cursor.adjunctObservationKey (scope : Cursor s) (frame : SourcePredicationEvidence)
    (event : T) : Except Failure (FactKey T) := do
  let some (marker,nominal) := scope.adposition .obl | throw .wrongSource
  let some meaning := marker.binding.bind (·.meaning) | throw .missingEvidence
  unless meaning == .legalBasis .sourceRequired || meaning == .participantRole .agent do throw .wrongSource
  let (head,edges) ← nominal.qualifiedConditionObject
  let quantifiers ← (← nominal.nominalDependents (· == .det)).mapM fun q => do
    let some (.quantifier kind) := q.binding.bind (·.meaning) | throw .missingEvidence
    return (q.id,kind)
  let evidence : SourceAdjunctEvidence := ⟨scope.id,marker.id,meaning,head,edges,quantifiers⟩
  return ⟨s.record.site,scope.id,event,.adjunctObservation frame evidence⟩

/-- Source-bound target observations use the same member and scope
projection for strict and subjectless predications. Only actual typed
statutory or agent adjuncts enter this particular evidence interface. -/
def BoundTarget.observationDemands {Frame : Type} [TargetFrame s Frame]
    (target : BoundTarget s Frame) (event : T) :
    Except Failure (FactKey T × List (Nat × FactKey T)) := do
  if target.hasCollectiveNominalAttachment then throw .missingEvidence
  let subject ← (TargetFrame.subject (s := s) target.frame).mapM fun c => do
    (← c.nominalHead).objectOccurrence
  let op ← (TargetFrame.predicate (s := s) target.frame).predicateOccurrence
  let patient ← target.head.objectOccurrence
  let qualifications ← (target.nominalAttachments.mapM fun attachment => nominalQualificationEdges
    (attachment.id - attachment.node.start + 1) patient.occurrence attachment)
  let thematic : Option SourceThematicTargetOccurrence :=
    target.thematic.map (fun (scope,marker,role) => ⟨scope.id,marker.id,role⟩)
  let frame : SourcePredicationEvidence := ⟨subject,op,patient,qualifications.flatten,thematic⟩
  let scopes ← (target.modifiers.filter (fun scope =>
    !target.thematic.any (fun (attachment,_,_) => attachment.id == scope.id))).mapM fun scope => do
    return (scope.id,← scope.adjunctObservationKey frame event)
  unless (scopes.map Prod.fst).Nodup do throw .conflict
  return (⟨s.record.site,target.member.id,event,.predicateObservation frame⟩,scopes)

/-- Keep source-bound conduct independent of applicability, consistently
with participation reports. -/
def BoundTarget.observationReport {Frame : Type} [TargetFrame s Frame] [DecidableEq T]
    (target : BoundTarget s Frame) (event : T) (force : FactStatus) (facts : Observations T) :
    Except Failure ParticipationReport := do
  let (conduct,scopes) ← target.observationDemands event
  let scope := target.evaluate force (fun modifier _ _ =>
    ((scopes.lookup modifier.id).map (·.read facts)).getD .undetermined)
  return ⟨scope,conduct.read facts⟩

def BoundTarget.observationStatus {Frame : Type} [TargetFrame s Frame] [DecidableEq T]
    (target : BoundTarget s Frame) (event : T) (force : FactStatus) (facts : Observations T) :
    Except Failure FactStatus := do
  let report ← target.observationReport event force facts
  return report.applicability.and report.observed

/-- A party-restricted observation must have one actually selected
grammatical subject. Neither a subjectless clause nor a coordinated
subject may silently become a concrete actor. -/
def BoundTarget.actorObservationReport {Frame : Type} [TargetFrame s Frame] [DecidableEq T]
    (target : BoundTarget s Frame) (event : T) (force : FactStatus) (actor : ObjectId)
    (facts : Observations T) : Except Failure ParticipationReport := do
  let some subject := TargetFrame.subject (s := s) target.frame | throw .missingEvidence
  let (head,_) ← subject.nominalStructure
  let actual ← head.objectId
  target.observationReport event (force.and (.ofBool (actor == actual))) facts

/-- Observation demands for one selected target; all targets of a frame
can reuse the prepared predicate, actors and local manners. -/
def BoundTarget.participationDemands (target : BoundTarget s) (event : T)
    (beneficiary : Option ObjectId := none) : Except Failure (List (FactKey T)) := do
  let op ← target.frame.predicate.predicateOccurrence
  let actors ← (← target.frame.subjectMembers).mapM fun c => do (← c.nominalHead).objectOccurrence
  let manners ← target.frame.mannerOccurrences
  target.participationUsing op actors event beneficiary manners

/-- Read each actual distributed or local condition at its source. A
structural nominal qualifier is already represented by participation; an
unrecognized non-nominal modifier cannot supply an unconditional result. -/
def BoundTarget.conditionAssessment (target : BoundTarget s) (facts : Facts) :
    Except Failure ConditionAssessment := do
  let mut plans := []
  for modifier in target.modifiers do
    let .ok part := interpretAssessmentAt (s := s) modifier.id modifier.node modifier.located |
      throw .wrongSource
    match part with
    | some plan => plans := plans ++ [plan]
    | none =>
      unless target.nominalAttachments.any (·.id == modifier.id) do throw .missingEvidence
  if plans.isEmpty then return ⟨.established,[],[]⟩
  let .ok combined := CompiledCondition.ofChildren ConditionAssessment.group (some .all) plans |
    throw .wrongSource
  match combined with
  | none => return ⟨.established,[],[]⟩
  | some plan =>
    unless plan.inputs.eraseDups == plan.inputs do throw .conflict
    return plan.evaluate facts

/-- Each subject/target/relative branch has an independent observation.
A shared relative clause supplies its own subject; the host subject and
concrete beneficiary are not substituted into that clause. -/
def Predication.participationDemands (frame : Predication s) (event : T)
    (beneficiary : Option ObjectId := none) : Except Failure (List (FactKey T)) := do
  let op ← frame.predicate.predicateOccurrence
  let actors ← (← frame.subjectMembers).mapM fun c => do (← c.nominalHead).objectOccurrence
  let manners ← frame.mannerOccurrences
  unless frame.distributed.isEmpty do throw .missingEvidence
  return (← (← frame.targets).mapM (fun target => target.participationUsing op actors event beneficiary manners)).flatten

/-- Independent observations for one actual method and governing target.
All three keys are derived from the same source clause and selected actor. -/
structure InstrumentalPathwayDemand (T : Type) where
  private mk ::
  context : FactKey T
  method : FactKey T
  governing : FactKey T

def InstrumentalPathwayDemand.report [DecidableEq T] (d : InstrumentalPathwayDemand T)
    (scope : FactStatus) (actor : ObjectId) (facts : Observations T) : Option ParticipationReport := do
  let means ← d.method.qualifiedParticipationReport .established actor facts
  let host ← d.governing.qualifiedParticipationReport .established actor facts
  return ⟨FactStatus.all [scope,d.context.read facts,means.applicability,host.applicability],
    means.observed.and host.observed⟩

/-- Reuse the same predicate path, actual controlled actor, nominal
qualification edges and ordinary participation facts on both sides.
Observing an instrumental activity does not establish another host target. -/
def Predication.instrumentalPathways (frame : Predication s) (event : T) (actor : ObjectId) :
    Except Failure (List (InstrumentalPathwayDemand T)) := do
  let methods ← frame.instrumentalComplements
  let actors ← (← frame.subjectMembers).mapM fun member => do (← member.nominalHead).objectOccurrence
  let candidates := actors.filter (·.identity == actor)
  let some subject := candidates.head? | return []
  unless candidates.length == 1 do throw .conflict
  let governor ← frame.predicate.predicateOccurrence
  let governing ← frame.participationDemands event
  let governing := governing.filter fun k => match k.role with
    | .participation evidence => evidence.subject == subject
    | _ => false
  let mut paths := []
  for method in methods do
    let (target,nominalQualifications) ← method.object.qualifiedConditionObject
    let predicate ← method.predicate.predicateOccurrence
    let some scope := method.preposition.parent? | throw .invalidTree
    let context : FactKey T := ⟨s.record.site,scope.id,event,.instrumentalControl {
      governor,method := predicate,subject,attachment := scope.id,marker := method.preposition.id}⟩
    let performance : FactKey T := ⟨s.record.site,target.occurrence,event,.participation {
      predicate, subject, role := .grammaticalSubject, participant := subject, target,
      nominalQualifications, beneficiary := none}⟩
    paths := paths ++ [(context,performance)]
  return governing.flatMap fun host => paths.map fun (context,method) => ⟨context,method,host⟩


/-- A prepared source-bound statutory member report preserves its
independent legal basis and all actual nominal qualifications. -/
structure QualifiedProvisionMember (T : Type) where
  private mk ::
  participation : FactKey T
  basis : FactKey T

structure QualifiedProvisionMembers (T : Type) where
  private mk ::
  kind : NKind
  members : List (QualifiedProvisionMember T)

def QualifiedProvisionMembers.accepts [DecidableEq T] (p : QualifiedProvisionMembers T)
    (candidate : FactKey T) : Bool :=
  p.members.any (fun member => member.participation == candidate)

def QualifiedProvisionMembers.reports [DecidableEq T] (p : QualifiedProvisionMembers T)
    (force : FactStatus) (actor : ObjectId) (facts : Observations T) :
    Option (List (ObjectId × ParticipationReport)) :=
  p.members.mapM fun member => do
    let .participation evidence := member.participation.role | none
    let report ← member.participation.qualifiedParticipationReport
      (force.and (member.basis.read facts)) actor facts
    return (evidence.target.identity,report)

/-- This is a selected, unconditional statutory member scope. A marked
condition has its own plan and cannot silently become an independent norm. -/
def Predication.prepareQualifiedProvisionMembers (frame : Predication s) (event : T) :
    Except Failure (QualifiedProvisionMembers T) := do
  let some kind := frame.modality | throw .missingEvidence
  let some host := frame.predicate.parent? | throw .invalidTree
  let .ok localPlan := interpretAssessmentAt (s := s) host.id host.node host.located | throw .wrongSource
  let .ok shared := interpretAssessmentAt (s := s) frame.subject.id frame.subject.node frame.subject.located |
    throw .wrongSource
  unless localPlan.isNone && shared.isNone do throw .wrongSource
  let [scope] := frame.distributed | throw .missingEvidence
  let some (marker,_) := scope.adposition .obl | throw .wrongSource
  unless marker.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) do throw .wrongSource
  let targets ← frame.targets
  let mut members := []
  for target in targets do
    -- The basis is separately represented; the nominal qualifiers are
    -- retained in the same actual target projection, not adposition scopes.
    let keys ← target.participationDemands event
    for key in keys do
      let .participation evidence := key.role | throw .wrongSource
      let source : SourcePredicationEvidence := {
        subject := some evidence.subject, predicate := evidence.predicate,
        target := evidence.target, qualifications := evidence.nominalQualifications }
      let basis ← scope.adjunctObservationKey source event
      members := members ++ [⟨key,basis⟩]
  return ⟨kind,members⟩


/-- The qualification of the concrete beneficiary is a separate source
question from the conduct of any provider. Without an explicit body no
membership relation is manufactured. -/
inductive BeneficiaryScope (T : Type) where
  | classOnly (classification : FactKey T)
  | conditioned (assessment : AscribedEligibility T ConditionAssessment)

private def Cursor.beneficiaryScope (scope : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (BeneficiaryScope T × Option (OwnedNominalCondition s)) := do
  let head ← scope.nominalHead
  let .ok compiled := interpretAssessmentAt (s := s) scope.id scope.node scope.located |
    throw .wrongSource
  let some plan := compiled | do
    let some parts := scope.children | throw .invalidTree
    unless scope.id == head.id || parts.map (·.id) == [head.id] do throw .wrongSource
    return (.classOnly ⟨s.record.site,head.id,event,.state person (← head.objectId)⟩, none)
  let some parts := scope.children | throw .invalidTree
  let [modifier] := parts.filter (·.node.row.grammar.adjunction) | throw .missingField
  let [classPart] := parts.filter (fun c => !c.node.row.grammar.adjunction) | throw .conflict
  unless classPart.node.start ≤ head.id && head.id ≤ classPart.id do throw .wrongSource
  let some nested := modifier.children | throw .invalidTree
  let [group] := nested.filter (·.node.row.group.isSome) | throw .missingField
  unless nested.all (fun child => child.id == group.id ||
      (child.node.row.grammar.category == .lex .PART && child.node.children.isEmpty))
    do throw .wrongSource
  let alternatives ← group.groupedConditionDemands event person
  let classKey ← classPart.circumstanceDemand event person
  let keys := alternatives ++ [classKey]
  unless plan.inputs == keys.map Prod.fst do throw .missingEvidence
  return (.conditioned ⟨plan,keys⟩, some ⟨head,modifier⟩)

/-- The actual oblique recipient condition and independently sourced
qualified act remain separate. One matching recipient never establishes
all subject matter qualifications. -/
structure RecipientDemand (T : Type) where
  private mk ::
  eligibility : AscribedEligibility T ConditionAssessment
  performance : List (FactKey T)

def RecipientFrame.demands (r : RecipientFrame s) (event : T) (person : ObjectId) :
    Except Failure (RecipientDemand T) := do
  let .ok compiled := interpretAssessmentAt (s := s) r.recipients.id r.recipients.node r.recipients.located |
    throw .wrongSource
  let some plan := compiled | throw .missingEvidence
  let some group := r.recipients.coordination | throw .wrongSource
  unless group.modifiers.isEmpty && r.recipients.node.row.group.isSome do throw .wrongSource
  -- The selected condition compiler has already validated source order
  -- and unique inputs. A member may contribute its head and separately
  -- marked nominal qualifiers. Bind each actual input once to its member.
  let mut remaining ← plan.inputs.mapM fun input => do
    return (input,(← query s input).id)
  let mut keys := []
  for member in group.members do
    let memberInputs := remaining.takeWhile (fun (_,id) => member.node.start ≤ id && id ≤ member.id)
    unless !memberInputs.isEmpty do throw .missingEvidence
    remaining := remaining.drop memberInputs.length
    let (head,attachments) ← member.nominalStructure
    let category ← head.objectOccurrence
    let qualifiers ← attachments.mapM fun attachment =>
      nominalQualificationEdges (attachment.id - attachment.node.start + 1) head.id attachment
    let edges := qualifiers.flatten
    for (input,id) in memberInputs do
      let scope ← if id == head.id then pure edges else do
        let [edge] := edges.filter (·.member.occurrence == id) | throw .wrongSource
        pure [edge]
      keys := (input,(⟨s.record.site,id,event,.qualifiedMembership person category scope⟩ : FactKey T)) :: keys
  keys := keys.reverse
  unless remaining.isEmpty && plan.inputs == keys.map Prod.fst do throw .missingEvidence
  return ⟨⟨plan,keys⟩,← r.frame.participationDemands event (some person)⟩

/-- A recipient qualification is decided separately from the event's
other facets. The qualifier key contains the actual selected recipient
and predicate/target occurrences; an unrelated observation cannot answer it. -/
def RecipientDemand.qualificationReports [DecidableEq T] (d : RecipientDemand T)
    (scope : FactStatus) (actor : ObjectId) (facts : Observations T) :
    Option (List (ObjectId × FactStatus)) := do
  let eligible := ((bindConditionObservations d.eligibility.plan d.eligibility.demands).evaluate facts).status
  let groups ← d.performance.mapM fun key => do
    let .participation p := key.role | none
    let keys ← key.participationQualificationDemands
    keys.mapM fun k => do
      let .participationQualification q := k.role | none
      return (q.edge.member.identity,scope.and ((FactStatus.ofBool (p.subject.identity == actor)).and
        (eligible.and (k.read facts))))
  return groups.flatten

/-- A direct recipient and a sole actual possessive owner are different
source scopes. Other dependent relations cannot substitute for the owner. -/
private def BoundTarget.beneficiarySource (target : BoundTarget s) :
    Except Failure (Cursor s) := do
  let owners := target.nominalAttachments.filter fun c =>
    c.node.row.grammar.dependency == some .nmod && c.node.row.grammar.adjunction
  match owners with
  | [] => return target.member
  | [owner] => possessiveContent owner
  | _ => throw .conflict

def BeneficiaryScope.evaluate [DecidableEq T] (scope : BeneficiaryScope T)
    (force : FactStatus) (facts : Observations T) : FactStatus :=
  match scope with
  | .classOnly key => force.and (key.read facts)
  | .conditioned plan => force.and ((bindConditionObservations plan.plan plan.demands).evaluate facts).status

def BeneficiaryScope.assessment [DecidableEq T] (scope : BeneficiaryScope T)
    (force : FactStatus) (facts : Observations T) : Option ConditionAssessment := do
  let .conditioned plan := scope | none
  let report := (bindConditionObservations plan.plan plan.demands).evaluate facts
  let status := force.and report.status
  return {report with status, pending := if status == .undetermined then report.pending else []}

structure BeneficiaryParticipation (T : Type) where
  private mk ::
  source : SourceObjectOccurrence
  eligibility : BeneficiaryScope T
  performance : List (FactKey T)

/-- A shared nominal owner is one actual source premise, compiled once per
query; each target and provider still has its own actual performance key. -/
def Predication.beneficiaryDemands (frame : Predication s) (event : T) (person : ObjectId) :
    Except Failure (List (BeneficiaryParticipation T)) := do
  let op ← frame.predicate.predicateOccurrence
  let actors ← (← frame.subjectMembers).mapM fun c => do (← c.nominalHead).objectOccurrence
  let manners ← frame.mannerOccurrences
  unless frame.distributed.isEmpty do throw .missingEvidence
  let mut scopes : List (Nat × (BeneficiaryScope T × Option (OwnedNominalCondition s))) := []
  let mut results := []
  for target in ← frame.targets do
    let source ← target.beneficiarySource
    let prepared ← match scopes.lookup source.id with
      | some scope => pure scope
      | none => source.beneficiaryScope event person
    if (scopes.lookup source.id).isNone then
      scopes := (source.id,prepared) :: scopes
    let (eligibility,condition) := prepared
    results := results ++ [⟨← (← source.nominalHead).objectOccurrence, eligibility,
      ← target.participationUsing op actors event (some person) manners condition⟩]
  return results

/-- A direct observation of a complete legal premise may be refined into
independent source-bound observations. Refinements are read only when
supplied; conflicting direct and detailed evidence stays undetermined. -/
structure PurposePremise (T : Type) where
  private mk ::
  input : Lean.Name
  direct : FactKey T
  refinements : List (FactKey T)
  detail : Option (Observations T → FactStatus)

def PurposePremise.read [DecidableEq T] (p : PurposePremise T) (facts : Observations T) : FactStatus :=
  match p.detail with
  | none => p.direct.read facts
  | some evaluate => refineObservation p.direct p.refinements evaluate facts

/-- The common condition compiler owns applicability. Each actual matrix
measure retains independent performance evidence of this issuer, provider,
item, event and selected source. -/
structure PurposeDemand (T : Type) where
  private mk ::
  issuer : ObjectId
  plan : CompiledCondition Facts ConditionAssessment
  premises : List (PurposePremise T)
  measures : List (ObjectId × FactKey T)

private def PurposeDemand.facts [DecidableEq T] (p : PurposeDemand T) (observations : Observations T) : Facts :=
  fun input => ((p.premises.find? (·.input == input)).map (·.read observations)).getD .undetermined

def PurposeDemand.assessment [DecidableEq T] (p : PurposeDemand T) (scope : FactStatus)
    (observations : Observations T) : ConditionAssessment :=
  let result := p.plan.evaluate (p.facts observations)
  let status := scope.and result.status
  { result with status, pending := if status == .undetermined then result.pending else [] }

def PurposeDemand.applicability [DecidableEq T] (p : PurposeDemand T) (authority : ObjectId)
    (scope : FactStatus) (observations : Observations T) : List (NKind × ObjectId × FactStatus) :=
  if authority != p.issuer then [] else
    let applicable := (p.assessment scope observations).status
    p.measures.map (fun (action,_) => (.purpose,action,applicable))

def PurposeDemand.performance [DecidableEq T] (p : PurposeDemand T) (authority : ObjectId)
    (scope : FactStatus) (observations : Observations T) : List (NKind × ObjectId × FactStatus) :=
  if authority != p.issuer then [] else
    let applicable := (p.assessment scope observations).status
    p.measures.map (fun (action,key) => (.purpose,action,applicable.and (key.read observations)))

/-- An explicit existential branch group under a nominal category, with
a sole owner, licenses membership evidence for each actual branch. No
ordinary lexical compound is inferred to be a class union. -/
private def Cursor.providerPremise (member : Cursor s) [DecidableEq T] (event : T) (provider : ObjectId) :
    Except Failure (PurposePremise T) := do
  let some input := member.node.row.input | throw .missingEvidence
  let hit ← query s input
  let (head,attachments) ← member.nominalStructure
  unless hit.id == head.id do throw .wrongSource
  let category ← head.objectOccurrence
  let qualifiers ← attachments.mapM fun attachment =>
    nominalQualificationEdges (attachment.id - attachment.node.start + 1) head.id attachment
  let direct : FactKey T := ⟨s.record.site,head.id,event,.qualifiedMembership provider category qualifiers.flatten⟩
  let branches := attachments.filter (fun a => (a.binding.bind (·.meaning)) == some (.quantifier .existential))
  match branches with
  | [] => return ⟨input,direct,[],none⟩
  | [branch] => do
    unless branch.node.row.grammar.dependency == some .compound do throw .wrongSource
    let [owner] := attachments.filter (fun a => a.node.row.grammar.dependency == some .nmod) |
      throw .missingField
    unless attachments.length == 2 do throw .wrongSource
    let ownerId ← (← owner.nominalHead).objectId
    let some group := branch.projectedGroup | throw .wrongSource
    unless group.modifiers.isEmpty do throw .missingEvidence
    let keys ← group.members.mapM fun m => do
      let (head,localAttachments) ← m.nominalStructure
      unless localAttachments.isEmpty do throw .wrongSource
      return (⟨s.record.site,head.id,event,.membership provider ownerId (← head.objectId)⟩ : FactKey T)
    return ⟨input,direct,keys,some (fun facts => FactStatus.any (keys.map (·.read facts)))⟩
  | _ => throw .conflict

/-- Read the single actual purpose predicate's own condition: statutory
applicability or occurrence of the qualified activity. The latter may
have an explicitly existential use group, not an arbitrary disjunction. -/
private def PurposeFrame.conductPremise (p : PurposeFrame s) [DecidableEq T] (event : T)
    (provider item : ObjectId) : Except Failure (PurposePremise T) := do
  let some host := p.content.predicate.parent? | throw .wrongSource
  let some input := host.node.row.input | throw .missingEvidence
  let hit ← query s input
  let some target := p.content.object | throw .missingField
  let (head,attachments) ← target.nominalStructure
  let category ← head.objectId
  let op ← p.content.predicate.objectId
  match p.content.modifiers with
  | [scope] => do
    let source ← scope.statutorySource
    let sourceHead ← source.occurrence.nominalHead
    -- This statutory activity names the source category, not an arbitrary
    -- case asset. A concrete asset needs its own typed category evidence.
    unless hit.id == sourceHead.id && item == category do throw .wrongSource
    return ⟨input,⟨s.record.site,sourceHead.id,event,.applicability source.law source.provision op provider category⟩,[],none⟩
  | [] => do
    unless hit.id == p.content.predicate.id do throw .wrongSource
    let direct : FactKey T := ⟨s.record.site,hit.id,event,.qualifiedRelation provider op category item⟩
    let uses := attachments.filter (fun a => (a.binding.bind (·.meaning)) == some (.quantifier .existential))
    match uses with
    | [] => if attachments.isEmpty then return ⟨input,direct,[],none⟩ else throw .missingEvidence
    | [use] => do
      unless use.node.row.grammar.dependency == some .compound && attachments.length == 1 do throw .wrongSource
      let some group := use.projectedGroup | throw .wrongSource
      unless group.modifiers.isEmpty do throw .missingEvidence
      let keys ← group.members.mapM fun m => do
        let (head,localAttachments) ← m.nominalStructure
        unless localAttachments.isEmpty do throw .wrongSource
        return (⟨s.record.site,head.id,event,.association item category (← head.objectId)⟩ : FactKey T)
      let occurrence : FactKey T := ⟨s.record.site,hit.id,event,.relation provider op item⟩
      return ⟨input,direct,occurrence :: keys,
        some (fun facts => (occurrence.read facts).and (FactStatus.any (keys.map (·.read facts))))⟩
    | _ => throw .conflict
  | _ => throw .wrongSource

/-- Read one selected ccomp and its exact premise list once. A provider
condition and an activity condition cannot borrow one another's fact,
even when they refer to the same underlying object identity. -/
def PurposeFrame.demands (p : PurposeFrame s) [DecidableEq T] (event : T)
    (provider item : ObjectId) : Except Failure (PurposeDemand T) := do
  let some subject := p.content.subject | throw .missingField
  unless subject.node.row.group.isSome do throw .wrongSource
  let some group := subject.coordination | throw .wrongSource
  unless group.modifiers.isEmpty do throw .missingEvidence
  let providers ← group.members.mapM (fun member => member.providerPremise event provider)
  let conduct ← p.conductPremise event provider item
  let .ok compiled := interpretAssessmentAt (s := s) p.clause.id p.clause.node p.clause.located |
    throw .wrongSource
  let some plan := compiled | throw .missingEvidence
  let premises := providers ++ [conduct]
  unless plan.inputs == premises.map (·.input) do throw .wrongSource
  let issuer ← (← p.issuer.nominalHead).objectId
  let measures ← p.governors.mapM fun action => do
    let id ← action.objectId
    return (id,(⟨s.record.site,action.id,event,.qualifiedRelation issuer id provider item⟩ : FactKey T))
  return ⟨issuer,plan,premises,measures⟩

/-- A single actual thematic participant group belongs to the ascribed
predicate; each member keeps its own source occurrence and qualified object. -/
def AscribedAction.participantConduct (a : AscribedAction s) (event : T)
    (person : ObjectId) (role : ArgumentStructure.ThetaRole) :
    Except Failure (List (FactKey T)) := do
  unless a.subject.isNone do throw .wrongSource
  let some obj := a.object | throw .missingField
  let [scope] := a.modifiers | throw .missingEvidence
  let g := scope.node.row.grammar
  unless g.adjunction && g.category == .lex .ADP && g.dependency == some .advmod do throw .wrongSource
  let some (prep,body) := scope.adposition .obl | throw .wrongSource
  unless prep.binding.bind (·.meaning) == some (.participantRole role) do throw .wrongSource
  let (head,attachments) ← obj.nominalStructure
  let target ← head.objectOccurrence
  let qualifications ← attachments.mapM fun attachment =>
    nominalQualificationEdges (attachment.id - attachment.node.start + 1) head.id attachment
  let predicate ← a.predicate.predicateOccurrence
  let subject ← (← a.position.holder.nominalHead).objectOccurrence
  let some group := body.projectedGroup | throw .missingEvidence
  unless group.modifiers.isEmpty do throw .missingEvidence
  group.members.mapM fun member => do
    let participant ← (← member.nominalHead).objectOccurrence
    return ⟨s.record.site,member.id,event,.participation {
      predicate, subject, role := .thematic role, participant, target, nominalQualifications := qualifications.flatten, beneficiary := some person }⟩

/-- Keep the independently sourced applicability and performance even
when the rule does not apply. -/
structure AscribedStatutoryReport where
  eligible : FactStatus
  authority : FactStatus
  applicability : FactStatus
  performance : FactStatus
  fulfilled : FactStatus
  deriving BEq

def AscribedStatutoryConduct.evaluate [DecidableEq T] (d : AscribedStatutoryConduct T)
    (eligible : FactStatus) (facts : Observations T) : AscribedStatutoryReport :=
  let authority := d.authority.read facts
  let application := d.applicability.read facts
  let performed := d.performance.read facts
  let result := Observation.fulfillment eligible (authority.and application) performed
  ⟨eligible,authority,application,performed,result.2.2⟩
/-- No positive performance observation can establish an unproved legal
basis, applicability, or eligibility. -/
theorem AscribedStatutoryConduct.fulfilled_iff [DecidableEq T] (d : AscribedStatutoryConduct T)
    (eligible : FactStatus) (facts : Observations T) :
    (d.evaluate eligible facts).fulfilled = .established ↔
      eligible = .established ∧ d.authority.read facts = .established ∧
        d.applicability.read facts = .established ∧ d.performance.read facts = .established := by
  simp [evaluate, Observation.fulfillment, FactStatus.and_eq_established_iff, and_assoc]
end CnLaw.Syntax.Static
