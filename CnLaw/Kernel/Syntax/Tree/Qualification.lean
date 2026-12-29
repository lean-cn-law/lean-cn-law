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
def AscribedAction.qualifiedHolder (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let holder := a.position.holder
  let some input := holder.node.row.input | throw .missingEvidence
  let head ← holder.nominalHead
  unless (← query s input).id == head.id do throw .wrongSource
  let some category := head.identity | throw .missingEvidence
  let some owner ← holder.nominalOwner | throw .missingEvidence
  return ⟨s.record.site,holder.id,event,.membership person owner category⟩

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

def Cursor.objectOccurrence (c : Cursor s) : Except Failure SourceObjectOccurrence := do
  return ⟨c.id,← c.objectId⟩

/-- An actual typed state of the supplied person, not a relation of the person
to itself. A branch with a real object uses the ordinary relation keys. -/
private def Cursor.directQualifiedObject (obj : Cursor s) :
    Except Failure (SourceObjectOccurrence × List SourceObjectOccurrence) := do
  let head ← obj.nominalHead
  let some parts := obj.children | throw .invalidTree
  if parts.isEmpty then return (← obj.objectOccurrence,[])
  let modifiers := parts.filter (·.id != head.id)
  unless head.node.children.isEmpty && parts.any (·.id == head.id) &&
      modifiers.all (fun m => m.node.children.isEmpty &&
        [some UD.DepRel.nmod,some .amod,some .compound].contains m.node.row.grammar.dependency)
    do throw .wrongSource
  return (← head.objectOccurrence, ← modifiers.mapM Cursor.objectOccurrence)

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
      let (target,qualifiers) ← obj.directQualifiedObject
      let atHead := hit.id == head.id && source.id == head.id
      let atObject := hit.id == target.occurrence && source.id == branch.id
      unless atHead || atObject do throw .wrongSource
      let extra := parts.filter (fun part => part.id != head.id && part.id != obj.id)
      unless extra.isEmpty || (atObject && extra.length == 1 && extra.all (fun part =>
        part.id < head.id && part.node.children.isEmpty && part.node.row.grammar.category == .lex .DET &&
          part.node.row.input.isNone)) do throw .wrongSource
      let op ← head.objectId
      let role ← match qualifiers with
        | [] => pure (FactRole.relation person op target.identity)
        | [q] => pure (FactRole.qualifiedRelation person op q.identity target.identity)
        | _ => throw .conflict
      pure (role,if atObject then target.occurrence else head.id)
    | _ => throw .wrongSource
  return (input,⟨s.record.site,occurrence,event,role⟩)

private def Cursor.groupedConditionDemands (group : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (List (Lean.Name × FactKey T)) := do
  unless group.node.row.group.isSome do throw .wrongSource
  let some members := group.children | throw .invalidTree
  let some layout := Cursor.directLayout members (fun part =>
    [.lex .ADJ,.lex .NOUN,.lex .VERB].contains part.node.row.grammar.category) | throw .wrongSource
  unless layout.shared.isEmpty do throw .conflict
  let selected ← layout.members.mapM fun index => do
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

private def EmbeddedPredication.sourceOccurrence (p : EmbeddedPredication s) :
    Except Failure SourceClauseOccurrence := do
  return ⟨p.clause.id,← p.predicate.predicateOccurrence,
    ← p.subject.mapM (fun c => do (← c.nominalHead).objectOccurrence),
    ← p.object.mapM (fun c => do (← c.nominalHead).objectOccurrence),
    ← p.obliques.mapM Cursor.obliqueOccurrence⟩

private def EmbeddedPredication.relativeQualification (p : EmbeddedPredication s) :
    Except Failure SourceRelativeQualification := do
  let mut nested := []
  for scope in p.modifiers do
    if p.obliques.any (·.id == scope.id) then continue
    for child in ← scope.clausalModifierPredications do
      unless child.modifiers.all (fun m => child.obliques.any (·.id == m.id)) do throw .missingEvidence
      nested := nested ++ [← child.sourceOccurrence]
  return ⟨← p.sourceOccurrence,nested⟩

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
