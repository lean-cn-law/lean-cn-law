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
    let ref ← (← m.nominalHead).objectReference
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

/-- Ask the existing within-scope observation about an externally
identified candidate domain at the actual source restriction. A source
with no identified boundary supplies no conclusion by itself. The
question is bound to the actual predicate, subject and oblique, not a
caller-supplied source identity or any nearby predicate. -/
def PredicateContent.unspecifiedDomainDemand (frame : PredicateContent s)
    (candidate : ObjectId) (event : T) : Except Failure (FactKey T) := do
  unless !candidate.key.trimAscii.isEmpty do throw .missingEvidence
  let some subject := frame.subject | throw .missingField
  let (head,qualifications) ← subject.nominalStructure
  unless qualifications.isEmpty && subject.projectedGroup.isNone do throw .wrongSource
  let member ← head.objectId
  let action ← frame.predicate.actionIdentity
  let mut restrictedSources : List (Cursor s × Cursor s) := []
  for attachment in frame.obliques do
    let g := attachment.node.row.grammar
    unless g.dependency == some .obl do throw .wrongSource
    let body ← if g.adjunction then do
      let some (_,body) := attachment.adposition .obl | throw .wrongSource
      pure body
    else pure attachment
    if body.operation.toOption == some .unspecifiedDomain then
      let label := body.node.row.grammar
      unless body.node.children.isEmpty && !label.adjunction &&
          label.category == .lex .NOUN && label.dependency == some .obl do throw .wrongSource
      let [payload] ← body.semanticPayloads | throw .conflict
      unless payload.identity.isNone && payload.referent.isNone &&
        payload.meaning == some (.operation .unspecifiedDomain) do throw .wrongSource
      restrictedSources := (attachment,body) :: restrictedSources
  let [(attachment,domain)] := restrictedSources | throw (if restrictedSources.isEmpty then .missingEvidence else .conflict)
  let source : ScopeOccurrence := ⟨frame.predicate.id,head.id,attachment.id,domain.id⟩
  return ⟨s.record.site,domain.id,event,.withinScope candidate action member (some source)⟩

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
    ⟨site,basis.occurrence.id,event,.applicability basis.law (basis.provision.map .named) operation holder item⟩,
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
  sourcePlan : SourceConditionPlan
  inputs : List (ConductInput s)

def ConductCase.condition (c : ConductCase s) := c.sourcePlan.plan

omit [DecidableEq E] in
/-- Reuse the native condition plan. All action branches must agree on
the participants and the exact modal occurrence. A different independent
clause or an unrelated observation cannot enter the same case. -/
def Hit.conductCase {name : Lean.Name} (hit : Hit s name) : Except Failure (ConductCase s) := do
  let .ok located := hit.conditionPlan | throw .invalidTree
  let plan := located.plan
  let mut common : Option (Predication s) := none
  let inputs ← located.inputs.mapM fun input => do
    let field := input.name
    let c := input.binding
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
  let source ← located.certify (inputs.map (·.occurrence))
  return ⟨source,inputs⟩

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
    match c.sourcePlan.bind keys with
    | .ok plan => plan.evaluate facts
    | .error _ => .undetermined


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
  sourcePlan : SourceConditionPlan

def Procedure.plan (p : Procedure s) := p.sourcePlan.plan

/-- The checked syntactic endpoints of a conditional normative procedure.
Proof clients may retain this selected-source geometry and separately prove
its actual operand/role resolution. It is not itself a legal procedure. -/
structure ProcedureGeometry (s : Selected db key) where
  private mk ::
  subject : Cursor s
  condition : Cursor s
  act : Cursor s
  kind : NKind

/-- Check the source root, condition and unique normative focus before any
actor or action reference is resolved. This is also the first stage of
the ordinary procedure reader, not a duplicate structural query. -/
def Hit.procedureGeometry {name : Lean.Name} (root : Hit s name) :
    Except Failure (ProcedureGeometry s) := do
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
  return ⟨subject,condition,act,kind⟩

/-- The original selected procedure reader succeeds on exactly the
given cursor geometry. All positions, finite role filters and the actual
normative modality must be checked on the same selected source. -/
theorem Hit.procedureGeometry_fromCursorCoordinates {name : Lean.Name} (root : Hit s name)
    (sourceRoot body subject condition focus act : Cursor s)
    (parts branches words : List (Cursor s)) (kind : NKind)
    (rootEq : root.cursor = sourceRoot)
    (rootChildren : sourceRoot.node.children = parts.map (·.id))
    (bodyChildren : body.node.children = branches.map (·.id))
    (focusChildren : focus.node.children = words.map (·.id))
    (rootCategory : sourceRoot.node.row.grammar.category = .S)
    (subjectIds : (parts.filter (·.node.row.grammar.dependency == some .nsubj)).map (·.id) = [subject.id])
    (bodyIds : (parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
      p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction)).map (·.id) = [body.id])
    (branchIds : (branches.filter (·.node.row.grammar.category != .lex .PUNCT)).map (·.id) =
      [condition.id,focus.id])
    (scope : (condition.node.row.grammar.link == some .conditional &&
      condition.node.row.grammar.category == .S && focus.node.row.grammar.category == .lex .VERB &&
      !focus.node.row.grammar.adjunction && focus.node.row.grammar.dependency.isNone) = true)
    (actionIds : (words.filter (·.node.row.grammar.category == .lex .VERB)).map (·.id) = [act.id])
    (valid : (act.node.children.isEmpty && act.node.row.grammar.dependency.isNone) = true)
    (modal : focus.modality = some kind) (operator : focus.normativeOperator = true) :
    ∃ geometry, root.procedureGeometry = .ok geometry ∧
      geometry.condition = condition ∧ geometry.act = act := by
  have children : root.cursor.children = some parts := by
    rw [rootEq]; exact sourceRoot.children_fromExact parts rootChildren
  have category : root.node.row.grammar.category = .S := by
    change root.cursor.node.row.grammar.category = .S
    rw [rootEq]; exact rootCategory
  have subjects := Cursor.lists_eq_of_ids (right := [subject]) subjectIds
  have bodies := Cursor.lists_eq_of_ids (right := [body]) bodyIds
  have actualBranches := Cursor.lists_eq_of_ids (right := [condition,focus]) branchIds
  have actions := Cursor.lists_eq_of_ids (right := [act]) actionIds
  have ownSubject : root.cursor.role .nsubj = some subject := by
    simp [Cursor.role,children,subjects,bind,Option.bind]
  have nested := body.children_fromExact branches bodyChildren
  have focusParts := focus.children_fromExact words focusChildren
  refine ⟨⟨subject,condition,act,kind⟩,?_,rfl,rfl⟩
  simp [Hit.procedureGeometry,category,ownSubject,children,bodies,nested,actualBranches,
    scope,modal,operator,focusParts,actions,valid,bind,Except.bind] <;> rfl

/-- One actual procedure operand and its own source actor. Each step
retains its exact predicate occurrence and typed reference. -/
def ProcedureGeometry.readStep (g : ProcedureGeometry s)
    (input : ConditionInput s) : Except Failure (ProcedureStep s) := do
  let predicate := input.binding
  unless includes g.condition predicate && includes g.condition input.owner do throw .wrongSource
  let actor ← predicate.conditionSubject
  unless includes g.condition actor do throw .wrongSource
  let who ← actor.objectReference
  return ProcedureStep.mk input.name predicate (← predicate.objectId) who

/-- Exact local success of a source operand. Both occurrence containment
and the actual model callbacks are required; no substitute role is admitted. -/
theorem ProcedureGeometry.readStep_fromChecks (g : ProcedureGeometry s)
    (input : ConditionInput s) (actor : Cursor s) (who : ObjectRef) (action : ObjectId)
    (inside : (includes g.condition input.binding && includes g.condition input.owner) = true)
    (subject : input.binding.conditionSubject = .ok actor)
    (actorInside : includes g.condition actor = true)
    (resolved : actor.objectReference = .ok who)
    (predicate : input.binding.objectId = .ok action) :
    g.readStep input = .ok (ProcedureStep.mk input.name input.binding action who) := by
  simp [ProcedureGeometry.readStep,inside,subject,actorInside,resolved,predicate,bind,Except.bind] <;> rfl

/-- Public proof boundary for the original containment and typed role
checks. The numeric bounds must come from the same selected cursors;
they do not classify any external actor or legal observation. -/
theorem ProcedureGeometry.readStep_fromBounds (g : ProcedureGeometry s)
    (input : ConditionInput s) (actor : Cursor s) (who : ObjectRef) (action : ObjectId)
    (bindingStart : g.condition.node.start ≤ input.binding.id)
    (bindingEnd : input.binding.id < g.condition.id)
    (ownerStart : g.condition.node.start ≤ input.owner.id)
    (ownerEnd : input.owner.id < g.condition.id)
    (actorStart : g.condition.node.start ≤ actor.id)
    (actorEnd : actor.id < g.condition.id)
    (subject : input.binding.conditionSubject = .ok actor)
    (resolved : actor.objectReference = .ok who)
    (predicate : input.binding.objectId = .ok action) :
    g.readStep input = .ok (ProcedureStep.mk input.name input.binding action who) := by
  have inside : (includes g.condition input.binding && includes g.condition input.owner) = true := by
    simp [includes,bindingStart,bindingEnd,ownerStart,ownerEnd]
  have actorInside : includes g.condition actor = true := by
    simp [includes,actorStart,actorEnd]
  exact g.readStep_fromChecks input actor who action inside subject actorInside resolved predicate

/-- A successful original operand read retains its exact source name
and predicate occurrence, independently of the resolved actor/action. -/
theorem ProcedureGeometry.readStep_source (g : ProcedureGeometry s)
    (input : ConditionInput s) (step : ProcedureStep s)
    (built : g.readStep input = .ok step) :
    (step.input,step.predicate) = (input.name,input.binding) := by
  unfold ProcedureGeometry.readStep at built
  by_cases inside : (includes g.condition input.binding && includes g.condition input.owner) = true
  · cases subject : input.binding.conditionSubject with
    | error issue => simp [inside,subject,bind,Except.bind] at built
    | ok actor =>
      by_cases contained : includes g.condition actor = true
      · cases reference : actor.objectReference with
        | error issue => simp [inside,subject,contained,reference,bind,Except.bind] at built
        | ok who =>
          cases action : input.binding.objectId with
          | error issue => simp [inside,subject,contained,reference,action,bind,Except.bind] at built
          | ok act =>
            simp [inside,subject,contained,reference,action,bind,Except.bind] at built
            cases built
            rfl
      · simp [inside,subject,contained,bind,Except.bind] at built
  · simp [inside,bind,Except.bind] at built

/-- Resolve the actual ordered operand occurrences and their actor/action
references within the checked geometry. A successful geometry alone never
authorizes a procedure; all source conditions and bindings are still checked. -/
def ProcedureGeometry.readSteps (g : ProcedureGeometry s)
    (located : LocatedConditionPlan s) : Except Failure (List (ProcedureStep s)) := do
  let plan := located.plan
  if plan.inputs.isEmpty then throw .missingEvidence
  let steps ← located.inputs.mapM g.readStep
  unless plan.inputs == steps.map (·.input) && (steps.map (·.predicate.id)).Nodup do throw .conflict
  return steps

/-- Compose local step reads using the original ordered input roster
and uniqueness checks; no operand is dropped or replaced by a truth value. -/
theorem ProcedureGeometry.readSteps_fromChecks (g : ProcedureGeometry s)
    (located : LocatedConditionPlan s) (steps : List (ProcedureStep s))
    (nonempty : located.plan.inputs.isEmpty = false)
    (reads : located.inputs.mapM g.readStep = .ok steps)
    (ordered : (located.plan.inputs == steps.map (·.input)) = true)
    (unique : (steps.map (·.predicate.id)).Nodup) :
    g.readSteps located = .ok steps := by
  simp [ProcedureGeometry.readSteps,nonempty,reads,ordered,unique,bind,Except.bind] <;> rfl

private def ProcedureGeometry.fromPlan (g : ProcedureGeometry s)
    (located : LocatedConditionPlan s) : Except Failure (Procedure s) := do
  let steps ← g.readSteps located
  let source ← located.certify (steps.map (·.predicate))
  return ⟨g.subject,g.act,g.kind,← g.act.objectId,steps,source⟩

private theorem ProcedureGeometry.fromPlan_plan (g : ProcedureGeometry s)
    (located : LocatedConditionPlan s) (p : Procedure s)
    (built : g.fromPlan located = .ok p) : p.plan = located.plan := by
  unfold ProcedureGeometry.fromPlan at built
  cases needed : g.readSteps located with
  | error issue => simp [needed, bind, Except.bind] at built
  | ok steps =>
    cases certified : located.certify (steps.map (·.predicate)) with
    | error issue => simp [needed, certified, bind, Except.bind] at built
    | ok source =>
      cases actual : g.act.objectId with
      | error issue => simp [needed, certified, actual, bind, Except.bind] at built
      | ok action =>
        simp [needed, certified, actual, bind, Except.bind] at built
        change Except.ok (⟨g.subject,g.act,g.kind,action,steps,source⟩ : Procedure s) =
          .ok p at built
        have same := Except.ok.inj built
        subst p
        exact located.certify_plan _ source certified

/-- A marked conditional precedes a single normative predicate. Read
only the plan's actual observations, preserving grouping and negation. -/
def Hit.procedure {name : Lean.Name} (root : Hit s name) : Except Failure (Procedure s) := do
  let geometry ← root.procedureGeometry
  let .ok located := root.conditionPlan | throw .wrongSource
  geometry.fromPlan located

/-- Exact success of each existing local procedure check composes to
the actual procedure. A source-selection witness alone cannot establish
the action, modality, condition operands or their actors. -/
theorem Hit.procedure_fromChecks {name : Lean.Name} (root : Hit s name)
    (g : ProcedureGeometry s) (located : LocatedConditionPlan s)
    (steps : List (ProcedureStep s)) (source : SourceConditionPlan) (action : ObjectId)
    (geometry : root.procedureGeometry = .ok g)
    (condition : root.conditionPlan = .ok located)
    (needed : g.readSteps located = .ok steps)
    (certified : located.certify (steps.map (·.predicate)) = .ok source)
    (actual : g.act.objectId = .ok action) :
    ∃ p, root.procedure = .ok p ∧ p.plan = located.plan := by
  refine ⟨⟨g.subject,g.act,g.kind,action,steps,source⟩,?_,?_⟩
  · simp [Hit.procedure,geometry,condition,ProcedureGeometry.fromPlan,needed,
      certified,actual,bind,Except.bind] <;> rfl
  · exact located.certify_plan _ source certified

/-- Compose one actual complete source-operand read without rebuilding
its selected condition or recomputing its anchor geometry. The original
readSteps, certify and procedure reader all remain authority. -/
theorem Hit.procedure_fromRoleReads {name : Lean.Name} (root : Hit s name)
    (geometry : ProcedureGeometry s) (located : LocatedConditionPlan s)
    (steps : List (ProcedureStep s)) (action : ObjectId)
    (geometryBuilt : root.procedureGeometry = .ok geometry)
    (conditionBuilt : root.conditionPlan = .ok located)
    (reads : located.inputs.mapM geometry.readStep = .ok steps)
    (names : located.plan.inputs = located.inputs.map (·.name))
    (nonempty : located.plan.inputs.isEmpty = false)
    (distinct : (located.inputs.map fun input => input.binding.id).Nodup)
    (actual : geometry.act.objectId = .ok action) :
    ∃ p, root.procedure = .ok p ∧ p.plan = located.plan := by
  have points := checkedMapM_mapped located.inputs geometry.readStep
    (fun step => (step.input,step.predicate)) (fun input => (input.name,input.binding))
    (geometry.readStep_source) steps reads
  have stepNames : steps.map (·.input) = located.inputs.map (·.name) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) points
  have stepAnchors : steps.map (·.predicate) = located.inputs.map (·.binding) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) points
  have ordered : (located.plan.inputs == steps.map (·.input)) = true := by
    rw [names,stepNames]
    simp
  have unique : (steps.map (·.predicate.id)).Nodup := by
    have ids := congrArg (List.map Cursor.id) stepAnchors
    simp only [List.map_map,Function.comp_def] at ids
    rw [ids]
    exact distinct
  have assembled := geometry.readSteps_fromChecks located steps nonempty reads ordered unique
  obtain ⟨certificate,certified,_,_⟩ := located.certify_bindings names distinct
  have actualCertificate : located.certify (steps.map (·.predicate)) = .ok certificate := by
    rw [stepAnchors]
    exact certified
  exact root.procedure_fromChecks geometry located steps certificate action
    geometryBuilt conditionBuilt assembled actualCertificate actual

/-- A successful procedure preserves the original selected source condition.
This projection is proof-only: no alternative procedure or legal judgment
is admitted, and a failed procedure cannot certify a source plan. -/
theorem Hit.procedure_plan_projection {name : Lean.Name} (root : Hit s name) (p : Procedure s)
    (built : root.procedure = .ok p) :
    (interpretLocated root).map Prod.fst = .ok p.plan := by
  unfold Hit.procedure at built
  cases geometry : root.procedureGeometry with
  | error issue => simp [geometry, bind, Except.bind] at built
  | ok g =>
    cases found : root.conditionPlan with
    | error issue => simp [geometry, found, bind, Except.bind] at built
    | ok located =>
      have assembled : g.fromPlan located = .ok p := by
        simpa only [geometry, found, bind, Except.bind] using built
      rw [g.fromPlan_plan located p assembled]
      exact root.conditionPlan_projection located found

namespace Procedure

omit [DecidableEq E] in
def demands (p : Procedure s) (event : T) (person : ObjectId) : List (Lean.Name × FactKey T) :=
  p.steps.map fun step => (step.input,⟨s.record.site,step.predicate.id,event,
    .performance person step.action step.actor⟩)

omit [DecidableEq E] in
def rule (p : Procedure s) [DecidableEq T] (event : T) (person : ObjectId)
    (scope eligible occurrence : FactStatus) :
    Except Failure (RulePair.Rule (Observations T) (NKind × ObjectId) FactStatus) := do
  let keys := p.demands event person
  let bound ← p.sourcePlan.bind keys
  return bound.toRule (p.kind,p.action) (fun _ => [scope,eligible,occurrence])

omit [DecidableEq E] in
/-- The occurrence is an independent premise, even when all procedural
steps are known. No completed procedure by itself supplies a permission. -/
theorem active (p : Procedure s) [DecidableEq T] (event : T) (person : ObjectId)
    (scope eligible occurrence : FactStatus) (facts : Observations T)
    (bound : CompiledCondition (Observations T))
    (checked : p.sourcePlan.bind (p.demands event person) = .ok bound)
    (rule : RulePair.Rule (Observations T) (NKind × ObjectId) FactStatus)
    (built : p.rule event person scope eligible occurrence = .ok rule) :
    rule.activeStatus facts =
      scope.and (eligible.and (occurrence.and (p.plan.evaluate fun field =>
        (((p.demands event person).lookup field).map (·.readCondition facts)).getD .undetermined))) := by
  simp [Procedure.rule,checked] at built
  change Except.ok (bound.toRule (p.kind,p.action) (fun _ => [scope,eligible,occurrence])) =
    Except.ok rule at built
  have rule_eq := Except.ok.inj built
  subst rule
  rw [bindConditionObservations_exact p.plan (p.demands event person) bound
    (p.sourcePlan.bind_exact (p.demands event person) bound checked)]
  exact FactStatus.and_established _

end Procedure

/-- A holder's qualified nominal identifies a class, not the person who
performed the conduct. The observations are keyed at its actual source. -/
def Cursor.objectOccurrence (c : Cursor s) : Except Failure SourceObjectOccurrence := do
  return ⟨c.id,← c.objectId⟩

/-- Read a lexical manner only at the actual predicate's direct source
scope; ADJ and ADV may both carry an overt adverbial role. Preserve the
same source edge for nominal, conduct and ordinary predicates. -/
def Cursor.lexicalMannerEdges (predicate : Cursor s) (allowPhrasal := false)
    (consumed : Option Nat := none) :
    Except Failure (List SourceQualificationOccurrence) := do
  let some parent := predicate.parent? | throw .wrongSource
  let some parts := parent.children | throw .invalidTree
  let manners := parts.filter (·.node.row.grammar.dependency == some .advmod)
  unless allowPhrasal || manners.all (fun c =>
      !c.node.row.grammar.adjunction || consumed == some c.id) do throw .wrongSource
  (manners.filter (fun c => !c.node.row.grammar.adjunction)).mapM fun c => do
    unless c.node.children.isEmpty && [.lex .ADV,.lex .ADJ].contains c.node.row.grammar.category do throw .wrongSource
    return ⟨predicate.id,c.id,.advmod,← c.objectOccurrence,none⟩

/-- A condition is not another nominal relation facet. This private view
is produced only by the selected beneficiary scope compiler, after its
actual condition inputs and observation demands have been matched. -/
private structure OwnedNominalCondition (s : Selected db key) where
  head : Cursor s
  attachment : Cursor s

private def OwnedNominalCondition.owns (condition : OwnedNominalCondition s)
    (head attachment : Nat) : Bool :=
  condition.head.id == head && condition.attachment.id == attachment

/-- A typed determiner is a constraint on the actual nominal referent,
not an ObjectId, and not a second independent nominal qualifier. -/
private def Cursor.referentConstraintMarker (c : Cursor s) (lexical := false) :
    Except Failure (Option (Nat × ReferentConstraint)) := do
  let markers ← c.nominalDependents (· == .det)
  let typed := markers.filterMap fun marker => do
    let .referentConstraint constraint ← marker.binding.bind (·.meaning) | none
    return (marker.id,constraint)
  let direct ← if lexical then do
    let head ← c.nominalHead
    match head.binding.bind (·.meaning) with
    | some (.referentConstraint (.sameFromSource name)) =>
      pure [(head.id,ReferentConstraint.sameFromSource name)]
    | _ => pure []
  else pure []
  match typed ++ direct with
  | [] => return none
  | [one] => return some one
  | _ => throw .conflict

def Cursor.referenceOccurrence (c : Cursor s) : Except Failure (SourceObjectOccurrence ObjectRef) := do
  return ⟨c.id,← c.objectReference⟩

/-- A lexical same-source qualification carries its actual local occurrence
and the typed antecedent, not a fabricated concrete identity. Only an
earlier declared endpoint in this selected source may supply this reference;
the case's concrete co-reference remains an independent observation. -/
private def Cursor.sameSourceReferentAntecedent (c : Cursor s) (name : Lean.Name) :
    Except Failure (Cursor s × ObjectRef) := do
  let value ← c.bound
  unless value.meaning == some (.referentConstraint (.sameFromSource name)) &&
    value.identity.isNone && value.referent.isNone && c.node.children.isEmpty do throw .wrongSource
  let target ← s.syntaxEndpoint name
  unless target.id < c.node.start do throw .wrongSource
  return (target,← target.antecedentReference)

private def Cursor.qualificationReferenceOccurrence (c : Cursor s) :
    Except Failure (SourceObjectOccurrence ObjectRef) := do
  match c.binding.bind (·.meaning) with
  | some (.referentConstraint (.sameFromSource name)) =>
    let (_,reference) ← c.sameSourceReferentAntecedent name
    return ⟨c.id,reference⟩
  | _ => c.referenceOccurrence

/-- Relative qualifiers are actual embedded predicates, not fake nominal
members. Their governing nominal occurrence is explicit even when the
relative clause has no expressed actor or object. -/
structure PreparedNominalRelative (s : Selected db key) (Identity : Type) where
  governor : SourceObjectOccurrence Identity
  attachment : Cursor s
  frame : EmbeddedPredication s

/-- A subjectless intransitive relative can qualify its actual nominal
class by its lexical action and manner. No actor or patient is inferred
from the host; transitive and other relative observations retain their
own existing evidence path. -/
private def PreparedNominalRelative.membershipEdges (p : PreparedNominalRelative s Identity) :
    Except Failure (List SourceQualificationOccurrence) := do
  let frame := p.frame
  unless frame.subject.isNone && frame.object.isNone && frame.modifiers.isEmpty &&
      frame.obliques.isEmpty do throw .wrongSource
  let action ← frame.predicate.objectOccurrence
  let manner ← frame.predicate.lexicalMannerEdges
  let some role := p.attachment.node.row.grammar.dependency | throw .wrongSource
  return ⟨p.governor.occurrence,p.attachment.id,role,action,none⟩ :: manner

structure PreparedNominalQualifications (s : Selected db key) (Identity : Type) where
  nominal : List (SourceQualificationOccurrence Identity)
  relative : List (PreparedNominalRelative s Identity)

/-- One internal exact source-edge key. A named field distinguishes
the governor, attaching phrase and member/predicate occurrence. The
same lexicographic comparison is used for nominal and relative edges. -/
private structure QualificationSourceKey where
  governor : Nat
  attachment : Nat
  endpoint : Nat

private def QualificationSourceKey.cmp (a b : QualificationSourceKey) : Ordering :=
  match compare a.governor b.governor with
  | .eq =>
    match compare a.attachment b.attachment with
    | .eq => compare a.endpoint b.endpoint
    | result => result
  | result => result

/-- Shared nested paths may reach the exact same source edge more than
once. Union only those identical occurrences, and keep distinct-governor
edges. Equal identities on distinct source modifiers of one governor
are not evidence that either can be discarded. -/
private def PreparedNominalQualifications.combine [DecidableEq α]
    (rows : List (PreparedNominalQualifications s α)) :
    Except Failure (PreparedNominalQualifications s α) := do
  let mut edges : Std.TreeMap QualificationSourceKey (SourceQualificationOccurrence α) QualificationSourceKey.cmp := {}
  let mut values : Std.TreeMap Nat (List α) := {}
  let mut nominal := []
  let mut clauses : Std.TreeMap QualificationSourceKey (PreparedNominalRelative s α) QualificationSourceKey.cmp := {}
  let mut relative := []
  for row in rows do
    for edge in row.nominal do
      let key : QualificationSourceKey := { governor := edge.governor, attachment := edge.attachment, endpoint := edge.member.occurrence }
      if let some prior := edges.get? key then
        unless decide (prior = edge) do throw .conflict
        continue
      let known := (values.get? edge.governor).getD []
      unless !known.any (fun id => decide (id = edge.member.identity)) do throw .conflict
      edges := edges.insert key edge
      values := values.insert edge.governor (edge.member.identity :: known)
      nominal := edge :: nominal
    for edge in row.relative do
      let key : QualificationSourceKey := { governor := edge.governor.occurrence, attachment := edge.attachment.id, endpoint := edge.frame.predicate.id }
      if let some prior := clauses.get? key then
        unless decide (prior.governor = edge.governor) &&
          prior.frame.clause.id == edge.frame.clause.id &&
          prior.frame.subject.map (·.id) == edge.frame.subject.map (·.id) &&
          prior.frame.object.map (·.id) == edge.frame.object.map (·.id) &&
          prior.frame.modifiers.map (·.id) == edge.frame.modifiers.map (·.id) &&
          prior.frame.obliques.map (·.id) == edge.frame.obliques.map (·.id) do throw .conflict
        continue
      clauses := clauses.insert key edge
      relative := edge :: relative
  return ⟨nominal.reverse,relative.reverse⟩

/-- One geometry traversal, with a typed choice of actual object or
category reference. Do not turn a source category into an actual object.
Shared and local qualifiers use the same V4 nominal selection. -/
private def nominalQualificationEdgesUsing {α : Type} [DecidableEq α]
    (read : Cursor s → Except Failure (SourceObjectOccurrence α))
    (fuel : Nat) (governor : Nat) (c : Cursor s)
    (condition : Option (OwnedNominalCondition s) := none) (lexicalReferent := false) :
    Except Failure (PreparedNominalQualifications s α) := do
  match fuel with
  | 0 => throw .invalidTree
  | n+1 =>
    let some relation := c.node.row.grammar.dependency | throw .wrongSource
    if relation == .acl || c.predicativeAdjectiveModifier then
      let some owner := Cursor.at? s governor | throw .invalidTree
      let actual ← read owner
      let frames ← c.relativePredications
      unless !frames.isEmpty do throw .missingEvidence
      return ⟨[],frames.map (fun p => ⟨actual,c,p⟩)⟩
    unless [UD.DepRel.nmod,.amod,.compound].contains relation do throw .wrongSource
    -- Clausal modifiers are not nominal modifiers with a differently named
    -- edge. A verbal/sentential nmod would erase the embedded predicate.
    if relation == .nmod && [.S,.lex .VERB].contains c.node.row.grammar.category then
      throw .wrongSource
    let nominal ← if c.node.row.grammar.category == .lex .ADP then do
      unless relation == .nmod do throw .wrongSource
      if c.node.children.isEmpty then
        -- A bound lexical postposition may itself be the source relation.
        -- Its own typed object/reference still has to pass the shared reader.
        if c.node.row.grammar.adjunction then throw .wrongSource else pure c
      else
        unless c.node.row.grammar.adjunction do throw .wrongSource
        let some (_,body) := c.adposition .obl | throw .wrongSource
        pure body
    else pure c
    let members ← nominal.nominalSelections
    let some owner := Cursor.at? s governor | throw .invalidTree
    let ownerOccurrence ← read owner
    let rows ← members.mapM fun member => do
      if member.collective then throw .missingEvidence
      let occurrence ← read member.head
      unless !decide (ownerOccurrence.identity = occurrence.identity) do throw .conflict
      let referring ← member.member.referentConstraintMarker lexicalReferent
      let nested ← ((member.shared ++ member.dependents).filter (fun attachment =>
        !condition.any (fun verified => verified.owns member.head.id attachment.id))).mapM
          (fun attachment => nominalQualificationEdgesUsing read n member.head.id attachment condition lexicalReferent)
      let children ← PreparedNominalQualifications.combine nested
      return ⟨({ governor, attachment := c.id, relation, member := occurrence, referring } :
        SourceQualificationOccurrence α) :: children.nominal,children.relative⟩
    PreparedNominalQualifications.combine rows
termination_by structural fuel

private def nominalQualificationEdges (fuel : Nat) (governor : Nat) (c : Cursor s)
    (condition : Option (OwnedNominalCondition s) := none) :
    Except Failure (List SourceQualificationOccurrence) := do
  let parts ← nominalQualificationEdgesUsing Cursor.objectOccurrence fuel governor c condition
  unless parts.relative.isEmpty && parts.nominal.all (fun edge => edge.referring.isNone) do throw .missingEvidence
  return parts.nominal

/-- One actual nominal member and its direct and clausal qualifications. -/
structure PreparedNominalMember (s : Selected db key) (Identity : Type) where
  head : SourceObjectOccurrence Identity
  qualifiers : PreparedNominalQualifications s Identity

/-- A caller choosing a category-aware reading and a caller demanding
concrete objects consume exactly the same nominal geometry. -/
private def Cursor.nominalGroupQualificationsUsing {α : Type} [DecidableEq α]
    (nominal : Cursor s) (read : Cursor s → Except Failure (SourceObjectOccurrence α)) :
    Except Failure (List (PreparedNominalMember s α)) := do
  let members ← nominal.nominalSelections
  members.mapM fun member => do
    if member.collective then throw .missingEvidence
    let head ← read member.head
    let edges ← (member.shared ++ member.dependents).mapM fun attachment =>
      nominalQualificationEdgesUsing read (attachment.id - attachment.node.start + 1) head.occurrence attachment
    return ⟨head,← PreparedNominalQualifications.combine edges⟩

def Cursor.nominalGroupQualifications (nominal : Cursor s) :
    Except Failure (List (SourceObjectOccurrence × List SourceQualificationOccurrence)) := do
  let groups ← nominal.nominalGroupQualificationsUsing Cursor.objectOccurrence
  groups.mapM fun member => do
    unless member.qualifiers.relative.isEmpty &&
        member.qualifiers.nominal.all (fun edge => edge.referring.isNone) do throw .missingEvidence
    return (member.head,member.qualifiers.nominal)

def Cursor.nominalGroupReferenceQualifications (nominal : Cursor s) :
    Except Failure (List (PreparedNominalMember s ObjectRef)) :=
  nominal.nominalGroupQualificationsUsing Cursor.referenceOccurrence

/-- Find the explicit condition on the holder's own nominal spine.
A dependent clause or possessive qualifier cannot lend its input. -/
private def Cursor.holderInput (holder : Cursor s) : Except Failure Lean.Name := do
  let head ← holder.nominalHead
  let mut current := head
  let mut inputs := []
  for _ in [:holder.id - head.id + 1] do
    if let some input := current.node.row.input then inputs := input :: inputs
    if current.id == holder.id then
      let [name] := inputs | throw (if inputs.isEmpty then .missingEvidence else .conflict)
      return name
    let some parent := current.parent? | throw .invalidTree
    unless holder.node.start <= parent.id && parent.id <= holder.id &&
        parent.node.row.grammar.category == .lex .NOUN &&
        !current.node.row.grammar.adjunction &&
        current.node.row.grammar.dependency.isNone do throw .wrongSource
    current := parent
  throw .wrongSource

def AscribedAction.qualifiedHolder (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let holder := a.position.holder
  let input ← holder.holderInput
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
  -- A bare, explicitly bound holder is an actual membership question.
  -- An omitted or unrepresented qualification must not become bare.
  if qualifications.isEmpty then
    unless attached.isEmpty && hit.id == head.id do throw .missingEvidence
  return ⟨s.record.site,holder.id,event,.qualifiedMembership person category (qualifications.map SourceQualificationOccurrence.asReference)⟩

/-- An external statutory matter is not a direct syntactic object. Identify
    the expressly marked legal basis before asking separate questions about
    applicability and conduct. Neither question certifies the other. -/
structure AscribedStatutoryConduct (T : Type) where
  private mk ::
  authority : FactKey T
  applicability : FactKey T
  performance : FactKey T

def AscribedAction.statutoryConduct (a : AscribedAction s) (event : T)
    (person : ObjectId) (provision : LawSource.Provision) (matter : ObjectId) : Except Failure (AscribedStatutoryConduct T) := do
  unless a.position.kind == .duty && a.subject.isNone do throw .wrongSource
  if let some obj := a.object then
    let (head,attachments) ← obj.nominalStructure
    unless attachments.isEmpty && (← head.objectId) == matter do throw .wrongSource
  let [scope] := a.modifiers | throw .missingEvidence
  let g := scope.node.row.grammar
  unless g.adjunction && g.category == .lex .ADP &&
      (g.dependency == some .advmod ||
        (g.dependency == some .obl && g.distribution == .distributive)) do throw .wrongSource
  let basis ← scope.statutorySource
  -- A lexical provision identity requires a checked citation resolver; it
  -- cannot be equated with a caller-supplied concrete source by spelling.
  unless basis.provision.isNone do throw .wrongSource
  let op ← a.predicate.objectId
  return ⟨⟨s.record.site,basis.occurrence.id,event,.statutoryBasis basis.law provision matter⟩,
    ⟨s.record.site,basis.occurrence.id,event,.applicability basis.law (some (.pinned provision)) op person matter⟩,
    ⟨s.record.site,a.predicate.id,event,.statutoryPerformance basis.law provision person op matter⟩⟩

/-- No global identity is inferred from a date, spelling or declaration
name. A valid source-only predicate has a unique modality binding with no
object/referent. Conflicting or unresolved references are not absence. -/
def Cursor.predicateOccurrence (c : Cursor s) : Except Failure SourcePredicateOccurrence := do
  unless c.predicativeLeaf do throw .wrongSource
  if let .ok id := c.actionIdentity then return ⟨c.id,some id⟩
  if let .ok id := c.objectId then return ⟨c.id,some id⟩
  unless !c.node.row.grammar.references.any (fun link =>
      match link with | .exported .. => true | _ => false) do throw .wrongSource
  let binding ← c.bound
  unless binding.identity.isNone && binding.referent.isNone && c.modality.isSome do
    throw .wrongSource
  return ⟨c.id,none⟩

/-- Exact lexical action evidence determines the original predicate
occurrence, retaining the selected source occurrence address. -/
theorem Cursor.predicateOccurrence_fromAction (c : Cursor s) (id : ObjectId)
    (predicate : c.predicativeLeaf = true) (action : c.actionIdentity = .ok id) :
    c.predicateOccurrence = .ok ⟨c.id,some id⟩ := by
  simp [Cursor.predicateOccurrence,predicate,action] <;> rfl

/-- The same nominal edge geometry used by participation also qualifies
premise targets. Do not detach nested owners or promote them to the head. -/
def Cursor.qualifiedConditionObject (obj : Cursor s) :
    Except Failure (SourceObjectOccurrence × List SourceQualificationOccurrence) := do
  let (head,attached) ← obj.nominalStructure
  let target ← head.objectOccurrence
  let edges ← attached.mapM fun attachment => nominalQualificationEdges
    (attachment.id - attachment.node.start + 1) head.id attachment
  return (target,edges.flatten)

private def Cursor.obliqueOccurrence (c : Cursor s) (strict : Bool := false)
    (referents := false) : Except Failure SourceObliqueOccurrence := do
  let g := c.node.row.grammar
  unless g.dependency == some .obl do throw .wrongSource
  let (prep,body) ← if g.adjunction then do
    let some (prep,body) := c.adposition .obl | throw .wrongSource
    pure (some prep.id,body)
  else pure (none,c)
  let readHead := fun (member : Cursor s) => do
    let selected ← if strict then do
      let (head,qualifiers) ← member.nominalStructure
      unless qualifiers.isEmpty do throw Failure.missingEvidence
      pure head
    else member.nominalHead
    if referents then
      let marker ← selected.referentConstraintMarker true
      let member ← selected.qualificationReferenceOccurrence
      match marker with
      | none =>
        -- Preserve the ordinary concrete oblique contract. Only an actual
        -- lexical referential constraint opts into a source category here.
        unless member.objectOnly.isSome do throw .missingEvidence
      | some (id,.sameFromSource _) => unless id == selected.id do throw .wrongSource
      | _ => throw .wrongSource
      return (member,marker)
    else return ((← selected.objectOccurrence).asReference,none)
  let rows ← if let some group := body.projectedGroup then do
      unless group.modifiers.isEmpty do throw .missingEvidence
      group.members.mapM readHead
    else pure [← readHead body]
  unless !rows.isEmpty do throw .missingEvidence
  return ⟨c.id,prep,rows.map Prod.fst,rows.filterMap Prod.snd⟩

/-- Project one embedded clause with one reader for its actual nominal
arguments. Both the ordinary and qualified view share this construction. -/
private def sourceClauseUsing (clause : Nat) (predicate : Cursor s)
    (subject object : Option (Cursor s)) (obliques : List (Cursor s))
    (nominal : Cursor s → Except Failure (SourceObjectOccurrence × List SourceQualificationOccurrence))
    (strictObliques : Bool := false) (referents := false) :
    Except Failure (SourceClauseOccurrence × List SourceQualificationOccurrence × List SourceQualificationOccurrence) := do
  let subject ← subject.mapM nominal
  let object ← object.mapM nominal
  let siblings := (predicate.parent?.bind Cursor.children).getD []
  let negatives := siblings.filter fun marker => marker.node.children.isEmpty &&
    marker.node.row.grammar.dependency == some .advmod && !marker.node.row.grammar.adjunction &&
    (marker.node.row.value.getD []).any (fun binding => binding.meaning == some (.operation .negation))
  let negation ← match negatives with
    | [] => pure none
    | [marker] => pure (some marker.id)
    | _ => throw .conflict
  let source : SourceClauseOccurrence := ⟨clause,← predicate.predicateOccurrence,
    subject.map Prod.fst,object.map Prod.fst,← obliques.mapM (fun c => c.obliqueOccurrence strictObliques referents),negation⟩
  return (source,(subject.map Prod.snd).getD [],(object.map Prod.snd).getD [])

private def EmbeddedPredication.sourceOccurrenceUsing (p : EmbeddedPredication s)
    (nominal : Cursor s → Except Failure (SourceObjectOccurrence × List SourceQualificationOccurrence)) :
    Except Failure (SourceClauseOccurrence × List SourceQualificationOccurrence × List SourceQualificationOccurrence) := do
  let object ← p.sourceObject
  sourceClauseUsing p.clause.id p.predicate p.subject object p.obliques nominal

/-- The selected relative clause qualifies its actual nominal host,
including an explicitly bound category. This is an independent premise
about the intended/qualified object, not evidence the matrix act occurred. -/
private def PreparedNominalRelative.conditionDemand
    (q : PreparedNominalRelative s Identity) (governor : SourceObjectOccurrence ObjectRef)
    (event : T) (person : ObjectId) (referents := false) : Except Failure (FactKey T) := do
  let frame := q.frame
  let some role := q.attachment.node.row.grammar.dependency | throw .wrongSource
  unless q.governor.occurrence == governor.occurrence &&
      [UD.DepRel.acl,.amod].contains role && frame.subject.isNone &&
      frame.modifiers.all (fun modifier => frame.obliques.any (·.id == modifier.id))
    do throw .wrongSource
  let (source,subjectQualifications,objectQualifications) ← sourceClauseUsing q.attachment.id
    frame.predicate frame.subject frame.object frame.obliques Cursor.qualifiedConditionObject true referents
  unless subjectQualifications.isEmpty do throw .wrongSource
  let manner ← frame.predicate.lexicalMannerEdges
  return ⟨s.record.site,q.attachment.id,event,.nominalPredicateCondition person governor role source
    (objectQualifications ++ manner)⟩

/-- The observed qualified class uses the same nominal geometry and
source-clause observation as ordinary qualified premises. An overt
embedded subject is not a statement about the class member. -/
private def PreparedNominalMember.classQualificationDemands
    (member : PreparedNominalMember s ObjectId) (event : T) (person : ObjectId) :
    Except Failure (List (FactKey T)) := do
  unless member.qualifiers.nominal.all (fun edge => edge.referring.isNone) do throw .wrongSource
  let site := s.record.site
  let nominal := member.qualifiers.nominal.map fun edge =>
    (⟨site,edge.attachment,event,.qualifiedMembership person member.head [edge.asReference]⟩ : FactKey T)
  let relative ← member.qualifiers.relative.mapM fun q =>
    q.conditionDemand member.head.asReference event person
  return nominal ++ relative

/-- The actual selected matrix object owns its relative qualifications.
A permission may concern a future category; observing this qualification
does not assert the existence or performance of a particular object. -/
def PredicateContent.nominalRelativeConditionDemands (frame : PredicateContent s)
    (event : T) (person : ObjectId) : Except Failure (List (FactKey T)) := do
  let some object ← frame.sourceObject | throw .missingField
  let targets ← frame.targets
  let members ← object.nominalGroupReferenceQualifications
  unless (targets.map (·.head.id)) == (members.map (·.head.occurrence)) &&
      !members.isEmpty do throw .wrongSource
  let rows ← members.mapM fun member => do
    unless member.qualifiers.nominal.isEmpty && !member.qualifiers.relative.isEmpty do throw .missingEvidence
    member.qualifiers.relative.mapM fun q => q.conditionDemand member.head event person true
  return rows.flatten

/-- A checked composition of existing observation keys, not another
classification model. The same base observation participates in both
classes when their authentic base identity agrees. Neither absence nor
a different concrete identity establishes the complement. -/
structure QualifiedClassComplement (T : Type) where
  private mk ::
  base : FactKey T
  included : List (FactKey T)
  excluded : List (FactKey T)

def QualifiedClassComplement.evaluate [DecidableEq T] (d : QualifiedClassComplement T)
    (facts : Observations T) : FactStatus :=
  let base := d.base.readCondition facts
  let localStatus := FactStatus.all (d.included.map (·.readCondition facts))
  let excluded := base.and (FactStatus.all (d.excluded.map (·.readCondition facts)))
  base.and (localStatus.and excluded.not)

/-- The explicit complement marker on the selected subject resolves the
qualified antecedent in a preceding actual premise of this predicate.
The source's object must really have that narrower nominal qualifier.
An unrelated sentence, bare class, wrong source role or untyped
qualification does not supply a complement. -/
def PredicateContent.qualifiedClassComplement (frame : PredicateContent s)
    (event : T) (person : ObjectId) : Except Failure (QualifiedClassComplement T) := do
  let some subject := frame.subject | throw .missingField
  let [selected] ← subject.nominalGroupQualificationsUsing Cursor.objectOccurrence | throw .conflict
  let some (markerId,.complementFromSource name) ← subject.referentConstraintMarker | throw .wrongSource
  let some marker := Cursor.at? s markerId | throw .invalidTree
  unless marker.node.row.grammar.category == .lex .DET &&
      marker.node.children.isEmpty do throw .wrongSource
  let [payload] ← marker.semanticPayloads | throw .conflict
  unless payload.identity.isNone && payload.referent.isNone &&
      payload.meaning == some (.referentConstraint (.complementFromSource name)) do throw .wrongSource
  let antecedent ← s.syntaxEndpoint name
  unless antecedent.node.stop ≤ marker.node.first do throw .wrongSource
  let [scope] := frame.roleNodes.filter (fun scope =>
    scope.node.row.use == .premise && scope.node.row.grammar.adjunction &&
    scope.node.row.grammar.dependency == some .advmod &&
    scope.node.start ≤ antecedent.id && antecedent.id < scope.id) | throw .wrongSource
  let some (_,body) := scope.adposition .obj | throw .wrongSource
  let (_,attachments) ← body.nominalStructure
  let [actual] := attachments.filter (·.id == antecedent.id) | throw .wrongSource
  unless actual.node.row.grammar.dependency == some .nmod do throw .wrongSource
  let [excluded] ← actual.nominalGroupQualificationsUsing Cursor.objectOccurrence | throw .conflict
  unless selected.head.identity == excluded.head.identity &&
      selected.head.occurrence != excluded.head.occurrence &&
      (← actual.referentConstraintMarker).isNone do throw .wrongSource
  let included ← selected.classQualificationDemands event person
  let omitted ← excluded.classQualificationDemands event person
  unless !omitted.isEmpty do throw .missingEvidence
  return ⟨⟨s.record.site,selected.head.occurrence,event,
    .qualifiedMembership person selected.head []⟩,included,omitted⟩

/-- One actual typed adpositional source observation, shared by ordinary
predicate observations and qualified statutory member reports. -/
private def Cursor.adjunctObservationKey (scope : Cursor s) (frame : SourcePredicationEvidence)
    (event : T) (caseActor : Option ObjectId := none) : Except Failure (FactKey T) := do
  let some (marker,nominal) := scope.adposition .obl | throw .wrongSource
  let meaning : SourceAdjunctMeaning ← match marker.binding.bind (·.meaning), marker.node.row.grammar.slot with
    | some m, none =>
      if m == .legalBasis .sourceRequired || m == .participantRole .agent then pure (.atomic m)
      else throw .wrongSource
    | none, some (.participant role) => pure (.namedRole role)
    | _, _ => throw .wrongSource
  let (head,edges) ← nominal.qualifiedConditionObject
  let quantifiers ← (← nominal.nominalDependents (· == .det)).mapM fun q => do
    let some (.quantifier kind) := q.binding.bind (·.meaning) | throw .missingEvidence
    return (q.id,kind)
  let evidence : SourceAdjunctEvidence := ⟨scope.id,marker.id,meaning,head,edges,quantifiers,caseActor⟩
  return ⟨s.record.site,scope.id,event,.adjunctObservation frame evidence⟩

/-- Bind the actual adjunct's independent condition to the same source
predicate, target and concrete case actor. It is not a class-membership
claim about that actor, nor an observation that the action occurred. -/
private def Cursor.adjunctConditionDemand (scope binding : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (FactKey T) := do
  let some (marker,nominal) := scope.adposition .obl | throw .wrongSource
  let some (.participant _) := marker.node.row.grammar.slot | throw .missingEvidence
  let (head,_) ← nominal.nominalStructure
  unless [scope.id,marker.id,head.id].contains binding.id do throw .wrongSource
  let frame ← scope.adjunctConditionPredicate
  unless frame.subject.isNone && frame.obliques.map (·.id) == [scope.id] do throw .wrongSource
  let some target := frame.object | throw .missingField
  let (actual,qualifications) ← target.qualifiedConditionObject
  let predicate ← frame.predicate.predicateOccurrence
  scope.adjunctObservationKey ⟨none,predicate,actual,qualifications,none⟩ event (some person)

/-- A named or lexical input owns one actual local predicate projection.
The marked phrase fixes the observation boundary, not a nearby matrix
action. Both standalone condition and ascribed-circumstance readers use
this same source/evidence projection. -/
private def Cursor.verbalConditionDemand (scope binding : Cursor s)
    (event : T) (person : ObjectId) : Except Failure (FactKey T) := do
  let [predicate] ← scope.conditionalPredications | throw .conflict
  unless predicate.subject.isNone && predicate.obliques.isEmpty &&
      predicate.modifiers.isEmpty &&
      (binding.id == scope.id || binding.id == predicate.predicate.id) do throw .wrongSource
  let obj ← match predicate.object with
    | some obj =>
      unless predicate.predicate.node.row.grammar.details.argumentSources.isEmpty do throw .conflict
      pure obj
    | none => predicate.predicate.referencedObject
  let (target,qualifiers) ← obj.qualifiedConditionObject
  let manner ← predicate.predicate.lexicalMannerEdges
  let occurrence ← predicate.predicate.predicateOccurrence
  return ⟨s.record.site,scope.id,event,.qualifiedCondition person occurrence target (qualifiers ++ manner)⟩

/-- Bind a genuine condition at its already-compiled owner to the concrete
person and event under assessment. The selected endpoint is not a free
predicate supplied by the reader. A separately marked relative condition
can be excluded from the nominal class key only when this same compiled
source plan binds that exact attachment. -/
private def ConditionInput.observationDemand (input : ConditionInput s)
    (siblings : List (ConditionInput s)) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let owner := input.owner
  let site := s.record.site
  let g := owner.node.row.grammar
  if g.category == .lex .ADP && g.adjunction && g.dependency == some .obl &&
      (owner.adposition .obl).any (fun pair =>
        match pair.1.node.row.grammar.slot with | some (.participant _) => true | _ => false) then
    return ← owner.adjunctConditionDemand input.binding event person
  if g.category == .lex .VERB &&
      ((g.adjunction && [some UD.DepRel.advmod,some .advcl].contains g.dependency) ||
       (!g.adjunction && [none,some UD.DepRel.conj].contains g.dependency &&
        owner.parent?.any (·.node.row.group.isSome))) then
    return ← owner.verbalConditionDemand input.binding event person
  if owner.predicativeAdjectiveModifier then
    let some nominal := owner.parent? | throw .wrongSource
    let (head,attachments) ← nominal.nominalStructure
    unless attachments.any (·.id == owner.id) do throw .wrongSource
    let governor ← head.objectOccurrence
    let [relative] ← owner.relativePredications | throw .conflict
    unless relative.subject.isNone && relative.modifiers.all (fun modifier =>
        relative.obliques.any (·.id == modifier.id)) &&
        input.binding.id == relative.predicate.id do throw .wrongSource
    let (clause,subjectQualifications,objectQualifications) ← sourceClauseUsing owner.id
      relative.predicate relative.subject relative.object relative.obliques Cursor.qualifiedConditionObject true
    unless subjectQualifications.isEmpty do throw .wrongSource
    let manner ← relative.predicate.lexicalMannerEdges
    return ⟨site,owner.id,event,.nominalPredicateCondition person governor.asReference .amod clause
      (objectQualifications ++ manner)⟩
  if g.adjunction && g.dependency == some .acl then
    let [relative] ← owner.relativePredications | throw .conflict
    unless relative.subject.isNone && relative.modifiers.isEmpty && relative.obliques.isEmpty do
      throw .wrongSource
    let some target := relative.object | throw .missingField
    let (obj,qualifications) ← target.qualifiedConditionObject
    let predicate ← relative.predicate.predicateOccurrence
    unless [predicate.occurrence,obj.occurrence,owner.id].contains input.binding.id do
      throw .wrongSource
    return ⟨site,owner.id,event,.qualifiedCondition person predicate obj qualifications⟩
  if g.category == .lex .NOUN || g.category == .lex .PROPN || g.category == .lex .PRON then
    let (head,attachments) ← owner.nominalStructure
    unless (head.id == input.binding.id || owner.id == input.binding.id) &&
      owner.projectedGroup.isNone do throw .wrongSource
    let (source,reference) ← owner.nominalValueOccurrence
    let .object categoryId := reference | throw .wrongSource
    unless input.binding.id == owner.id || input.binding.id == source.id do throw .wrongSource
    let category : SourceObjectOccurrence := ⟨source.id,categoryId⟩
    let independentlyBound := fun attachment : Cursor s => siblings.any fun other =>
      other.owner.id == attachment.id && other.owner.id != owner.id &&
        (other.owner.node.row.grammar.dependency == some .acl ||
         other.owner.predicativeAdjectiveModifier) &&
        attachment.node.start ≤ other.binding.id && other.binding.id ≤ attachment.id
    let prepared ← (attachments.filter (fun child => !independentlyBound child)).mapM fun child =>
      nominalQualificationEdgesUsing Cursor.qualificationReferenceOccurrence
        (child.id-child.node.start+1) source.id child none true
    let all ← PreparedNominalQualifications.combine prepared
    unless all.nominal.all (fun edge => match edge.referring with
      | none => true
      | some (marker,.sameFromSource _) => marker == edge.member.occurrence
      | _ => false) do throw .missingEvidence
    let relative ← all.relative.mapM PreparedNominalRelative.membershipEdges
    return ⟨site,owner.id,event,.qualifiedMembership person category
      (all.nominal ++ relative.flatten.map SourceQualificationOccurrence.asReference)⟩
  throw .wrongSource

/-- All holder-bound conduct observations use the actual lexical action,
concrete person, target and nominal/manner edges. Normative force stays
independent of whether the event happened. -/
private def conductDemandUsing (predicate : Cursor s) (target : SourceObjectOccurrence)
    (qualifications : List SourceQualificationOccurrence) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let action ← predicate.objectId
  let role := match qualifications with
    | [] => FactRole.relation person action target.identity
    | _ => FactRole.qualifiedCondition person ⟨predicate.id,some action⟩ target qualifications
  return ⟨s.record.site,predicate.id,event,role⟩

/-- A single direct ascribed object retains its actual action and all
nominal qualifications. An observed action is not part of eligibility. -/
def AscribedAction.conductDemand (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  unless a.subject.isNone && a.modifiers.isEmpty do throw .wrongSource
  let some obj := a.object | throw .missingEvidence
  let (target,nominal) ← obj.qualifiedConditionObject
  let manner ← a.predicate.lexicalMannerEdges
  let qualifications := nominal ++ manner
  conductDemandUsing a.predicate target qualifications event person

/-- The actual ascribed position distinguishes access from conduct under
another position with the same lexical action. Reuse the same grammatical
target and local manner geometry as conductDemand; reject unsupported
modifiers rather than claiming an observed outcome. -/
def AscribedAction.positionConductDemand (a : AscribedAction s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  unless a.subject.isNone && a.modifiers.isEmpty do throw .wrongSource
  let p ← a.predicate.predicateOccurrence
  let target ← a.object.mapM Cursor.qualifiedConditionObject
  let manner ← a.predicate.lexicalMannerEdges
  return ⟨s.record.site,a.predicate.id,event,.ascribedConduct a.position.nominal.id a.position.kind
    person p (target.map Prod.fst) ((target.map Prod.snd).getD [] ++ manner) none⟩

/-- Explicit member observations choose the actual direct object or an
explicitly marked thematic participant. A manner or nearby nominal
cannot donate the actor's providers. Both use the same member selection. -/
def AscribedAction.memberConduct (a : AscribedAction s) (event : T) (person : ObjectId)
    (participantRole : Option ArgumentStructure.ThetaRole := none) : Except Failure (List (FactKey T)) := do
  unless a.subject.isNone do throw .wrongSource
  let (nominal,marker) ← match participantRole with
    | none => do
      let some obj := a.object | throw .missingEvidence
      pure (obj,none)
    | some role => do
      let candidates := a.modifiers.filterMap fun scope => do
        let g := scope.node.row.grammar
        guard (g.adjunction && g.category == .lex .ADP &&
          [some UD.DepRel.advmod,some .obl].contains g.dependency)
        let (prep,body) ← scope.adposition .obl
        guard (prep.binding.bind (·.meaning) == some (.participantRole role))
        return (body,(⟨scope.id,prep.id,role⟩ : SourceThematicTargetOccurrence))
      let [(body,marker)] := candidates | throw .conflict
      pure (body,some marker)
  let some group := nominal.projectedGroup | throw .missingEvidence
  unless group.modifiers.isEmpty do throw .missingEvidence
  let operation ← a.predicate.objectId
  group.members.mapM fun member => do
    let head ← member.nominalHead
    let target ← head.objectOccurrence
    match marker with
    | none => return ⟨s.record.site,member.id,event,.relation person operation target.identity⟩
    | some source => do
      let some obj := a.object | throw .missingEvidence
      let (actual,qualifiers) ← obj.qualifiedConditionObject
      -- The unique typed thematic attachment has already been consumed.
      -- Do not reject it as a manner, or silently accept any other phrase.
      let manner ← a.predicate.lexicalMannerEdges (consumed := some source.attachment)
      let predicate ← a.predicate.predicateOccurrence
      return ⟨s.record.site,member.id,event,.ascribedConduct a.position.nominal.id a.position.kind
        person predicate (some actual) (qualifiers ++ manner) (some ⟨source,target⟩)⟩

/-- The explicitly declared predicative nominal reading distinguishes a
conduct carrier (with its own modal force) from an ordinary object whose
relative clause is merely a qualification. -/
structure NominalConduct (s : Selected db key) where
  private mk ::
  carrier : Cursor s
  holder : Cursor s
  marker : Cursor s
  modal : Cursor s
  action : EmbeddedPredication s

def PredicateContent.nominalConduct (frame : PredicateContent s) : Except Failure (NominalConduct s) := do
  let some holder := frame.subject | throw .missingField
  let some modal := frame.modal | throw .missingField
  unless modal.modality == some .duty || modal.modality == some .prohibition do throw .wrongSource
  unless frame.distributed.isEmpty && frame.obliques.isEmpty do throw .missingEvidence
  let some object := frame.object | throw .missingField
  let (marker,attachments) ← object.nominalStructure
  let content ← marker.semanticMeaning (fun m => match m with | .predicativeContent c => some c | _ => none)
  unless content == .conduct do throw .wrongSource
  let [relative] := attachments | throw .conflict
  let [action] ← relative.relativePredications | throw .conflict
  unless action.subject.isNone && action.modifiers.isEmpty && action.obliques.isEmpty do throw .wrongSource
  return ⟨frame.predicate,holder,marker,modal,action⟩

def NominalConduct.conductDemand (projection : NominalConduct s) (event : T) (person : ObjectId) : Except Failure (FactKey T) := do
  let some object := projection.action.object | throw .missingEvidence
  let (target,qualifications) ← object.qualifiedConditionObject
  let manner ← projection.action.predicate.lexicalMannerEdges
  conductDemandUsing projection.action.predicate target (qualifications ++ manner) event person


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
  if g.adjunction && g.category == .lex .VERB && g.dependency == some .advmod then
    let some input := scope.node.row.input | throw .missingEvidence
    let binding ← query s input
    return [(input,← scope.verbalConditionDemand binding.cursor event person)]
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

/-- A concrete occurrence is not its calendar instant. Distinct events at the
same instant must not share observation keys. -/
structure DatedOccurrenceKey (T : Type) where
  event : ObjectId
  instant : T
  deriving DecidableEq

/-- A raw observation belongs to the actual occurrence, the same concrete
case subject and the same concrete matter. Assessment time is not substituted
for an earlier act. -/
structure ScopedObservationInstance (T : Type) where
  event : DatedOccurrenceKey T
  person : ObjectId
  matter : ObjectId
  deriving DecidableEq

structure CaseEventBinding (T : Type) where
  occurrence : Nat
  event : DatedOccurrenceKey T

structure CaseParticipantBinding where
  occurrence : Nat
  concrete : ObjectId

/-- Independent case evidence: actual event/participant identities are
keyed by their selected source occurrence. No source label or string
matching assigns a fact to a legal role. -/
structure SourceCaseContext (T : Type) where
  site : Site
  assessment : DatedOccurrenceKey T
  person : ObjectId
  matter : ObjectId
  events : List (CaseEventBinding T)
  participants : List CaseParticipantBinding

/-- The case bindings belong to this selected source. Duplicate source
occurrences or inconsistent dates of one event are malformed evidence,
not an unknown legal result. -/
def SourceCaseContext.validate [DecidableEq T] (context : SourceCaseContext T)
    (site : Site) : Except Failure Unit := do
  let occurrences := context.assessment :: context.events.map (·.event)
  unless context.site == site && occurrences.all (fun a => occurrences.all (fun b =>
      a.event != b.event || a.instant == b.instant)) &&
      (context.events.map (·.occurrence)).Nodup &&
      (context.participants.map (·.occurrence)).Nodup do throw .wrongSource

def SourceCaseContext.checkRoster (context : SourceCaseContext T)
    (eventSources participantSources : List Nat) : Except Failure Unit := do
  unless context.events.all (fun row => eventSources.contains row.occurrence) &&
      context.participants.all (fun row => participantSources.contains row.occurrence) do throw .wrongSource

def SourceCaseContext.eventAt (context : SourceCaseContext T) (occurrence : Nat) :
    Option (DatedOccurrenceKey T) :=
  (context.events.find? (·.occurrence == occurrence)).map (·.event)

def SourceCaseContext.participantAt (context : SourceCaseContext T) (occurrence : Nat) :
    Option ObjectId :=
  (context.participants.find? (·.occurrence == occurrence)).map (·.concrete)

def SourceCaseContext.instanceFor (context : SourceCaseContext T)
    (event : DatedOccurrenceKey T) : ScopedObservationInstance T :=
  ⟨event,context.person,context.matter⟩

/-- Two concretely observed referents must be the same actual entity.
A source category alone cannot prove identity, and a missing case binding
does not constitute a known different referent. -/
private def SourceCaseContext.sameSourceReferentRead [DecidableEq T] (context : SourceCaseContext T)
    (selected : Selected db key) (marker : Nat) (name : Lean.Name) :
    Except Failure (ObjectRef × Nat × FactStatus) := do
  context.validate selected.record.site
  let some word := Cursor.at? selected marker | throw .wrongSource
  let (antecedent,reference) ← word.sameSourceReferentAntecedent name
  let status := match context.participantAt marker,context.participantAt antecedent.id with
    | some actual,some expected => FactStatus.ofBool (actual == expected)
    | _,_ => .undetermined
  return (reference,antecedent.id,status)

def SourceCaseContext.sameSourceReferent [DecidableEq T] (context : SourceCaseContext T)
    (selected : Selected db key) (marker : Nat) (name : Lean.Name) : Except Failure FactStatus :=
  (context.sameSourceReferentRead selected marker name).map (·.2.2)

/-- Resolve the actual premise plan and exact observation keys from the same
selected ascription. Condition evaluation remains the common interpreter. -/
structure ConditionDemands (T : Type) (Result : Type := FactStatus) where
  private mk ::
  sourcePlan : SourceConditionPlan Result
  demands : List (Lean.Name × FactKey T)

def ConditionDemands.plan (d : ConditionDemands T Result) := d.sourcePlan.plan

/-- Bind the actual predicate of a distributed condition. A named lexical
case alternative qualifies the object of the embedded action; it does not
assert that the concrete subject belongs to that case category. All branches
are interpreted by the ordinary source condition plan. -/
def Hit.distributedConditionDemands {name : Lean.Name} (root : Hit s name)
    (frame : PredicateContent s) (event : T) (person : ObjectId) :
    Except Failure (ConditionDemands T) := do
  unless root.node.start ≤ frame.predicate.id && frame.predicate.id ≤ root.id do throw .wrongSource
  let .ok located := root.conditionPlan | throw .invalidTree
  let inputs := located.inputs
  unless !inputs.isEmpty do throw .missingEvidence
  let demands ← inputs.mapM fun input => do
    let [scope] := frame.distributed.filter (fun scope => scope.node.row.grammar.dependency == some .advcl &&
      scope.node.start ≤ input.owner.id && input.owner.id ≤ scope.id) | throw .missingEvidence
    if scope.id == input.owner.id then
      return (input.name,← scope.verbalConditionDemand input.binding event person)
    let [predicate] ← scope.adverbialPredications | throw .conflict
    unless predicate.subject.isNone && predicate.obliques.isEmpty && predicate.modifiers.isEmpty do
      throw .wrongSource
    let some obj := predicate.object | throw .missingField
    let (target,qualifications) ← obj.qualifiedConditionObject
    let [selected] := qualifications.filter (fun edge => edge.member.occurrence == input.binding.id &&
      edge.governor == target.occurrence) | throw .wrongSource
    let some group := Cursor.at? s selected.attachment | throw .invalidTree
    unless group.node.row.group == some .any &&
      group.node.start ≤ input.owner.node.start && input.owner.id ≤ group.id do throw .wrongSource
    let some layout := group.projectedGroup | throw .missingEvidence
    let members ← group.nominalSelections
    let alternatives := qualifications.filter (·.attachment == group.id)
    -- The qualifier edge identifies the actual lexical head, while a
    -- condition may be attached either to that head or its direct group
    -- constituent. Retain the member/head pair from the ordinary nominal
    -- traversal; a nested group, shared modifier, or sibling is not a
    -- substitute for an independently marked alternative.
    unless layout.modifiers.isEmpty && members.map (·.member.id) == layout.members.map (·.id) &&
      alternatives.length == members.length && (members.map (·.head.id)).Nodup &&
      members.all (fun m => !m.collective && m.shared.isEmpty && m.dependents.isEmpty) do
      throw .missingEvidence
    let belongs := fun (member : NominalSelection s) (branch : ConditionInput s) =>
      branch.binding.id == member.head.id &&
      [member.member.id,member.head.id].contains branch.owner.id
    let [_] := members.filter (fun member => belongs member input) | throw .wrongSource
    for member in members do
      let [_] := alternatives.filter (fun edge => edge.member.occurrence == member.head.id &&
        edge.governor == target.occurrence) | throw .missingEvidence
      let [_] := inputs.filter (belongs member) | throw .missingEvidence
    -- A selected alternative must be a simple direct case modifier; its
    -- dependent qualifiers cannot be attributed to the other alternative.
    unless alternatives.all (fun edge => !qualifications.any (·.governor == edge.member.occurrence)) do
      throw .missingEvidence
    let chosen := qualifications.filter (fun edge => edge.attachment != group.id ||
      edge.member.occurrence == selected.member.occurrence)
    let manner ← predicate.predicate.lexicalMannerEdges
    let occurrence ← predicate.predicate.predicateOccurrence
    return (input.name,⟨s.record.site,input.owner.id,event,
      .qualifiedCondition person occurrence target (chosen ++ manner)⟩)
  let source ← located.certify (inputs.map (·.owner))
  checkLocatedConditionBindings located.plan inputs (inputs.map (·.owner)) demands
  return ⟨source,demands⟩

private def AscribedAction.eligibilityUsing {name : Lean.Name} {Result : Type}
    (a : AscribedAction s)
    (compile : Hit s name → Except ConditionError (LocatedConditionPlan s Result))
    (root : Hit s name) (event : T) (person : ObjectId) :
    Except Failure (ConditionDemands T Result) := do
  let actual ← root.cursor.ascribedActionFor a.predicate a.position.nominal
  unless actual.position.holder.id == a.position.holder.id &&
      actual.position.nominal.id == a.position.nominal.id do throw .wrongSource
  let some parts := root.cursor.children | throw .invalidTree
  let .ok located := compile root | throw .wrongSource
  let plan := located.plan
  let input ← a.position.holder.holderInput
  let key ← a.qualifiedHolder event person
  let groups ← (parts.filter (·.node.row.grammar.adjunction)).mapM
    (fun scope => scope.circumstanceDemands event person)
  let keys := (input,key) :: groups.flatten
  unless conditionBindingShape plan keys && keys.all (fun (_,key) => key.site == s.record.site) do throw .wrongSource
  let anchors ← located.inputs.mapM fun operand => do
    if operand.name == input then return a.position.holder
    let [(_,fact)] := keys.filter (fun pair => pair.1 == operand.name) | throw .wrongSource
    if fact.occurrence == operand.owner.id then return operand.owner
    if fact.occurrence == operand.binding.id then return operand.binding
    throw .wrongSource
  let source ← located.certify anchors
  checkLocatedConditionBindings plan located.inputs anchors keys
  return ⟨source,keys⟩

def AscribedAction.eligibilityDemands {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) :
    Except Failure (ConditionDemands T) :=
  a.eligibilityUsing Hit.conditionPlan root event person

def ConditionDemands.evaluateChecked [DecidableEq T] (d : ConditionDemands T)
    (force : FactStatus) (facts : Observations T) : Except Failure FactStatus := do
  let plan ← d.sourcePlan.bind d.demands
  return force.and (plan.evaluate facts)

/-- Legacy status-only projection; authoritative judgments use the checked
result and distinguish a malformed binding from absent observations. -/
def ConditionDemands.evaluate [DecidableEq T] (d : ConditionDemands T)
    (force : FactStatus) (facts : Observations T) : FactStatus :=
  (d.evaluateChecked force facts).toOption.getD .undetermined

/-- A relative clause group qualifying a particular concrete nominal
referent. Source subject roles stay within each actual relative clause;
the enclosing predicate's actor is never substituted for the referent. -/
structure LocativeCondition (s : Selected db key) (T : Type) where
  private mk ::
  marker : Cursor s
  nominal : Cursor s
  region : ObjectId
  event : DatedOccurrenceKey T
  classification : FactKey (DatedOccurrenceKey T)
  conditions : ConditionDemands (DatedOccurrenceKey T)

private def namedAdpositionalScope (scopes : List (Cursor s))
    (role : ObjectId) : Except Failure (Cursor s × Cursor s) := do
  let rows := scopes.filterMap fun scope => do
    let (marker,body) ← scope.adposition .obl
    if marker.node.row.grammar.slot == some (.participant role) then some (marker,body)
    else none
  let [row] := rows | throw (if rows.isEmpty then .missingEvidence else .conflict)
  return row

private def PredicateContent.namedDistributedScope (frame : PredicateContent s)
    (role : ObjectId) : Except Failure (Cursor s × Cursor s) :=
  namedAdpositionalScope frame.distributed role

/-- The location is read from the actual shared locative adposition and the
exact relative group qualifying its nominal object. Only the original
condition compiler decides conjunction, alternatives and uncertainty. -/
def PredicateContent.locativeCondition {name : Lean.Name} (frame : PredicateContent s)
    (root : Hit s name) (event : DatedOccurrenceKey T) (region : ObjectId) :
    Except Failure (LocativeCondition s T) := do
  let (marker,nominal) ← frame.namedDistributedScope ⟨"role.location"⟩
  let (head,attachments) ← nominal.nominalStructure
  let [relative] := attachments | throw .conflict
  unless relative.id == root.id && relative.node.row.grammar.dependency == some .acl do
    throw .wrongSource
  let governor ← head.objectOccurrence
  let frames ← relative.relativePredications
  let .ok located := root.conditionPlan | throw .invalidTree
  let inputs := located.inputs
  unless !inputs.isEmpty && inputs.length == frames.length do throw .missingEvidence
  let demands ← inputs.mapM fun input => do
    let [clause] := frames.filter (fun clause => clause.clause.id == input.owner.id &&
      clause.predicate.id == input.binding.id) | throw .wrongSource
    unless clause.subject.isSome && clause.modifiers.isEmpty do throw .missingEvidence
    let (source,subjectQualifications,objectQualifications) ← sourceClauseUsing clause.clause.id
      clause.predicate clause.subject clause.object clause.obliques Cursor.qualifiedConditionObject true
    let manner ← clause.predicate.lexicalMannerEdges
    return (input.name,⟨s.record.site,input.owner.id,event,
      .nominalPredicateCondition region governor.asReference .acl source
        (subjectQualifications ++ objectQualifications ++ manner)⟩)
  let source ← located.certify (inputs.map (·.owner))
  checkLocatedConditionBindings located.plan inputs (inputs.map (·.owner)) demands
  return ⟨marker,nominal,region,event,
    ⟨s.record.site,head.id,event,.qualifiedMembership region governor []⟩,⟨source,demands⟩⟩

structure LocalPropertyDemand (T : Type) where
  kind : FactKey (DatedOccurrenceKey T)
  property : FactKey (DatedOccurrenceKey T)

/-- A relative property with a locative referent must belong to an actual
argument of this predicate. Its deictic place must point back to the same
source location; a matching label or another region cannot establish it. -/
def LocativeCondition.propertyDemand (context : LocativeCondition s T)
    (frame : PredicateContent s) (property : Cursor s) (object : ObjectId) :
    Except Failure (LocalPropertyDemand T) := do
  let (marker,nominal) ← frame.namedDistributedScope ⟨"role.location"⟩
  unless marker.id == context.marker.id && nominal.id == context.nominal.id do throw .wrongSource
  let args := frame.object.toList ++ (frame.obliques.filterMap fun scope =>
    (scope.adposition .obl).map Prod.snd)
  let [arg] := args.filter (fun arg => arg.node.start ≤ property.id && property.id ≤ arg.id)
    | throw .missingEvidence
  let (head,attachments) ← arg.nominalStructure
  let [modifier] := attachments.filter (fun modifier =>
    modifier.node.start ≤ property.id && property.id ≤ modifier.id) | throw .wrongSource
  unless modifier.predicativeAdjectiveModifier do throw .wrongSource
  let [relative] ← modifier.relativePredications | throw .conflict
  unless relative.predicate.id == property.id && relative.subject.isNone &&
    relative.object.isNone && relative.modifiers.all (fun mod => relative.obliques.any (·.id == mod.id))
    do throw .wrongSource
  let [place] := relative.obliques | throw .missingEvidence
  let .sameFromSource antecedent ← place.semanticMeaning (fun meaning => match meaning with
    | .referentConstraint constraint => some constraint
    | _ => none) | throw .missingEvidence
  let target ← s.syntaxEndpoint antecedent
  unless target.id == context.nominal.id do throw .wrongSource
  return ⟨⟨s.record.site,head.id,context.event,.qualifiedMembership object (← head.objectOccurrence) []⟩,
    ⟨s.record.site,property.id,context.event,.relation object (← property.objectId) context.region⟩⟩

def LocalPropertyDemand.evaluate [DecidableEq T] (d : LocalPropertyDemand T)
    (facts : Observations (DatedOccurrenceKey T)) : FactStatus :=
  (d.kind.read facts).and (d.property.read facts)

/-- A nonstatutory basis is independently observed for this concrete
governing action and object. It is not a statutory authorization, nor a
classification of the document/actor as the basis itself. -/
def PredicateContent.circumstantialBasisDemand (frame : PredicateContent s)
    (event : DatedOccurrenceKey T) (subject : ObjectId) :
    Except Failure (FactKey (DatedOccurrenceKey T)) := do
  -- The actual local adverbial basis is a role of this predicate, not
  -- automatically a distributive condition of the surrounding clauses.
  -- Preserve original distributed bases and count each occurrence once.
  let localScopes := frame.roleNodes.filter fun scope =>
    scope.node.row.grammar.dependency == some .advmod &&
      !frame.distributed.any (·.id == scope.id)
  let (_,body) ← namedAdpositionalScope (frame.distributed ++ localScopes) ⟨"role.basis"⟩
  let some name := body.node.row.input | throw .missingEvidence
  let binding ← query s name
  let (head,_) ← body.nominalStructure
  unless binding.id == head.id do throw .wrongSource
  let (target,qualifications) ← body.qualifiedConditionObject
  return ⟨s.record.site,body.id,event,.qualifiedCondition subject
    (← frame.predicate.predicateOccurrence) target qualifications⟩

/-- The same actual grouped condition supplies the source observations and
prunes only resolved subgroups. The external rule force is not a source atom. -/
def AscribedAction.assessEligibility {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] : Except Failure ConditionAssessment := do
  let d ← a.eligibilityUsing Hit.assessmentConditionPlan root event person
  let bound ← d.sourcePlan.bind d.demands
  let report := bound.evaluate facts
  let status := force.and report.status
  return {report with status, pending := if status == .undetermined then report.pending else []}

/-- Return the selected ascribed position only when its actual conditional plan is established. -/
def AscribedAction.conclusion {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] :
    Except Failure (Except FactStatus (Position s)) := do
  let d ← a.eligibilityDemands root event person
  -- Eligibility's existing plan already includes declared exception scope.
  let bound ← d.sourcePlan.bind d.demands
  let rule : CnLaw.RulePair.Rule (Observations T) (Position s) FactStatus :=
    ⟨fun observed => force.and (bound.evaluate observed),fun _ => .negated,a.position⟩
  return rule.conclusion facts

theorem AscribedAction.conclusion_status {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] (d : ConditionDemands T)
    (h : a.eligibilityDemands root event person = .ok d)
    (bound : CompiledCondition (Observations T))
    (checked : d.sourcePlan.bind d.demands = .ok bound) :
    (a.conclusion root event person force facts).map (fun answer => answer.toOption.isSome) =
      .ok (force.and (bound.evaluate facts) == .established) := by
  unfold AscribedAction.conclusion
  rw [h]
  simp only [bind, Except.bind, checked]
  change (Except.ok ((match (force.and (bound.evaluate facts)).and .established with
    | .established => (Except.ok a.position : Except FactStatus (Position s))
    | status => .error status).toOption.isSome) : Except Failure Bool) =
      .ok (force.and (bound.evaluate facts) == .established)
  rw [FactStatus.and_established]
  cases force.and (bound.evaluate facts) <;> rfl


/-- Shared holder and any recognized source circumstances, with no invented
actor or discarded adjunct. -/
def AscribedAction.holderEligibility {name : Lean.Name} (a : AscribedAction s)
    (root : Hit s name) (event : T) (person : ObjectId) (force : FactStatus)
    (facts : Observations T) [DecidableEq T] : Except Failure FactStatus := do
  let d ← a.eligibilityDemands root event person
  d.evaluateChecked force facts

/-- The ascribed holder's intransitive activity is observed independently
of eligibility; the actual person is supplied by the case. -/
def AscribedAction.intransitiveConduct (a : AscribedAction s) (event : T)
    (person : ObjectId) : Except Failure (FactKey T) := do
  unless a.subject.isNone && a.object.isNone && a.modifiers.isEmpty do throw .wrongSource
  return ⟨s.record.site,a.predicate.id,event,.performance person (← a.predicate.objectId) (.object person)⟩

/-- A named condition may be the governing predicate itself, with a real
oblique rather than a direct object. Share the existing clause occurrence
and exact nominal-edge projection; retain the actual source role. -/
def Cursor.clauseObservationDemand (owner : Cursor s) (event : T) : Except Failure (FactKey T) := do
  let frame ← owner.owningPredicateContent
  unless frame.distributed.all (fun c => frame.obliques.any (·.id == c.id)) do throw .missingEvidence
  -- Strict projection rejects unrepresented nominal oblique qualifications
  -- while reading the actual oblique members once.
  let (clause,subjectQualifications,objectQualifications) ← sourceClauseUsing owner.id frame.predicate
    frame.subject frame.object frame.obliques Cursor.qualifiedConditionObject true
  return ⟨s.record.site,frame.predicate.id,event,.clauseObservation clause subjectQualifications objectQualifications none⟩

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

/-- The selected procedure is an actual legal-basis adjunct of this
operation, with one real relative prescription of the nominal procedure.
The law, prescribing predicate, procedure, actor and object stay separate. -/
def PredicateContent.procedureDemand (frame : PredicateContent s) (basis : Cursor s)
    (event : T) : Except Failure (FactKey T) := do
  unless frame.obliques.any (·.id == basis.id) do throw .wrongSource
  let some (marker,body) := basis.adposition .obl | throw .wrongSource
  let meaning ← marker.semanticMeaning (fun m => match m with | .legalBasis kind => some kind | _ => none)
  unless meaning == .sourceRequired do throw .wrongSource
  let (head,attached) ← body.nominalStructure
  let [relative] := attached | throw .missingField
  let [predicate] ← relative.relativePredications | throw .conflict
  let (prescription,authorityQualifications,objectQualifications) ← predicate.qualifiedSourceOccurrence
  unless prescription.subject.isSome && prescription.object.isNone && predicate.modifiers.isEmpty &&
      prescription.obliques.isEmpty && objectQualifications.isEmpty do throw .wrongSource
  let procedure ← head.objectOccurrence
  let subject ← frame.subject.mapM Cursor.qualifiedConditionObject
  let target ← frame.object.mapM Cursor.qualifiedConditionObject
  let evidence : SourceProcedureCompliance := ⟨basis.id,marker.id,prescription,authorityQualifications,
    procedure,← frame.predicate.predicateOccurrence,subject.map Prod.fst,(subject.map Prod.snd).getD [],
    target.map Prod.fst,(target.map Prod.snd).getD []⟩
  return ⟨s.record.site,basis.id,event,.procedureCompliance evidence⟩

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

/-- A causal qualification of an actual noun requires an explicit causal
link and two actual predicate projections. No claimant, legal violation
or loss is inferred from temporal sequence or from a matching word. -/
def Cursor.causalQualificationDemand (holder : Cursor s) (event : T) :
    Except Failure (FactKey T) := do
  let (head,attachments) ← holder.nominalStructure
  let [relative] := attachments | throw .missingField
  let [focal] ← relative.relativePredications | throw .conflict
  unless focal.subject.isNone && focal.obliques.isEmpty do throw .wrongSource
  let [cause] := focal.modifiers | throw .missingField
  let some (marker,_) := cause.adposition .advcl | throw .wrongSource
  let linking ← marker.semanticMeaning (fun m => match m with | .linking link => some link | _ => none)
  unless linking == .cause do throw .wrongSource
  let [supporting] ← cause.clausalModifierPredications | throw .conflict
  unless supporting.modifiers.isEmpty && supporting.obliques.isEmpty do throw .wrongSource
  let some actors := supporting.subject | throw .missingEvidence
  let subjects ← actors.nominalGroupQualifications
  let some object := supporting.object | throw .missingField
  let (supportingObject,supportingQualifiers) ← object.qualifiedConditionObject
  let some loss := focal.object | throw .missingField
  let (focalObject,focalQualifiers) ← loss.qualifiedConditionObject
  let focalPredicate ← match focal.predicate.predicateOccurrence with
    | .ok occurrence => pure occurrence
    | .error _ => do
      -- Actual source-only predicate: no declaration or unresolved identity
      -- is invented merely because its lexical source has no legal object.
      let leaf := focal.predicate
      unless leaf.node.children.isEmpty && leaf.node.row.grammar.category == .lex .VERB &&
          leaf.node.row.value.isNone && leaf.node.row.grammar.references.all (fun link => match link with | .term _ => true | _ => false) do
        throw .missingEvidence
      pure ⟨leaf.id,none⟩
  let actual : SourceCausalLink := ⟨marker.id,← supporting.predicate.predicateOccurrence,subjects,
    supportingObject,supportingQualifiers,focalPredicate,← head.objectOccurrence,focalObject,focalQualifiers⟩
  return ⟨s.record.site,marker.id,event,.causalLink actual⟩

/-- Read the actual local predicate's lexical manner modifiers once per
predication; these are separate from the nominal target qualifiers. -/
private def Predication.mannerOccurrences (frame : Predication s) :
    Except Failure (List SourceObjectOccurrence) := do
  return (← frame.predicate.lexicalMannerEdges true).map (·.member)

/-- Read an actual role on the constituent itself, not a role inherited
from its lexical head or an unrelated descendant. -/
private def Cursor.declaredParticipantRole (c : Cursor s) (role : ArgumentStructure.ThetaRole) : Bool :=
  (c.node.row.value.getD []).filterMap (fun binding => match binding.meaning with
    | some (.participantRole r) => some r | _ => none) == [role]

private def BoundTarget.nominalAgents {Frame : Type} (target : BoundTarget s Frame) : List (Cursor s) :=
  target.nominalAttachments.filter (fun attachment => attachment.declaredParticipantRole .agent)

private def Cursor.referenceMembers (nominal : Cursor s) :
    Except Failure (List (SourceObjectOccurrence ObjectRef × List (SourceQualificationOccurrence ObjectRef))) := do
  let groups ← nominal.nominalGroupReferenceQualifications
  let rows ← groups.mapM fun member => do
    unless member.head.identity != .unidentified && member.qualifiers.relative.isEmpty &&
      member.qualifiers.nominal.all (fun edge => edge.referring.isNone && edge.member.identity != .unidentified) do
      throw .missingEvidence
    return (member.head,member.qualifiers.nominal)
  unless !rows.isEmpty do throw .missingEvidence
  return rows

private def nominalThemes (frame : Predication s) :
    Except Failure (Option (List (SourceObjectOccurrence ObjectRef × List (SourceQualificationOccurrence ObjectRef)))) := do
  if frame.subject.declaredParticipantRole .theme then
    return some (← frame.subject.referenceMembers)
  return none

/-- The existing nominal reader emits each direct member followed by its
actual nested qualification edges. Split these checked edges by their same
source governor, so a different member of an actor group cannot become a
premise of this actor's participation. -/
private def nominalAgentGroups (patient : SourceObjectOccurrence) (attachment : Cursor s)
    (edges : List (SourceQualificationOccurrence ObjectRef)) :
    Except Failure (List (SourceObjectOccurrence ObjectRef × List (SourceQualificationOccurrence ObjectRef))) := do
  let mut groups := []
  for edge in edges do
    if edge.governor == patient.occurrence && edge.attachment == attachment.id && edge.relation == .nmod then
      unless edge.member.identity != .unidentified do throw .missingEvidence
      groups := (edge.member,[edge]) :: groups
    else
      let (member,prior) :: rest := groups | throw .wrongSource
      unless prior.any (fun parent => parent.member.occurrence == edge.governor) do throw .wrongSource
      groups := (member,prior ++ [edge]) :: rest
  unless !groups.isEmpty do throw .missingEvidence
  return groups.reverse

private def BoundTarget.participationUsing {Frame : Type} [TargetFrame s Frame] (target : BoundTarget s Frame)
    (op : SourcePredicateOccurrence) (actors : List (SourceObjectOccurrence ObjectRef)) (event : T)
    (beneficiary : Option ObjectId) (manners : List SourceObjectOccurrence)
    (condition : Option (OwnedNominalCondition s) := none)
    (preparedThemes : Option (List (SourceObjectOccurrence ObjectRef × List (SourceQualificationOccurrence ObjectRef))) := none) : Except Failure (List (FactKey T)) := do
  if target.hasCollectiveNominalAttachment then throw .missingEvidence
  let patient ← target.head.objectOccurrence
  let subject := TargetFrame.subject (s := s) target.frame
  let agentScope ← if subject.any (fun actor => actor.declaredParticipantRole .theme) then do
    let [attachment] := target.nominalAgents | throw .wrongSource
    unless attachment.node.row.grammar.adjunction &&
        attachment.node.row.grammar.dependency == some .nmod && condition.isNone do throw .wrongSource
    pure (some attachment)
  else pure none
  let mut qualifications : List (SourceQualificationOccurrence ObjectRef) := []
  let mut relatives := []
  let mut selectedAgents : Option (Nat × List (SourceObjectOccurrence ObjectRef × List (SourceQualificationOccurrence ObjectRef))) := none
  for attachment in target.nominalAttachments do
    if condition.any (fun verified => verified.owns target.head.id attachment.id) then continue
    if agentScope.any (fun scope => scope.id == attachment.id) then
      let parts ← nominalQualificationEdgesUsing Cursor.referenceOccurrence
        (attachment.id - attachment.node.start + 1) patient.occurrence attachment
      unless parts.relative.isEmpty && parts.nominal.all (fun edge => edge.referring.isNone && edge.member.identity != .unidentified) do
        throw .missingEvidence
      let groups ← nominalAgentGroups patient attachment parts.nominal
      selectedAgents := some (qualifications.length,groups)
    else if attachment.node.row.grammar.dependency == some .acl then
      for clause in ← attachment.relativePredications do
        relatives := relatives ++ [← clause.relativeQualification]
    else
      let edges ← nominalQualificationEdges (attachment.id - attachment.node.start + 1) patient.occurrence attachment condition
      qualifications := qualifications ++ edges.map SourceQualificationOccurrence.asReference
  let groups := if relatives.isEmpty then [[]] else relatives.map (fun q => [q])
  if agentScope.isSome then
    let some (position,agents) := selectedAgents | throw .missingEvidence
    let themes ← match preparedThemes with
      | some rows => pure rows
      | none => do
        let some actor := subject | throw .wrongSource
        actor.referenceMembers
    unless !themes.isEmpty do throw .missingEvidence
    return groups.flatMap fun clause => themes.flatMap fun (theme,themeQualifiers) =>
      agents.map fun (actor,agentQualifiers) =>
        ⟨s.record.site,theme.occurrence,event,.participation {
          predicate := op, subject := theme, role := .thematic .agent,
          participant := actor, target := theme,
          nominalQualifications := qualifications.take position ++ agentQualifiers ++ qualifications.drop position ++ themeQualifiers,
          beneficiary, relative := clause, manner := manners, nominalAction := some patient }⟩
  unless actors.all (·.identity != .unidentified) do throw .missingEvidence
  return groups.flatMap fun clause => actors.map fun actor => ⟨s.record.site,target.member.id,event,.participation {
    predicate := op, subject := actor, role := .grammaticalSubject,
    participant := actor, target := patient.asReference, nominalQualifications := qualifications,
    beneficiary, relative := clause, manner := manners }⟩

/-- The ordinary conditional matrix owns one actual grammatical actor
and a single marked subordinate condition. Do not infer control from any
other nearby subject or another independent clause. -/
private def Cursor.directConditionalScope (root : Cursor s) :
    Option (Cursor s × Cursor s × Cursor s) := do
  let scope ← root.conditionalBody
  let parts ← root.children
  let [actor] := parts.filter (·.node.row.grammar.dependency == some .nsubj) | none
  return (actor,scope.body,scope.condition)

/-- A marked condition on an actual verb or its grouped patient is an
observation of that action, not membership in the patient's nominal
category. Reuse the same participation projection including relative
clauses, source qualifications and manners. -/
private def ConditionInput.directParticipation (input : ConditionInput s)
    (siblings : List (ConditionInput s)) (actor branch : Cursor s)
    (event : T) (person : ObjectId) : Except Failure (FactKey T) := do
  let frame ← branch.directConditionalContent
  unless frame.subject.isNone && frame.distributed.isEmpty && frame.obliques.isEmpty do
    throw .wrongSource
  let targets ← frame.targets
  let selected ← if input.owner.id == branch.id && input.binding.id == frame.predicate.id then do
      let [target] := targets | throw .conflict
      pure target
    else do
      let some obj := frame.object | throw .missingField
      let some group := obj.projectedGroup | throw .wrongSource
      unless obj.node.start ≤ input.owner.id && input.owner.id ≤ obj.id &&
        group.members.length > 1 &&
        targets.length == (siblings.filter (fun other => includes obj other.owner || other.owner.id == obj.id)).length do
        throw .wrongSource
      let belongs := fun (target : BoundTarget s (PredicateContent s)) (other : ConditionInput s) =>
        other.binding.id == target.head.id &&
          [target.member.id,target.head.id].contains other.owner.id
      for target in targets do
        let [_] := siblings.filter (belongs target) | throw .conflict
      let [target] := targets.filter (fun target => belongs target input) | throw .wrongSource
      pure target
  let actual ← (← actor.nominalHead).referenceOccurrence
  let op ← frame.predicate.predicateOccurrence
  let manners := (← frame.predicate.lexicalMannerEdges true).map (·.member)
  let [key] ← selected.participationUsing op [actual] event none manners | throw .conflict
  let .participation role := key.role | throw .wrongSource
  return ⟨s.record.site,input.owner.id,event,.actorParticipation person role⟩

/-- A marked adverbial condition with an overt concrete subject observes
that subject's own event, even when its object is genuinely unexpressed.
The governing case actor remains distinct from the embedded subject. A
class reference or an absent/competing subject cannot supply a concrete
participant here. No object or thematic agency is inferred. -/
private def Cursor.explicitSubjectClauseDemand (root : Cursor s) (input : ConditionInput s)
    (event : T) (person : ObjectId) : Except Failure (Option (FactKey T)) := do
  let some parts := root.children | throw .invalidTree
  let scopes := parts.filter fun part =>
    let g := part.node.row.grammar
    g.adjunction && g.dependency == some .advcl &&
      part.node.start ≤ input.owner.node.start && input.owner.id ≤ part.id
  if scopes.isEmpty then return none
  let [scope] := scopes | throw .conflict
  let some localParts := scope.children | throw .invalidTree
  let subjects := localParts.filter (·.node.row.grammar.dependency == some .nsubj)
  if subjects.isEmpty then return none
  let [subject] := subjects | throw .conflict
  let [clause] ← scope.adverbialPredications | throw .conflict
  unless clause.subject.any (·.id == subject.id) &&
      input.binding.id == clause.predicate.id &&
      [scope.id,clause.predicate.id].contains input.owner.id do throw .wrongSource
  if (← clause.sourceObject).isSome then return none
  let [matrix] := parts.filter (fun p =>
    let g := p.node.row.grammar
    g.category == .lex .VERB && !g.adjunction && g.dependency.isNone) | throw .conflict
  let [actor] := parts.filter (·.node.row.grammar.dependency == some .nsubj) | throw .conflict
  let frame ← matrix.owningPredicateContent
  unless frame.subject.any (·.id == actor.id) && frame.predicate.id != clause.predicate.id do throw .wrongSource
  let (actual,subjectQualifications,objectQualifications) ← clause.qualifiedSourceOccurrence
  let some participant := actual.subject | throw .missingField
  unless actual.object.isNone && objectQualifications.isEmpty do throw .wrongSource
  let governance : SourceClausalGovernance :=
    ⟨← frame.predicate.predicateOccurrence,.advcl,.grammaticalSubject,
      participant.asReference,subjectQualifications,participant.identity,person⟩
  -- The concrete participant in this required observation is the source's
  -- actual declared individual, not a finding that it approved anything.
  return some ⟨s.record.site,input.owner.id,event,
    .clauseObservation actual subjectQualifications objectQualifications (some governance)⟩

/-- Read one operand through the ordinary source geometry. Both the
one-occurrence binder and composite case evidence use this single reader. -/
def LocatedConditionPlan.ordinaryDemand (located : LocatedConditionPlan s) (root : Cursor s)
    (input : ConditionInput s) (event : T) (person : ObjectId) : Except Failure (FactKey T) := do
  let inputs := located.inputs
  unless inputs.any (fun actual => actual.name == input.name && actual.owner.id == input.owner.id &&
      actual.binding.id == input.binding.id) && root.node.start ≤ input.owner.node.start &&
      input.owner.id ≤ root.id do throw .wrongSource
  if let some observed ← root.explicitSubjectClauseDemand input event person then
    return observed
  if let some (actor,_,condition) := root.directConditionalScope then
    let some parts := condition.children | throw .invalidTree
    let branches := parts.filter (fun part =>
      part.node.row.grammar.category == .lex .VERB && !part.node.row.grammar.adjunction &&
      part.node.row.grammar.dependency.isNone &&
      (includes part input.owner || part.id == input.owner.id))
    match branches with
    | [branch] =>
      return ← input.directParticipation inputs actor branch event person
    | [] => pure ()
    | _ => throw .conflict
  return ← input.observationDemand inputs event person
/-- A complete actual source condition binds every selected operand once.
Ordinary direct verbal members of an explicitly conditional clause share
only its actual matrix actor. Other existing independent source readers
retain their original binding and failure behaviour. -/
def LocatedConditionPlan.conditionDemands (located : LocatedConditionPlan s) (root : Cursor s)
    (event : T) (person : ObjectId) : Except Failure (ConditionDemands T) := do
  let inputs := located.inputs
  unless inputs.all (fun input => root.node.start ≤ input.owner.node.start &&
      input.owner.id ≤ root.id) do throw .wrongSource
  let demands ← inputs.mapM fun input =>
    return (input.name,← located.ordinaryDemand root input event person)
  let source ← located.certify (inputs.map (·.owner))
  checkLocatedConditionBindings located.plan inputs (inputs.map (·.owner)) demands
  return ⟨source,demands⟩

def Hit.locatedConditionDemands {name : Lean.Name} (root : Hit s name)
    (event : T) (person : ObjectId) : Except Failure (ConditionDemands T) := do
  let .ok located := root.conditionPlan | throw .invalidTree
  located.conditionDemands root.cursor event person

def FactKey.conditionEventSource (key : FactKey T) : Nat :=
  match key.role with
  | .qualifiedCondition _ predicate .. => predicate.occurrence
  | .actorParticipation _ evidence => evidence.predicate.occurrence
  | .adjunctObservation predicate _ => predicate.predicate.occurrence
  | .nominalPredicateCondition _ _ _ clause _ => clause.predicate.occurrence
  | .clauseObservation clause .. => clause.predicate.occurrence
  | _ => key.occurrence


/-- Read the existing source qualification requirements. The selected
antecedent's type is checked before comparing independent concrete case
bindings. No referent condition is inferred from the lexical text. -/
private def FactKey.caseReferents (key : FactKey (DatedOccurrenceKey T)) :
    Except Failure (List (SourceObjectOccurrence ObjectRef × Lean.Name)) := do
  let edges ← match key.role with
    | .qualifiedMembership _ _ qualifications =>
      qualifications.filterMap (fun edge => edge.referring.map (fun constraint => (edge.member,constraint))) |> pure
    | .nominalPredicateCondition _ _ _ clause _ => do
      let rows ← clause.obliques.mapM fun oblique =>
        oblique.referring.mapM fun constraint => do
          let [member] := oblique.members.filter (·.occurrence == constraint.1) | throw .wrongSource
          return (member,constraint)
      pure rows.flatten
    | _ => pure []
  edges.mapM fun (member,marker,constraint) => do
    let .sameFromSource name := constraint | throw .wrongSource
    unless marker == member.occurrence do throw .wrongSource
    return (member,name)

/-- One checked ordinary condition observation, projected by the same
source reader for every composite case and competing interpretation. -/
structure ScopedOrdinaryRead (T : Type) where
  private mk ::
  prototype : FactKey (DatedOccurrenceKey T)
  status : FactStatus
  eventSources : List Nat
  participantSources : List Nat
  observations : List (FactKey (ScopedObservationInstance T))

private def SourceCaseContext.readSourceFact [DecidableEq T]
    (context : SourceCaseContext T) (selected : Selected db key)
    (prototype : FactKey (DatedOccurrenceKey T))
    (facts : Observations (ScopedObservationInstance T)) : Except Failure (ScopedOrdinaryRead T) := do
  context.validate selected.record.site
  unless prototype.site == selected.record.site && prototype.instanceId == context.assessment do throw .wrongSource
  let referents ← prototype.caseReferents
  let rows ← referents.mapM fun (member,name) => do
    let (expected,antecedent,status) ← context.sameSourceReferentRead selected member.occurrence name
    unless member.identity == expected do throw .wrongSource
    return (member.occurrence,antecedent,status)
  let references := FactStatus.all (rows.map (·.2.2))
  let participants := rows.flatMap fun row => [row.1,row.2.1]
  let (actorSources,authority) ← match prototype.role with
    | .clauseObservation _ _ _ (some governance) =>
      if governance.participantRole == .grammaticalSubject then do
        let .object expected := governance.participant.identity | throw .missingEvidence
        unless governance.concreteParticipant == expected && governance.concreteRecipient == context.person do
          throw .wrongSource
        let status := (context.participantAt governance.participant.occurrence).map
          (fun actual => FactStatus.ofBool (actual == expected)) |>.getD .undetermined
        pure ([governance.participant.occurrence],status)
      else pure ([],.established)
    | _ => pure ([],.established)
  let gate := references.and authority
  let source := prototype.conditionEventSource
  let some event := context.eventAt source |
    return ⟨prototype,gate.and .undetermined,[source],participants ++ actorSources,[]⟩
  let key : FactKey (ScopedObservationInstance T) :=
    ⟨prototype.site,prototype.occurrence,context.instanceFor event,prototype.role⟩
  return ⟨prototype,gate.and (key.readCondition facts),[source],participants ++ actorSources,[key]⟩

/-- The actual ordinary source interpreter owns the operand, then the
common case reader selects its concrete event and required referents. -/
def LocatedConditionPlan.readScopedOrdinary [DecidableEq T]
    (located : LocatedConditionPlan s) (root : Cursor s) (operand : ConditionInput s)
    (context : SourceCaseContext T) (facts : Observations (ScopedObservationInstance T)) :
    Except Failure (ScopedOrdinaryRead T) := do
  let prototype ← located.ordinaryDemand root operand context.assessment context.person
  unless prototype.occurrence == operand.owner.id do throw .wrongSource
  context.readSourceFact s prototype facts

/-- The same selected-condition certificate authenticates the prototypes
before the ordinary formula consumes their independently scoped statuses. -/
structure PreparedScopedConditions (T : Type) where
  private mk ::
  certificate : SourceConditionPlan
  reads : List (Lean.Name × ScopedOrdinaryRead T)

def LocatedConditionPlan.prepareScopedOrdinary [DecidableEq T]
    (located : LocatedConditionPlan s) (root : Cursor s) (context : SourceCaseContext T)
    (facts : Observations (ScopedObservationInstance T)) : Except Failure (PreparedScopedConditions T) := do
  context.validate s.record.site
  let reads ← located.inputs.mapM fun operand =>
    return (operand.name,← located.readScopedOrdinary root operand context facts)
  let certificate ← located.certify (located.inputs.map (·.owner))
  let _ ← certificate.bind (reads.map fun (name,read) => (name,read.prototype))
  return ⟨certificate,reads⟩

def PreparedScopedConditions.evaluate (program : PreparedScopedConditions T) (force : FactStatus) : FactStatus :=
  force.and (program.certificate.plan.evaluate fun name =>
    ((program.reads.lookup name).map (·.status)).getD .undetermined)

def PreparedScopedConditions.eventSources (program : PreparedScopedConditions T) : List Nat :=
  program.reads.flatMap (fun row => row.2.eventSources)

def PreparedScopedConditions.participantSources (program : PreparedScopedConditions T) : List Nat :=
  program.reads.flatMap (fun row => row.2.participantSources)

/-- The independently qualified prospective object is observed through
the very same source/actor/event/relative-referent reader. No performance
of the matrix predicate is implied. -/
def PredicateContent.readScopedNominalRelativeConditions [DecidableEq T]
    (frame : PredicateContent s) (context : SourceCaseContext T)
    (facts : Observations (ScopedObservationInstance T)) : Except Failure (List (ScopedOrdinaryRead T)) := do
  let prototypes ← frame.nominalRelativeConditionDemands context.assessment context.person
  prototypes.mapM fun prototype => context.readSourceFact s prototype facts

/-- Select the actual matrix predicate, modality, actors and affected
objects. The verb cannot borrow the condition or operator of another
clause. Every named operand must belong to the marked condition. -/
def Hit.conditionalPredicateFrame {name : Lean.Name} (root : Hit s name)
    (verb : Cursor s) : Except Failure (PredicateContent s) := do
  let some (actor,body,condition) := root.cursor.directConditionalScope | throw .wrongSource
  let some parent := verb.parent? | throw .wrongSource
  unless parent.id == body.id do throw .wrongSource
  let frame ← verb.predicateContentFor none
  let some modal := frame.modal | throw .missingField
  let some modalParent := modal.parent? | throw .wrongSource
  unless modalParent.id == body.id && modal.normativeOperator &&
      frame.subject.any (·.id == actor.id) do throw .wrongSource
  let .ok located := root.conditionPlan | throw .wrongSource
  unless !located.inputs.isEmpty && located.inputs.all (fun input => includes condition input.owner) do
    throw .wrongSource
  return frame

/-- Ordinary normative effect from the checked actual matrix and the
same compiler's typed observations. An absent fact is not a contrary
fact; no effect is returned unless the source-bound condition is established. -/
def Hit.conditionalPredicateRule {name : Lean.Name} (root : Hit s name)
    (verb : Cursor s) [DecidableEq T] (event : T) (person : ObjectId)
    (force : FactStatus) :
    Except Failure (RulePair.Rule (Observations T) (PredicateContent s) FactStatus) := do
  let frame ← root.conditionalPredicateFrame verb
  let demands ← root.locatedConditionDemands event person
  let bound ← demands.sourcePlan.bind demands.demands
  return bound.toRule frame (fun _ => [force])

/-- Arbitrary observations satisfy the very same compiled source plan;
this is not a table of enumerated case combinations. -/
theorem Hit.conditionalPredicateRule_active {name : Lean.Name} (root : Hit s name)
    (verb : Cursor s) [DecidableEq T] (event : T) (person : ObjectId) (force : FactStatus)
    (frame : PredicateContent s) (demands : ConditionDemands T)
    (bound : CompiledCondition (Observations T))
    (rule : RulePair.Rule (Observations T) (PredicateContent s) FactStatus)
    (geometry : root.conditionalPredicateFrame verb = .ok frame)
    (source : root.locatedConditionDemands event person = .ok demands)
    (checked : demands.sourcePlan.bind demands.demands = .ok bound)
    (built : root.conditionalPredicateRule verb event person force = .ok rule)
    (facts : Observations T) :
    rule.activeStatus facts = force.and (demands.plan.evaluate fun field =>
      ((demands.demands.lookup field).map (·.readCondition facts)).getD .undetermined) := by
  simp only [Hit.conditionalPredicateRule,geometry,source] at built
  change ((fun a => a.toRule frame (fun _ => [force])) <$>
    demands.sourcePlan.bind demands.demands) = Except.ok rule at built
  rw [checked] at built
  change Except.ok (bound.toRule frame (fun _ => [force])) = Except.ok rule at built
  have exactRule := Except.ok.inj built
  subst rule
  rw [bindConditionObservations_exact demands.plan demands.demands bound
    (demands.sourcePlan.bind_exact demands.demands bound checked)]
  exact FactStatus.and_established _

/-- Successful construction and arbitrary observations give precisely
the selected normative effect, or the exact unresolved/adverse status. -/
theorem Hit.conditionalPredicateRule_conclusion {name : Lean.Name} (root : Hit s name)
    (verb : Cursor s) [DecidableEq T] (event : T) (person : ObjectId) (force : FactStatus)
    (frame : PredicateContent s) (demands : ConditionDemands T)
    (bound : CompiledCondition (Observations T))
    (rule : RulePair.Rule (Observations T) (PredicateContent s) FactStatus)
    (geometry : root.conditionalPredicateFrame verb = .ok frame)
    (source : root.locatedConditionDemands event person = .ok demands)
    (checked : demands.sourcePlan.bind demands.demands = .ok bound)
    (built : root.conditionalPredicateRule verb event person force = .ok rule)
    (facts : Observations T) :
    rule.conclusion facts = (match force.and (demands.plan.evaluate fun field =>
      ((demands.demands.lookup field).map (·.readCondition facts)).getD .undetermined) with
      | .established => .ok frame
      | status => .error status) := by
  have active := root.conditionalPredicateRule_active verb event person force frame demands bound
    rule geometry source checked built facts
  simp only [Hit.conditionalPredicateRule,geometry,source] at built
  change ((fun a => a.toRule frame (fun _ => [force])) <$>
    demands.sourcePlan.bind demands.demands) = Except.ok rule at built
  rw [checked] at built
  change Except.ok (bound.toRule frame (fun _ => [force])) = Except.ok rule at built
  have exactRule := Except.ok.inj built
  unfold RulePair.Rule.conclusion
  rw [active, ← exactRule]
  rfl

/-- Source-bound target observations use the same member and scope
projection for strict and subjectless predications. Typed lexical adjuncts
and explicitly named source roles enter this evidence interface. -/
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
  let themes ← nominalThemes target.frame
  let actors ← if themes.isSome then pure [] else
    (← target.frame.subjectMembers).mapM fun c => do (← c.nominalHead).referenceOccurrence
  let manners ← target.frame.mannerOccurrences
  target.participationUsing op actors event beneficiary manners none themes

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
  let themes ← nominalThemes frame
  let actors ← if themes.isSome then pure [] else
    (← frame.subjectMembers).mapM fun c => do (← c.nominalHead).referenceOccurrence
  let manners ← frame.mannerOccurrences
  unless frame.distributed.isEmpty do throw .missingEvidence
  return (← (← frame.targets).mapM (fun target => target.participationUsing op actors event beneficiary manners none themes)).flatten

/-- A whole identity must be stated on the clause itself. The ordinary
nominal/lexical head projection is intentionally not an identity fallback
for a complete event. An explicit source alias or exported reference is
allowed, but a descendant projection alone is not. -/
private def Cursor.explicitClausalIdentity (clause : Cursor s) :
    Except Failure SourceObjectOccurrence := do
  let actual := clause.node.row
  unless actual.value.isSome || actual.grammar.references.any (fun link => match link with
    | .alias .. | .exported _ => true
    | _ => false) do throw .missingEvidence
  clause.objectOccurrence

/-- The identity of a real clausal argument is carried by the actual
clause. An inner lexical action or object cannot stand for it. -/
def Cursor.wholeClausalArgument (verb : Cursor s) (role : UD.DepRel) :
    Except Failure SourceObjectOccurrence := do
  let frames ← verb.embeddedComplement role
  let some first := frames.head? | throw .missingField
  unless frames.all (fun f => f.clause.id == first.clause.id) do throw .conflict
  first.clause.explicitClausalIdentity

/-- The same nominal group projection retains a classified actor as a
category, without turning its classification identity into an individual.
Nominal qualification keys still require verified concrete nominal edges. -/
private def Cursor.participatingActors (actor : Cursor s) :
    Except Failure (List (SourceObjectOccurrence ObjectRef × List SourceQualificationOccurrence)) := do
  let members ← actor.referenceMembers
  members.mapM fun (member,edges) => do
    let some concrete := edges.mapM SourceQualificationOccurrence.objectOnly | throw .missingEvidence
    return (member,concrete)

/-- Observe each actual commanded or otherwise governed clausal argument
under one actual matrix event and its overt thematic actor. No lexical
subject is invented for a clause whose recipient is left implicit.
The keys concern issuance/content, not performance of the commanded acts
or legal competence of the issuer. -/
structure GovernedClauseSource where
  clause : SourceClauseOccurrence
  subjectQualifications : List SourceQualificationOccurrence
  objectQualifications : List SourceQualificationOccurrence

/-- The existing clausal-governance reader's source geometry, independent
of whether actual issuance, receipt or performance has been observed. -/
structure ClausalGovernanceSource (s : Selected db key) where
  private mk ::
  governor : SourcePredicateOccurrence
  role : UD.DepRel
  participant : SourceObjectOccurrence ObjectRef
  participantQualifications : List SourceQualificationOccurrence
  contents : List GovernedClauseSource

def PredicateContent.clausalGovernanceSource (frame : PredicateContent s)
    (role : UD.DepRel) : Except Failure (ClausalGovernanceSource s) := do
  unless frame.object.isNone && frame.obliques.length == 1 do throw .wrongSource
  let [thematic] ← frame.thematicTargets .agent | throw .conflict
  let some (attachment,_,_) := thematic.thematic | throw .wrongSource
  unless frame.distributed.all (·.id == attachment.id) do throw .wrongSource
  let [(participant,qualifications)] ← thematic.member.participatingActors | throw .conflict
  let governor ← frame.predicate.predicateOccurrence
  let content ← frame.predicate.embeddedComplement role
  unless !content.isEmpty do throw .missingField
  let contents ← content.mapM fun clause => do
    let (source,subjectQualifications,objectQualifications) ← clause.qualifiedSourceOccurrence
    unless source.subject.isNone do throw .wrongSource
    return (⟨source,subjectQualifications,objectQualifications⟩ : GovernedClauseSource)
  return ⟨governor,role,participant,qualifications,contents⟩

def ClausalGovernanceSource.demands (source : ClausalGovernanceSource s)
    (event : T) (issuer recipient : ObjectId) : List (FactKey T) :=
  let governance : SourceClausalGovernance :=
    ⟨source.governor,source.role,.thematic .agent,source.participant,source.participantQualifications,issuer,recipient⟩
  source.contents.map fun clause =>
    ⟨s.record.site,clause.clause.predicate.occurrence,event,.clauseObservation
      clause.clause clause.subjectQualifications clause.objectQualifications (some governance)⟩

def PredicateContent.clausalGovernanceDemands (frame : PredicateContent s)
    (role : UD.DepRel) (event : T) (issuer recipient : ObjectId) :
    Except Failure (List (FactKey T)) := do
  return (← frame.clausalGovernanceSource role).demands event issuer recipient

private def PredicateContent.wholeClausalParticipation (frame : PredicateContent s)
    (role : UD.DepRel) (event : T) (beneficiary : Option ObjectId) :
    Except Failure (List (FactKey T)) := do
  unless frame.object.isNone && frame.distributed.isEmpty && frame.obliques.isEmpty do throw .wrongSource
  let actual ← frame.predicate.wholeClausalArgument role
  let some actor := frame.subject | throw .missingEvidence
  let actors ← actor.participatingActors
  let op ← frame.predicate.predicateOccurrence
  return actors.map fun (subject,qualifications) => ⟨s.record.site,actual.occurrence,event,.participation {
    predicate := op, subject, participant := subject, role := .grammaticalSubject,
    target := actual.asReference, nominalQualifications := qualifications.map SourceQualificationOccurrence.asReference, beneficiary, clausalRole := some role }⟩

/-- Common evidence entry for an ordinary transitive predicate or for
one explicitly bound patient of a clausal complement. The actual matrix
operation, actor category, embedded subject and each alternative content
remain distinct; no clausal subject is presumed a patient by its position. -/
def PredicateContent.participationDemands (frame : PredicateContent s) (event : T)
    (beneficiary : Option ObjectId := none) : Except Failure (List (FactKey T)) := do
  if frame.object.isSome then
    return ← (← frame.transitive).participationDemands event beneficiary
  let some parent := frame.predicate.parent? | throw .wrongSource
  let whole := [UD.DepRel.ccomp,.xcomp].filter fun role =>
    (parent.role role).any (fun clause => clause.explicitClausalIdentity.toOption.isSome)
  match whole with
  | [role] => return ← frame.wholeClausalParticipation role event beneficiary
  | [] => pure ()
  | _ => throw .conflict
  unless frame.distributed.isEmpty && frame.obliques.isEmpty && frame.modal.isSome do throw .missingEvidence
  let some actor := frame.subject | throw .missingEvidence
  let actors ← actor.participatingActors
  let op ← frame.predicate.predicateOccurrence
  let clauses ← frame.predicate.clausalComplement
  unless !clauses.isEmpty do throw .missingField
  let rows ← clauses.mapM fun p => do
    let some patient := p.subject | throw .missingEvidence
    unless patient.declaredParticipantRole .patient && p.modifiers.isEmpty do throw .wrongSource
    let (content,patientQualifications,objectQualifications) ← p.qualifiedSourceOccurrence
    let some subject := content.subject | throw .missingEvidence
    return actors.map fun (actual,actorQualifications) =>
      (⟨s.record.site,p.predicate.id,event,.participation {
        predicate := op,subject := actual,role := .grammaticalSubject,participant := actual,
        target := subject.asReference,nominalQualifications :=
          (actorQualifications ++ patientQualifications ++ objectQualifications).map SourceQualificationOccurrence.asReference,
        beneficiary,clausalContent := some content}⟩ : FactKey T)
  return rows.flatten

/-- This observation reads the actual controlled action, not the fact
that the governing verb was stated. Missing, competing or another
occasion's evidence has the usual FactKey semantics. -/
def DirectControl.performanceDemand (control : DirectControl s) (event : T) : Except Failure (FactKey T) := do
  let (subject,qualifications) ← control.subject.qualifiedConditionObject
  let evidence : DirectControlPerformance := ⟨← control.governor.predicateOccurrence,
    ← control.action.predicateOccurrence,subject,qualifications,control.modal.map (·.id)⟩
  return ⟨s.record.site,control.action.id,event,.controlledPerformance evidence⟩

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
    | .participation evidence => evidence.subject == subject.asReference
    | _ => false
  let mut paths := []
  for method in methods do
    let predicate ← method.predicate.predicateOccurrence
    let some scope := method.preposition.parent? | throw .invalidTree
    unless method.distributed.all (fun d => method.obliques.any (·.id == d.id)) do
      throw .wrongSource
    let contexts ← method.obliques.mapM fun contextScope => do
      let g := contextScope.node.row.grammar
      unless g.adjunction && g.dependency == some .obl &&
          contextScope.node.start ≥ method.complement.node.start && contextScope.id ≤ method.complement.id do
        throw .wrongSource
      let some (marker,nominal) := contextScope.adposition .obl | throw .wrongSource
      let (head,edges) ← nominal.qualifiedConditionObject
      return ⟨contextScope.id,marker.id,head,edges⟩
    let context : FactKey T := ⟨s.record.site,scope.id,event,.instrumentalControl {
      governor,method := predicate,subject,attachment := scope.id,marker := method.preposition.id,contexts}⟩
    let targets ← method.targets
    let some parent := method.predicate.parent? | throw .invalidTree
    let some parts := parent.children | throw .invalidTree
    let manners ← (parts.filter fun c => c.node.row.grammar.dependency == some .advmod &&
        !c.node.row.grammar.adjunction).mapM fun c => do
      unless c.node.children.isEmpty && c.node.row.grammar.category == .lex .ADV do throw .wrongSource
      c.objectOccurrence
    for target in targets do
      let performance ← target.participationUsing predicate [subject.asReference] event none manners
      paths := paths ++ performance.map (context,·)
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
    let target ← evidence.targetObject
    return (target.identity,report)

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
  let source ← scope.statutorySource
  unless source.provision.isSome do throw .missingEvidence
  let targets ← frame.targets
  let mut members := []
  for target in targets do
    -- The basis is separately represented; the nominal qualifiers are
    -- retained in the same actual target projection, not adposition scopes.
    let keys ← target.participationDemands event
    for key in keys do
      let .participation evidence := key.role | throw .wrongSource
      let some actor := evidence.subject.objectOnly | throw .missingEvidence
      let some actual := evidence.targetObject | throw .missingEvidence
      let some qualifiers := evidence.objectQualifications | throw .missingEvidence
      let source : SourcePredicationEvidence := {
        subject := some actor, predicate := evidence.predicate,
        target := actual, qualifications := qualifiers }
      let basis ← scope.adjunctObservationKey source event
      members := members ++ [⟨key,basis⟩]
  return ⟨kind,members⟩


/-- The qualification of the concrete beneficiary is a separate source
question from the conduct of any provider. Without an explicit body no
membership relation is manufactured. -/
inductive BeneficiaryScope (T : Type) where
  | classOnly (classification : FactKey T)
  | conditioned (assessment : ConditionDemands T ConditionAssessment)

private def Cursor.beneficiaryScope (scope : Cursor s) (event : T)
    (person : ObjectId) : Except Failure (BeneficiaryScope T × Option (OwnedNominalCondition s)) := do
  let head ← scope.nominalHead
  let .ok compiled := scope.assessmentConditionPlan | throw .wrongSource
  let some located := compiled | do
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
  let plan := located.plan
  unless conditionBindingShape plan keys && keys.all (fun (_,key) => key.site == s.record.site) do throw .wrongSource
  let anchors ← located.inputs.mapM fun operand => do
    let [(_,fact)] := keys.filter (fun pair => pair.1 == operand.name) | throw .wrongSource
    if fact.occurrence == operand.owner.id then return operand.owner
    if fact.occurrence == operand.binding.id then return operand.binding
    throw .wrongSource
  let source ← located.certify anchors
  checkLocatedConditionBindings plan located.inputs anchors keys
  return (.conditioned ⟨source,keys⟩, some ⟨head,modifier⟩)

/-- The actual oblique recipient condition and independently sourced
qualified act remain separate. One matching recipient never establishes
all subject matter qualifications. -/
structure RecipientDemand (T : Type) where
  private mk ::
  eligibility : ConditionDemands T ConditionAssessment
  performance : List (FactKey T)

def RecipientFrame.demands (r : RecipientFrame s) (event : T) (person : ObjectId) :
    Except Failure (RecipientDemand T) := do
  let .ok compiled := r.recipients.assessmentConditionPlan | throw .wrongSource
  let some located := compiled | throw .missingEvidence
  let plan := located.plan
  let some group := r.recipients.coordination | throw .wrongSource
  unless group.modifiers.isEmpty && r.recipients.node.row.group.isSome do throw .wrongSource
  -- The selected condition compiler has already validated source order
  -- and unique inputs. A member may contribute its head and separately
  -- marked nominal qualifiers. Bind each actual input once to its member.
  let mut remaining := located.inputs.map (fun input => (input.name,input.binding.id))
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
      keys := (input,(⟨s.record.site,id,event,.qualifiedMembership person category (scope.map SourceQualificationOccurrence.asReference)⟩ : FactKey T)) :: keys
  keys := keys.reverse
  unless remaining.isEmpty && conditionBindingShape plan keys &&
      keys.all (fun (_,key) => key.site == s.record.site) do throw .wrongSource
  let anchors := located.inputs.map (·.binding)
  let source ← located.certify anchors
  checkLocatedConditionBindings plan located.inputs anchors keys
  return ⟨⟨source,keys⟩,← r.frame.participationDemands event (some person)⟩

/-- A recipient qualification is decided separately from the event's
other facets. The qualifier key contains the actual selected recipient
and predicate/target occurrences; an unrelated observation cannot answer it. -/
def RecipientDemand.qualificationReports [DecidableEq T] (d : RecipientDemand T)
    (scope : FactStatus) (actor : ObjectId) (facts : Observations T) :
    Option (List (ObjectId × FactStatus)) := do
  let bound ← (d.eligibility.sourcePlan.bind d.eligibility.demands).toOption
  let eligible := (bound.evaluate facts).status
  let groups ← d.performance.mapM fun key => do
    let .participation p := key.role | none
    let keys ← key.participationQualificationDemands
    keys.mapM fun k => do
      let .participationQualification q := k.role | none
      let applicable := match p.subject.identity with
        | .object expected => FactStatus.ofBool (expected == actor)
        | _ => .undetermined
      let member ← q.edge.member.objectOnly
      return (member.identity,scope.and (applicable.and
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
  | .conditioned plan =>
    match plan.sourcePlan.bind plan.demands with
    | .ok bound => force.and (bound.evaluate facts).status
    | .error _ => .undetermined

def BeneficiaryScope.assessment [DecidableEq T] (scope : BeneficiaryScope T)
    (force : FactStatus) (facts : Observations T) : Option ConditionAssessment := do
  let .conditioned plan := scope | none
  let bound ← (plan.sourcePlan.bind plan.demands).toOption
  let report := bound.evaluate facts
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
  let actors ← (← frame.subjectMembers).mapM fun c => do (← c.nominalHead).referenceOccurrence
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
  let direct : FactKey T := ⟨s.record.site,head.id,event,.qualifiedMembership provider category (qualifiers.flatten.map SourceQualificationOccurrence.asReference)⟩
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
    return ⟨input,⟨s.record.site,sourceHead.id,event,.applicability source.law (source.provision.map .named) op provider category⟩,[],none⟩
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
  let subject ← (← a.position.holder.nominalHead).referenceOccurrence
  let some group := body.projectedGroup | throw .missingEvidence
  unless group.modifiers.isEmpty do throw .missingEvidence
  group.members.mapM fun member => do
    let participant ← (← member.nominalHead).referenceOccurrence
    unless subject.identity != .unidentified && participant.identity != .unidentified do throw .missingEvidence
    return ⟨s.record.site,member.id,event,.participation {
      predicate, subject, role := .thematic role, participant, target := target.asReference,
      nominalQualifications := qualifications.flatten.map SourceQualificationOccurrence.asReference, beneficiary := some person }⟩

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
/-- An explicit exception is a separate scope, not an opposite normative
effect. The actual subject, triggering conduct, statutory relative clause and
concrete case remain independent source/evidence identities. -/
structure StatutoryExceptionDemand (s : Selected db key) (T : Type) where
  private mk ::
  event : DatedOccurrenceKey T
  holder : ObjectId
  holderClass : ObjectRef
  premiseSource : SourceConditionPlan
  premiseDemand : Lean.Name × FactKey (DatedOccurrenceKey T)
  exceptionPlan : CompiledCondition Facts
  exceptionInput : Lean.Name
  legalMarker : Nat
  law : ObjectId
  operation : ObjectId
  matter : SourceObjectOccurrence
  whole : FactKey (DatedOccurrenceKey T)

def StatutoryExceptionDemand.premise (d : StatutoryExceptionDemand s T) := d.premiseSource.plan

structure StatutoryExceptionCitation (T : Type) where
  authority : FactKey (DatedOccurrenceKey T)
  applicability : FactKey (DatedOccurrenceKey T)

/-- A cited provision is a concrete, registered source question. Its
nonapplicability cannot establish that no other statutory exception applies. -/
def StatutoryExceptionDemand.citation (d : StatutoryExceptionDemand s T)
    (provision : LawSource.Provision) : Except Failure (StatutoryExceptionCitation T) := do
  unless provision.registeredKey?.isSome do throw .missingEvidence
  return ⟨⟨s.record.site,d.legalMarker,d.event,.statutoryBasis d.law provision d.matter.identity⟩,
    ⟨s.record.site,d.whole.occurrence,d.event,
      .applicability d.law (some (.pinned provision)) d.operation d.event.event d.matter.identity⟩⟩

/-- Read the real exception using the original condition compiler and nominal
relative geometry. A statute specification is not itself evidence that its
exception applies to this case. -/
def PredicateContent.statutoryExceptionDemand {name : Lean.Name} (frame : PredicateContent s)
    (root : Hit s name) (event : DatedOccurrenceKey T) (holder : ObjectId) :
    Except Failure (StatutoryExceptionDemand s T) := do
  unless frame.modal.bind Cursor.modality == some .duty &&
    root.node.start ≤ frame.predicate.id && frame.predicate.id ≤ root.id do throw .wrongSource
  let some subject := frame.subject | throw .missingField
  let reference ← (← subject.nominalHead).objectReference
  unless reference != .unidentified do throw .missingEvidence
  let .ok (premisePlan,possibleException) := root.conditionScopePlans | throw .invalidTree
  let some exceptionPlan := possibleException | throw .missingEvidence
  let [premise] := premisePlan.inputs | throw .wrongSource
  let [exception] := exceptionPlan.inputs | throw .wrongSource
  unless frame.distributed.any (·.id == premise.owner.id) do throw .wrongSource
  let trigger ← premise.owner.verbalConditionDemand premise.binding event holder
  let (head,attachments) ← exception.owner.nominalStructure
  unless head.id == exception.binding.id do throw .wrongSource
  let [relative] := attachments.filter (·.node.row.grammar.dependency == some .acl) | throw .missingEvidence
  let [prescribes] ← relative.relativePredications | throw .conflict
  unless prescribes.object.isNone && prescribes.obliques.isEmpty && prescribes.modifiers.isEmpty &&
    prescribes.predicate.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) do
    throw .wrongSource
  let some source := prescribes.subject | throw .missingField
  let law ← (← source.nominalHead).objectId
  let item ← head.objectOccurrence
  -- Other nominal qualifiers are independently represented by the actual
  -- source exception occurrence; an unsupported qualifier is not dropped.
  for attachment in attachments.filter (·.id != relative.id) do
    let _ ← nominalQualificationEdges (attachment.id-attachment.node.start+1) head.id attachment
  let action ← frame.predicate.objectId
  let premiseSource ← premisePlan.certify [premise.owner]
  return ⟨event,holder,reference,premiseSource,(premise.name,trigger),exceptionPlan.plan,exception.name,
    prescribes.predicate.id,law,action,item,
    ⟨s.record.site,exception.owner.id,event,.applicability law none action event.event item.identity⟩⟩

/-- Two actual coordinated predicates can protect the lawful exercise of
the first. The passive carrier and nominal conduct remain distinct. -/
structure LawfulPassiveScope (s : Selected db key) where
  private mk ::
  positive : Predication s
  negative : Predication s
  law : Cursor s

/-- Both lexical predicates must belong to the same actual coordinated
matrix and retain the actual subject. A nearby homonymous action or legal
basis cannot qualify the negative rule. -/
def Cursor.lawfulPassiveScope (exercise receive : Cursor s) :
    Except Failure (LawfulPassiveScope s) := do
  let p ← exercise.predication
  let q ← receive.predication
  unless p.subject.id == q.subject.id && p.modality == some .power &&
      q.modality == some .prohibition && p.subject.declaredParticipantRole .theme do throw .wrongSource
  let some first := exercise.parent? | throw .missingField
  let some second := receive.parent? | throw .missingField
  let some matrix := first.parent? | throw .missingField
  unless second.parent?.any (·.id == matrix.id) &&
      first.node.row.grammar.dependency.isNone &&
      second.node.row.grammar.dependency == some .conj do throw .wrongSource
  let some parts := matrix.children | throw .invalidTree
  let hosts := parts.filter fun c => c.node.row.grammar.category == .lex .VERB &&
    !c.node.row.grammar.adjunction
  unless hosts.map (·.id) == [first.id,second.id] do throw .wrongSource
  let some firstParts := first.children | throw .invalidTree
  let [scope] := firstParts.filter fun c => c.node.row.grammar.category == .lex .ADP &&
      c.node.row.grammar.adjunction &&
      [some UD.DepRel.advmod,some .obl].contains c.node.row.grammar.dependency | throw .missingEvidence
  let legal ← scope.statutorySource
  unless legal.provision.isNone do throw .wrongSource
  return ⟨p,q,scope⟩

structure ParticipationCase (T : Type) where
  occurrence : DatedOccurrenceKey T
  holder : ObjectId
  actor : ObjectId
  deriving DecidableEq

structure LawfulPassiveDemand (T : Type) where
  private mk ::
  source : Edition.Reference
  exercise : AscribedStatutoryConduct (DatedOccurrenceKey T)
  infringement : FactKey (ParticipationCase T)
  holderClass : ObjectRef
  actorClass : ObjectRef

/-- A checked exact statutory reference belongs to the exercise, not to
the actor's interference. Selecting a protected actor class does not
assert membership, existence or that interference actually occurred. -/
def LawfulPassiveScope.demands (p : LawfulPassiveScope s) (event : DatedOccurrenceKey T)
    (holder actor : ObjectId) (actorClass : ObjectRef) (provision : LawSource.Provision) :
    Except Failure (LawfulPassiveDemand T) := do
  let basis ← p.law.statutorySource
  unless basis.provision.isNone && provision.registeredKey?.isSome do throw .wrongSource
  let .object power ← p.positive.object.nominalValueReference | throw .missingEvidence
  let action ← p.positive.predicate.objectId
  let site := s.record.site
  let lawful : AscribedStatutoryConduct (DatedOccurrenceKey T) :=
    ⟨⟨site,basis.occurrence.id,event,.statutoryBasis basis.law provision power⟩,
     ⟨site,basis.occurrence.id,event,.applicability basis.law (some (.pinned provision)) action holder power⟩,
     ⟨site,p.positive.predicate.id,event,.statutoryPerformance basis.law provision holder action power⟩⟩
  let facts ← p.negative.participationDemands (⟨event,holder,actor⟩ : ParticipationCase T) (some holder)
  let eligibleInfringements := facts.filter fun key => match key.role with
    | .participation actual => actual.role == .thematic .agent &&
        actual.participant.identity == actorClass && actual.nominalAction.isSome
    | _ => false
  let [infringement] := eligibleInfringements | throw .missingEvidence
  let .participation selected := infringement.role | throw .wrongSource
  return ⟨s.ref,lawful,infringement,selected.subject.identity,actorClass⟩

/-- The actual action has either a possessively owned matter or a directed
recipient. The same nominal qualification projection retains each concrete
or classified actor/target and all genuine relative/nominal constraints. -/
structure InstitutionalLink (s : Selected db key) where
  private mk ::
  frame : PredicateContent s
  subject : Cursor s
  actors : List (PreparedNominalMember s ObjectRef)
  targets : List (PreparedNominalMember s ObjectRef)
  matter : Option SourceObjectOccurrence

private structure InstitutionalTargetSelection (s : Selected db key) where
  owner : Cursor s
  matter : Option SourceObjectOccurrence

/-- Neither a classified institution nor a possessed work is a concrete
case observation. The same source member and possessive readers serve the
directed and owned-matter surfaces without a second author model. -/
def PredicateContent.institutionalLink (frame : PredicateContent s) :
    Except Failure (InstitutionalLink s) := do
  let some subject := frame.subject | throw .missingField
  let actors ← subject.nominalGroupReferenceQualifications
  let target : InstitutionalTargetSelection s ← match frame.object with
    | some object => do
      unless frame.obliques.isEmpty && frame.distributed.isEmpty do throw .wrongSource
      let (head,attachments) ← object.nominalStructure
      let [modifier] := attachments | throw .missingEvidence
      unless modifier.node.row.grammar.adjunction &&
        modifier.node.row.grammar.dependency == some .nmod do throw .wrongSource
      let owner ← possessiveContent modifier
      let matter ← head.objectOccurrence
      pure { owner := owner, matter := some matter }
    | none => do
      unless frame.modal.bind Cursor.modality == some .duty &&
        frame.distributed.all (fun modifier => frame.obliques.any (·.id == modifier.id)) do
        throw .wrongSource
      let [scope] := frame.obliques | throw .missingField
      let some (marker,recipient) := scope.adposition .obl | throw .wrongSource
      unless marker.binding.bind (·.meaning) == some (.participantRole .recipient) do throw .wrongSource
      pure { owner := recipient, matter := none }
  let targets ← target.owner.nominalGroupReferenceQualifications
  unless !actors.isEmpty && !targets.isEmpty &&
    (actors ++ targets).all (fun member => member.head.identity != .unidentified) do throw .missingEvidence
  return { frame := frame, subject := subject, actors := actors, targets := targets, matter := target.matter }

end CnLaw.Syntax.Static
