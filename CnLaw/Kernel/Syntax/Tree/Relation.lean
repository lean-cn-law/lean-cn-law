import CnLaw.Kernel.Entity.MediatedAction
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Temporal.Edition.Prepared.Application
import CnLaw.Kernel.Entity.RelationEvidence

namespace CnLaw.Syntax.RelationClaims

def Direction.assess (direction : Direction) (forward reverse : CnLaw.Organization.FactStatus) :
    CnLaw.Organization.FactStatus :=
  match direction with
  | .oneWay => forward
  | .mutual => forward.and reverse

theorem mutual_established_iff (forward reverse : CnLaw.Organization.FactStatus) :
    Direction.assess .mutual forward reverse = .established ↔
      forward = .established ∧ reverse = .established :=
  CnLaw.Organization.FactStatus.and_eq_established_iff _ _

/-- Eligibility is separate from observing performance. Failure or uncertainty
about the rule's applicability cannot establish a failure to perform it. -/
def Direction.fulfillment (direction : Direction)
    (applicability forward reverse : CnLaw.Organization.FactStatus) :
    CnLaw.Organization.FactStatus :=
  if applicability == .established then direction.assess forward reverse else .undetermined

theorem mutual_fulfillment (applicability forward reverse : CnLaw.Organization.FactStatus) :
    Direction.fulfillment .mutual applicability forward reverse =
      if applicability == .established then forward.and reverse else .undetermined := rfl

end CnLaw.Syntax.RelationClaims

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- A source-declared class-to-class relation retains both nominal
occurrences and every attachment selected by the shared nominal traversal.
A declared class relationship is not an individual membership observation. -/
structure CopularClassEdge (s : Selected db key) where
  private mk ::
  copula : Cursor s
  subject : Cursor s
  member : NominalSelection s
  category : NominalSelection s
  memberSource : Cursor s
  categorySource : Cursor s
  system : ObjectId
  subcategory : ObjectId
  supercategory : ObjectId

/-- The selected nominal can carry a composite class binding distinct
from its lexical head. Fall back only when the actual member has no
binding, never when a conflicting or non-category binding is present. -/
private def NominalSelection.classEndpoint [DecidableEq E] (member : NominalSelection s) :
    Except Failure (Cursor s × ObjectId × ObjectId) := do
  let (source,reference) ← match member.member.objectReference with
    | .ok reference => pure (member.member,reference)
    | .error .missingEvidence =>
      if member.member.id == member.head.id then throw .missingEvidence else
        pure (member.head,← member.head.objectReference)
    | .error problem => throw problem
  let .category system category := reference | throw .wrongSource
  return (source,system,category)

/-- Project the actual class endpoints of a defining copula. Every member
must be independently selectable and expressly typed in the same
classification system; neutral identifiers and collective or unresolved
scope do not become hierarchy claims. This only describes the selected
source, and in particular does not create a dated membership fact. -/
def CopularPredication.classEdges [DecidableEq E] (p : CopularPredication s) :
    Except Failure (List (CopularClassEdge s)) := do
  unless p.copula.modality == some .definition do throw .wrongSource
  let some subject := p.subject | throw .missingField
  let members ← subject.nominalSelections
  let [category] ← p.nominal.nominalSelections | throw .conflict
  unless !members.isEmpty && members.all (!·.collective) &&
      !category.collective && category.head.id == p.head.id do throw .missingEvidence
  let (categorySource,system,supercategory) ← category.classEndpoint
  let result ← members.mapM fun member => do
    let (memberSource,actual,subcategory) ← member.classEndpoint
    unless actual == system do throw .wrongSource
    return (⟨p.copula,subject,member,category,memberSource,categorySource,system,subcategory,supercategory⟩ : CopularClassEdge s)
  unless (result.map (·.subcategory)).Nodup do throw .conflict
  return result

/-- Exact source relationship selection. It does not infer membership,
existence, an unqualified subclass claim, or a new classification system. -/
def CopularClassEdge.matches (edge : CopularClassEdge s)
    (system subcategory supercategory : ObjectId) : Bool :=
  edge.system == system && edge.subcategory == subcategory && edge.supercategory == supercategory

/-- The restrictions remain their actual source occurrences, not a
second grammar traversal or an unqualified global edge. -/
def CopularClassEdge.sourceModifiers (edge : CopularClassEdge s) :
    List (Cursor s) :=
  edge.member.shared ++ edge.member.dependents ++
    edge.category.shared ++ edge.category.dependents


/-- An overtly marked oblique agent and the affected nominal subjects
belong to the same actual predicate. Grammatical subject is not agency. -/
structure AgentivePassive (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  actor : Cursor s
  owner : Cursor s
  targets : List (Cursor s)

def Cursor.agentivePassive [DecidableEq E] (verb : Cursor s) :
    Except Failure (AgentivePassive s) := do
  let frame ← verb.predicateContentFor none
  let some subject := frame.subject | throw .missingField
  unless frame.object.isNone && frame.distributed.isEmpty do throw .wrongSource
  let [scope] := frame.obliques | throw .missingField
  let some (marker,actor) := scope.adposition .obl | throw .wrongSource
  unless marker.binding.bind (·.meaning) == some (.participantRole .agent) do throw .wrongSource
  let (authority,authorityAttachments) ← actor.nominalStructure
  unless authorityAttachments.isEmpty do throw .missingEvidence
  let members ← subject.nominalSelections
  unless !members.isEmpty && members.all (!·.collective) do throw .missingEvidence
  let bindings ← members.mapM fun member => do
    let [owner] := member.shared ++ member.dependents | throw .missingEvidence
    unless owner.node.row.grammar.dependency == some .nmod do throw .wrongSource
    let (jurisdiction,attached) ← owner.nominalStructure
    unless attached.isEmpty do throw .missingEvidence
    pure (member.head,jurisdiction)
  let some (_,jurisdiction) := bindings.head? | throw .missingEvidence
  unless bindings.all (fun (_,owner) => owner.id == jurisdiction.id) do throw .conflict
  let targets := bindings.map Prod.fst
  let identities ← targets.mapM Cursor.objectId
  unless !identities.isEmpty && identities.Nodup do throw .conflict
  return ⟨verb,authority,jurisdiction,targets⟩

/-- The event observation explicitly includes the person, action and
actual nominal target, as well as its owning institution. -/
def AgentivePassive.demand [DecidableEq E] (p : AgentivePassive s)
    (event : T) (actor person target : ObjectId) : Except Failure (FactKey T) := do
  unless (← p.actor.objectId) == actor do throw .outside
  let members ← p.targets.mapM fun c => do pure (c,← c.objectId)
  let [(member,_)] := members.filter (·.2 == target) | throw .outside
  return ⟨s.record.site,member.id,event,
    .action actor (← p.predicate.objectId) person target (← p.owner.objectId)⟩

def AgentivePassive.assess [DecidableEq E] [DecidableEq T] (p : AgentivePassive s)
    (event : T) (actor person target : ObjectId) (facts : Observations T) : FactStatus :=
  match p.demand event actor person target with
  | .ok key => key.read facts
  | .error .outside => .negated
  | .error _ => .undetermined
/-- A directed source pair keeps the actual two member occurrences and
references; a same-spelling class does not authorize an unrelated party. -/
structure ReciprocalPair where
  actor : SourceObjectOccurrence ObjectRef
  partner : SourceObjectOccurrence ObjectRef
  deriving DecidableEq

/-- A real reciprocal duty comes only from the selected predicate's typed
local modifier, modality and participants. No lexical string is interpreted
by the kernel. -/
structure ReciprocalDuty (s : Selected db key) where
  private mk ::
  frame : PredicateContent s
  marker : Cursor s
  pairs : List ReciprocalPair

private def pairMembers [DecidableEq E] (phrase : Cursor s) :
    Except Failure (List (SourceObjectOccurrence ObjectRef)) := do
  let members ← phrase.nominalSelections
  unless !members.isEmpty && members.all (fun m => !m.collective &&
      m.shared.isEmpty && m.dependents.isEmpty) do throw .missingEvidence
  let references ← members.mapM fun member => do
    let reference ← member.head.objectReference
    if reference == .unidentified then throw .missingEvidence
    return (⟨member.member.id,reference⟩ : SourceObjectOccurrence ObjectRef)
  unless (references.map (·.occurrence)).Nodup && (references.map (·.identity)).Nodup do throw .conflict
  return references

/-- An explicit partner phrase creates only subject-to-partner obligations.
Without such a phrase, separately coordinated subjects form the distinct
member pairs. A non-partner oblique cannot donate another endpoint. -/
def Cursor.reciprocalDuty [DecidableEq E] (verb : Cursor s) : Except Failure (ReciprocalDuty s) := do
  let frame ← verb.predicateContentFor none
  unless frame.modal.bind Cursor.modality == some .duty && frame.object.isNone do throw .wrongSource
  let some (marker,payload) ← frame.uniqueRoleMeaning .advmod (fun value => match value with
    | .relationDirection _ => true
    | _ => false) | throw .missingEvidence
  unless payload.meaning == some (.relationDirection .mutual) &&
      marker.node.row.grammar.category == .lex .ADV do throw .wrongSource
  let some subject := frame.subject | throw .missingField
  let actors ← pairMembers subject
  let partners ← match frame.obliques with
    | [] => pure actors
    | [phrase] => do
      let some (marker,body) := phrase.adposition .obl | throw .wrongSource
      unless marker.node.row.grammar.slot == some (.participant ⟨"role.partner"⟩) do throw .wrongSource
      pairMembers body
    | _ => throw .conflict
  let pairs := actors.flatMap fun actor => partners.filterMap fun partner =>
    if actor.occurrence == partner.occurrence then none else some (⟨actor,partner⟩ : ReciprocalPair)
  unless !pairs.isEmpty && pairs.Nodup do throw .missingEvidence
  return ⟨frame,marker,pairs⟩

/-- Scope comes from the existing verified condition compiler. The supplied
root must actually own the selected predicate, and every marked operand
must be inside one of its actual distributed clauses. A condition from a
neighboring branch cannot establish this event. -/
def ReciprocalDuty.conditionDemands [DecidableEq E] {name : Lean.Name}
    (d : ReciprocalDuty s) (root : Hit s name) (event : DatedOccurrenceKey T) (person : ObjectId) :
    Except Failure (ConditionDemands (DatedOccurrenceKey T)) := do
  root.distributedConditionDemands d.frame event person

/-- Explicitly retain the case's actual concrete participants, their source
classes, and the two independent directional performance demands. -/
structure ReciprocalCase where
  actor : ObjectId
  partner : ObjectId
  actorClass : ObjectRef
  partnerClass : ObjectRef

structure ReciprocalPerformanceDemands (T : Type) where
  forward : FactKey T
  reverse : FactKey T

structure ReciprocalReport where
  applicability : FactStatus
  forward : FactStatus
  reverse : FactStatus
  fulfillment : FactStatus
  deriving DecidableEq, BEq

/-- Both keys are the existing directional relation observation, tied to the
same selected source predicate and case. Reversing actors does not reuse a
forward fact; a second case or another source occurrence cannot answer it. -/
def ReciprocalDuty.performanceDemands [DecidableEq E] (d : ReciprocalDuty s)
    (event : DatedOccurrenceKey T) (request : ReciprocalCase) :
    Except Failure (ReciprocalPerformanceDemands (DatedOccurrenceKey T)) := do
  unless request.actor != request.partner do throw .outside
  let [_] := d.pairs.filter (fun pair => pair.actor.identity == request.actorClass &&
    pair.partner.identity == request.partnerClass) | throw .outside
  let action ← d.frame.predicate.objectId
  return ⟨⟨s.record.site,d.frame.predicate.id,event,.relation request.actor action request.partner⟩,
    ⟨s.record.site,d.frame.predicate.id,event,.relation request.partner action request.actor⟩⟩

/-- Classification, actual source condition, and the two factual directions
are separate. Unknown applicability is never treated as observed compliance. -/
def ReciprocalDuty.assess [DecidableEq E] [Hashable E] [DecidableEq T] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)] {name : Lean.Name}
    (d : ReciprocalDuty s) (root : Hit s name) (event : DatedOccurrenceKey T)
    (request : ReciprocalCase) (windows : Edition.PreparedWindowLookup E T)
    (data : RelationClaims.EvidenceAt T) (facts : Observations (DatedOccurrenceKey T)) :
    Except Failure ReciprocalReport := do
  unless data.instant == event.instant && windows.referenceInForceAt s.ref event.instant do
    throw .wrongSource
  let demands ← d.performanceDemands event request
  let scope ← d.conditionDemands root event request.actor
  let member := (data.referenceStatus request.actor request.actorClass).and
    (data.referenceStatus request.partner request.partnerClass)
  let due := scope.evaluate member facts
  let a := demands.forward.read facts
  let b := demands.reverse.read facts
  return ⟨due,a,b,RelationClaims.Direction.fulfillment .mutual due a b⟩

/-- One actual oriented relation between named source endpoints.
An object standard is one application; a descriptive assertion of
connectedness is another. Neither constitutes an observed relation,
reciprocal fulfillment or an identification of the endpoints. -/
structure OrientedRelation (s : Selected db key) where
  private mk ::
  subject : ObjectId
  relation : ObjectId
  reference : ObjectId
  orientation : CnLaw.Syntax.RelationClaims.Orientation
  predicate : Cursor s
  complement : Cursor s
  subjectSource : Cursor s
  marker : Cursor s

private def orientedRelationFrom [DecidableEq E]
    (subject verb other marker : Cursor s)
    (orientation : CnLaw.Syntax.RelationClaims.Orientation) :
    Except Failure (OrientedRelation s) := do
  let first ← subject.nominalHead
  let second ← other.nominalHead
  return ⟨← first.objectId,← verb.objectId,← second.objectId,
    orientation,verb,other,first,marker⟩

/-- Select an oriented relation expressed by the actual relative qualifier of a nominal. -/
def Cursor.relativeOrientedRelation [DecidableEq E] (object : Cursor s) : Except Failure (OrientedRelation s) := do
  let some acl ← object.nominalModifier .acl | throw .missingEvidence
  let label := acl.node.row.grammar
  unless label.category == .lex .VERB && label.adjunction do throw .wrongSource
  let some parts := acl.children | throw .invalidTree
  let [verb] := parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) | throw .wrongSource
  unless verb.node.children.isEmpty do throw .wrongSource
  let some phrase := acl.role .obl | throw .missingEvidence
  let some (_,other) := phrase.adposition .obl | throw .wrongSource
  let markers := parts.filterMap fun p => do
    let .orientation o ← p.binding.bind (·.meaning) | none
    return (p,o)
  let [(marker,direction)] := markers | throw .missingEvidence
  unless marker.node.row.grammar.category == .lex .ADV &&
      !parts.any (fun c => [some UD.DepRel.obj,some .nsubj,some .ccomp].contains
        c.node.row.grammar.dependency) do throw .wrongSource
  orientedRelationFrom object verb other marker direction

/-- Read a descriptive relation with an expressly interpreted oblique
orientation marker and its one actual reference argument. Reuse the
existing oriented-relation observation (including time and conflict
handling); do not treat a grammatical companion as a second duty. -/
def PredicateContent.orientedRelation [DecidableEq E] (frame : PredicateContent s) :
    Except Failure (OrientedRelation s) := do
  let some subject := frame.subject | throw .missingField
  unless frame.object.isNone do throw .wrongSource
  let markers := frame.obliques.filterMap fun candidate => do
    let .orientation orientation ← candidate.binding.bind (·.meaning) | none
    return (candidate,orientation)
  let [(marker,direction)] := markers | throw .missingEvidence
  let g := marker.node.row.grammar
  unless g.category == .lex .NOUN && g.dependency == some .obl &&
      !g.adjunction && marker.node.children.isEmpty do throw .wrongSource
  let [payload] ← marker.semanticPayloads | throw .conflict
  unless payload.identity.isNone && payload.referent.isNone &&
      payload.meaning == some (.orientation direction) do throw .wrongSource
  let [phrase] := frame.obliques.filter (·.id != marker.id) | throw .conflict
  unless phrase.node.row.grammar.adjunction &&
      phrase.node.row.grammar.dependency == some .obl do throw .wrongSource
  let some (_,other) := phrase.adposition .obl | throw .wrongSource
  let actual ← orientedRelationFrom subject frame.predicate other marker direction
  unless actual.subjectSource.id != (← other.nominalHead).id do throw .wrongSource
  return actual

/-- Observe the relation at its actual source-defined endpoints. -/
def OrientedRelation.assess (r : OrientedRelation s)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  r.orientation.observation (observe r.subject r.relation r.reference)
    (observe r.reference r.relation r.subject)

/-- Applicability, independent action evidence, and attainment of the
object's standard answer different questions about the selected duty. -/
structure StandardPerformance where
  due : FactStatus
  action : FactStatus
  standard : FactStatus
  deriving BEq

def Predication.standardPerformance [DecidableEq E] (p : Predication s)
    (scope : FactStatus) (actor : ObjectId)
    (performed : ObjectId → ObjectId → FactStatus)
    (present : ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) :
    Except Failure StandardPerformance := do
  unless p.modality == some .duty do throw .wrongSource
  let r ← p.object.relativeOrientedRelation
  let [subject] ← p.subjectMembers | throw .conflict
  let owner ← (← subject.nominalHead).objectId
  let action ← p.predicate.objectId
  unless p.distributed.isEmpty do throw .missingEvidence
  let due := scope.and (.ofBool (actor == owner))
  return ⟨due,due.and (performed action r.subject),
    due.and ((present r.subject).and (r.assess observe))⟩

/-- Pool both directions *before* checking agreement. An affirmative
reverse observation must not mask conflicting direct observations. -/
def OrientedRelation.assessAt (r : OrientedRelation s)
    (evidence : CnLaw.Syntax.RelationClaims.EvidenceAt T) : FactStatus :=
  let roles := fun (a b : ObjectId) => [((⟨"role.subject"⟩ : ObjectId),a),(⟨"role.reference"⟩,b)]
  let direct := roles r.subject r.reference
  let reverse := roles r.reference r.subject
  let relevant := evidence.records.filter fun row =>
    row.matchesRoles direct || (r.orientation == .symmetric && row.matchesRoles reverse)
  (({evidence with records := relevant}.answer r.relation []).map FactStatus.ofBool).getD .undetermined

/-- Compatibility names only; both relative standards and descriptive
connections use the same selected oriented relation. -/
@[deprecated OrientedRelation (since := "2027-01-01")]
abbrev ObjectStandard (selected : Selected db key) := OrientedRelation selected

@[deprecated Cursor.relativeOrientedRelation (since := "2027-01-01")]
abbrev Cursor.objectStandard [DecidableEq E] (object : Cursor s) :=
  Cursor.relativeOrientedRelation object

@[deprecated OrientedRelation.assess (since := "2027-01-01")]
abbrev ObjectStandard.assess (r : OrientedRelation s)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  OrientedRelation.assess r observe

@[deprecated OrientedRelation.assessAt (since := "2027-01-01")]
abbrev ObjectStandard.assessAt (r : OrientedRelation s)
    (evidence : CnLaw.Syntax.RelationClaims.EvidenceAt T) : FactStatus :=
  OrientedRelation.assessAt r evidence

@[deprecated OrientedRelation.subject (since := "2027-01-01")]
abbrev ObjectStandard.subject (r : OrientedRelation s) := OrientedRelation.subject r

@[deprecated OrientedRelation.relation (since := "2027-01-01")]
abbrev ObjectStandard.relation (r : OrientedRelation s) := OrientedRelation.relation r

@[deprecated OrientedRelation.reference (since := "2027-01-01")]
abbrev ObjectStandard.reference (r : OrientedRelation s) := OrientedRelation.reference r

@[deprecated OrientedRelation.orientation (since := "2027-01-01")]
abbrev ObjectStandard.orientation (r : OrientedRelation s) := OrientedRelation.orientation r

@[deprecated OrientedRelation.predicate (since := "2027-01-01")]
abbrev ObjectStandard.predicate (r : OrientedRelation s) := OrientedRelation.predicate r

@[deprecated OrientedRelation.complement (since := "2027-01-01")]
abbrev ObjectStandard.complement (r : OrientedRelation s) := OrientedRelation.complement r

/-- The selected qualifier keeps both the condition and the nominal
under which it is observed. A compound and a coordinate pair name
different dependencies, even when they have the same number of leaves. -/
structure ActionRequirement (s : Selected db key) where
  private mk ::
  modifier : Cursor s
  context : ObjectId
  property : ObjectId

private def requirement [DecidableEq E] (modifier : Cursor s) :
    Except Failure (ActionRequirement s) := do
  let some input := modifier.node.row.input | throw .missingEvidence
  let leaf := (← query s input).cursor
  let some (_,noun) := modifier.adposition .obl | throw .wrongSource
  unless modifier.node.row.grammar.dependency == some .obl && leaf.node.children.isEmpty do
    throw .wrongSource
  let context ← match ← noun.nominalModifier .compound with
    | some part => do
      unless (← noun.nominalHead).id == leaf.id do throw .wrongSource
      pure part
    | none => do
      let some coord := leaf.parent? | throw .wrongSource
      let some group := coord.coordination | throw .wrongSource
      let [first,last] := group.members | throw .conflict
      unless noun.node.start ≤ coord.id && coord.id ≤ noun.id && last.id == leaf.id &&
          (← noun.nominalHead).id == first.id do throw .wrongSource
      pure first
  return ⟨modifier,← context.objectId,← leaf.objectId⟩

/-- A concrete request cannot substitute its own participants or delete
an observed modifier. The fields are derived once from one bound target. -/
structure QualifiedAction (s : Selected db key) where
  private mk ::
  target : BoundTarget s
  actor : ObjectId
  action : ObjectId
  matter : ObjectId
  requirements : List (ActionRequirement s)

def BoundTarget.qualifiedAction [DecidableEq E] (t : BoundTarget s) :
    Except Failure (QualifiedAction s) := do
  let actor ← (← t.frame.subject.nominalHead).objectId
  let action ← t.frame.predicate.objectId
  let matter ← (← t.member.nominalHead).objectId
  let terms ← t.modifiers.mapM requirement
  if terms.isEmpty then throw .missingEvidence
  return ⟨t,actor,action,matter,terms⟩

namespace QualifiedAction

def assess (a : QualifiedAction s) (actor action matter : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  guard (actor == a.actor && action == a.action && matter == a.matter)
  return a.target.evaluate .established fun m _ _ =>
    match a.requirements.find? (·.modifier.id == m.id) with
    | some r => observe matter r.context r.property
    | none => .undetermined

theorem outside (a : QualifiedAction s) (actor action matter : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) (h : actor ≠ a.actor) :
    a.assess actor action matter observe = none := by
  simp [assess,h,guard]

theorem localEvidence (a : QualifiedAction s)
    (f g : ObjectId → ObjectId → ObjectId → FactStatus)
    (h : ∀ c k, f a.matter c k = g a.matter c k) :
    a.assess a.actor a.action a.matter f = a.assess a.actor a.action a.matter g := by
  have eq : f a.matter = g a.matter := funext fun c => funext (h c)
  simp only [assess,eq]

/-- The constituent order fixes both contextual keys, independently
of the actual values returned by an observer. -/
theorem pair (a : QualifiedAction s) (l r : ActionRequirement s)
    (hm : a.target.modifiers = [l.modifier,r.modifier])
    (hr : a.requirements = [l,r]) (hne : l.modifier.id ≠ r.modifier.id)
    (f : ObjectId → ObjectId → ObjectId → FactStatus) :
    a.assess a.actor a.action a.matter f =
      some ((f a.matter l.context l.property).and (f a.matter r.context r.property)) := by
  simp [assess, guard, BoundTarget.evaluate, hm, hr, hne, FactStatus.all,
    FactStatus.established_and, FactStatus.and_established]

def assessAt (a : QualifiedAction s) (data : RelationClaims.EvidenceAt T)
    (request : RelationClaims.ActionCase) : Option FactStatus := do
  let roles ← request.roles?
  a.assess request.actor request.action request.matter fun _ _ key =>
    if (data.reading? key).any (·.source == s.record.site.source) then
      ((data.answer key roles).map FactStatus.ofBool).getD .undetermined
    else .undetermined

end QualifiedAction

/-- A relative clause on the defined class identifies an action with
its own subject and object. The classified intermediaries are channels,
not actors of that action, and listing them proves no occurrence. -/
def Cursor.mediatedDefinition [DecidableEq E] (root : Cursor s) :
    Except Failure (LegalModel.MediatedAction ObjectRef) := do
  let some [subject,copula,objects,stop] := root.children | throw .wrongSource
  unless root.node.row.grammar.category == .S && copula.modality == some .definition &&
    subject.node.row.grammar.dependency == some .nsubj &&
    objects.node.row.grammar.dependency == some .obj &&
    stop.node.row.grammar.category == .lex .PUNCT do throw .wrongSource
  let some clause ← subject.nominalModifier .acl | throw .missingField
  let some parts := clause.children | throw .wrongSource
  let [verb] := parts.filter (·.node.row.grammar.category == .lex .VERB) | throw .conflict
  let some actor := clause.role .nsubj | throw .wrongSource
  let some target := clause.role .obj | throw .wrongSource
  unless clause.node.row.grammar.adjunction && clause.node.row.grammar.category == .lex .VERB &&
      verb.node.children.isEmpty && verb.node.row.grammar.dependency.isNone &&
      parts.all (fun c => c.id == verb.id || c.id == actor.id || c.id == target.id ||
        c.node.row.grammar.category == .lex .PART) do throw .wrongSource
  let some group := objects.coordination | throw .missingField
  let channels ← group.members.mapM fun member => do
    let ref ← member.objectReference
    if ref == .unidentified then throw .missingEvidence
    return ref
  unless channels.eraseDups == channels do throw .conflict
  return ⟨← actor.objectId,← verb.objectId,← (← target.nominalHead).objectId,channels⟩

/-- A time restriction names a separate event and its own actor, not the
recipient of the regulated conduct. -/
structure EventScope (s : Selected db key) where
  private mk ::
  source : Cursor s
  actorSource : Cursor s
  eventSource : Cursor s
  actor : ObjectId
  event : ObjectId

/-- A during-event qualifier owns its actual temporal nominal and relative
predicate. The embedded actor remains optional; this does not designate
the matrix subject or manufacture an event participant. -/
structure DuringEvent (s : Selected db key) where
  private mk ::
  scope : Cursor s
  period : Cursor s
  content : EmbeddedPredication s

/-- Both a direct temporal nominal and an adpositional temporal nominal
use the same actual attached relative-clause reader. The returned content
retains its own predicate, participants and modifiers. -/
private def duringEventContent [DecidableEq E] (phrase period : Cursor s) :
    Except Failure (DuringEvent s) := do
  let head ← period.nominalHead
  unless head.binding.bind (·.meaning) == some (.predicativeContent .duringEvent) do throw .wrongSource
  let some clause ← period.nominalModifier .acl | throw .missingField
  let [frame] ← clause.relativePredications | throw .conflict
  return ⟨phrase,head,frame⟩

/-- Direct temporal nominal adjunct; unlike the narrower legacy ADP reader,
a governed group may have actual independent qualifiers. -/
def Cursor.duringNominalEvent [DecidableEq E] (phrase : Cursor s) :
    Except Failure (DuringEvent s) := do
  let grammar := phrase.node.row.grammar
  unless grammar.category == .lex .NOUN && grammar.adjunction &&
      grammar.dependency == some .advmod do throw .wrongSource
  duringEventContent phrase phrase

def Cursor.duringEvent [DecidableEq E] (phrase : Cursor s) :
    Except Failure (DuringEvent s) := do
  let grammar := phrase.node.row.grammar
  unless grammar.category == .lex .ADP && grammar.adjunction &&
      [some UD.DepRel.advmod,some .obl].contains grammar.dependency do throw .wrongSource
  let some (_,period) := phrase.adposition .obl | throw .wrongSource
  let actual ← duringEventContent phrase period
  unless actual.content.modifiers.isEmpty && actual.content.obliques.isEmpty do throw .wrongSource
  return actual

private def eventScope [DecidableEq E] (phrase : Cursor s) : Except Failure (EventScope s) := do
  unless phrase.node.row.grammar.dependency == some .advmod do throw .wrongSource
  let actual ← phrase.duringEvent
  let some actor := actual.content.subject | throw .missingField
  unless actual.content.object.isNone do throw .wrongSource
  return ⟨phrase,actor,actual.content.predicate,← (← actor.nominalHead).objectId,← actual.content.predicate.objectId⟩
/-- An identifying subject can be an office qualified by an institution.
The direct object is separate from the recipients of the act. -/
structure DirectedAction (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  addressee : Cursor s
  kind : NKind
  actor : ObjectId
  institution : Option ObjectId
  action : ObjectId
  recipients : List ObjectId
  object : Option ObjectId
  during : Option (EventScope s)

/-- One actual directed predicate scope. The source frame is shared by the
concrete compatibility projection and category-aware qualified members.
A recipient is a marked oblique, never guessed from a target or spelling. -/
structure DirectedSource (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  addressee : Cursor s
  kind : NKind
  subject : Cursor s
  recipients : Cursor s
  target : Option (Cursor s)
  during : Option (EventScope s)

private def prepareDirectedSource [DecidableEq E] (verb subject modal : Cursor s) (target : Option (Cursor s))
    (shared : List (Cursor s)) : Except Failure (DirectedSource s) := do
  let some kind := modal.modality | throw .missingField
  unless modal.normativeOperator do throw .wrongSource
  let some host := verb.parent? | throw .invalidTree
  let some parts := host.children | throw .invalidTree
  let localOnly := parts.filter fun part =>
    let g := part.node.row.grammar
    g.adjunction && !shared.any (·.id == part.id)
  -- Only a single local predicate can take an unshared oblique.
  if !localOnly.isEmpty && parts.any (fun p => p.node.row.grammar.dependency == some .conj) then
    throw .conflict
  -- A lost distribution mark on a shared time restriction must not
  -- turn a conditional prescription into an unconditional one.
  if host.id != modal.id then
    let some governed := modal.children | throw .invalidTree
    for part in governed do
      if part.node.row.grammar.adjunction && !shared.any (·.id == part.id) then
        throw .wrongSource
  let (obliques,others) := (shared ++ localOnly).partition
    (·.node.row.grammar.dependency == some .obl)
  let [phrase] := obliques | throw .missingField
  let some (prep,group) := phrase.adposition .obl | throw .wrongSource
  unless prep.binding.bind (·.meaning) == some (.participantRole .recipient) do throw .wrongSource
  let during ← match others with
    | [] => pure none
    | [time] => some <$> eventScope time
    | _ => throw .conflict
  return ⟨verb,phrase,kind,subject,group,target,during⟩

/-- Reuse the already selected predicate frame, including actual modal,
recipient marker and distribution, rather than searching another syntax tree. -/
def PredicateContent.directedSource [DecidableEq E] (p : PredicateContent s) :
    Except Failure (DirectedSource s) := do
  let some subject := p.subject | throw .missingEvidence
  let some modal := p.modal | throw .missingField
  prepareDirectedSource p.predicate subject modal p.object p.distributed

def Activity.directedSource [DecidableEq E] (a : Activity s) : Except Failure (DirectedSource s) :=
  prepareDirectedSource a.predicate a.subject a.modal none a.distributed

def Predication.directedSource [DecidableEq E] (a : Predication s) : Except Failure (DirectedSource s) := do
  let some modal := a.modal | throw .missingField
  prepareDirectedSource a.predicate a.subject modal (some a.object) a.distributed

/-- The old concrete projection remains deliberately strict. It does not
silently convert a category, a qualified recipient or a grouped direct
object to a concrete legal relationship. -/
def DirectedSource.concrete [DecidableEq E] (source : DirectedSource s) :
    Except Failure (DirectedAction s) := do
  let group := source.recipients
  let subject := source.subject
  let target := source.target
  let members ← match group.coordination with
    | some g => pure g.members
    | none => do
      unless group.node.children.isEmpty do throw .wrongSource
      pure [group]
  let recipients ← members.mapM fun member => do
    unless member.node.children.isEmpty do throw .wrongSource
    member.objectId
  if recipients.isEmpty || recipients.eraseDups != recipients then throw .conflict
  let actor ← subject.nominalHead
  let owner ← subject.nominalOwner
  let some children := subject.children | throw .invalidTree
  unless children.all (fun c => c.id == actor.id || c.node.row.grammar.dependency == some .nmod) do
    throw .wrongSource
  let object ← match target with
    | none => pure none
    | some t => do
      unless t.node.children.isEmpty && t.node.row.grammar.dependency == some .obj do throw .wrongSource
      some <$> t.objectId
  return ⟨source.predicate,source.addressee,source.kind,← actor.objectId,owner,← source.predicate.objectId,recipients,object,source.during⟩

def PredicateContent.directedAction [DecidableEq E] (p : PredicateContent s) : Except Failure (DirectedAction s) :=
  p.directedSource >>= DirectedSource.concrete

def Activity.directedAction [DecidableEq E] (a : Activity s) : Except Failure (DirectedAction s) :=
  a.directedSource >>= DirectedSource.concrete

def Predication.directedAction [DecidableEq E] (a : Predication s) : Except Failure (DirectedAction s) :=
  a.directedSource >>= DirectedSource.concrete

/-- An activity during an event needs independent evidence of that event
for the same matter. A positive observation is not proof of applicability. -/
def DirectedAction.applicability (a : DirectedAction s) (actor recipient matter : ObjectId)
    (occurs : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  if actor != a.actor || !a.recipients.contains recipient then .negated
  else match a.during with
    | none => .established
    | some period => occurs period.actor period.event matter

def DirectedAction.performance (a : DirectedAction s) (recipient matter : ObjectId)
    (observations : RelationClaims.EvidenceAt T) : Option Bool := do
  guard (a.recipients.contains recipient)
  let reading ← observations.reading? a.action
  guard (reading.source == s.record.site.source)
  let parties : List (ObjectId × ObjectId) := match a.institution with
    | none => [(⟨"role.actor"⟩,a.actor)]
    | some owner => [(⟨"role.institution"⟩,owner),(⟨"role.office"⟩,a.actor)]
  let roles := parties ++ [(⟨"role.recipient"⟩,recipient),(⟨"role.matter"⟩,matter)]
  let rows := observations.records.filter fun row =>
    row.participants ⟨"role.object"⟩ == a.object &&
    row.participants ⟨"role.institution"⟩ == a.institution &&
    (row.participants (if a.institution.isSome then ⟨"role.actor"⟩ else ⟨"role.office"⟩)).isNone
  TemporalObjectRelation.uniqueAttributeAtFor rows roles observations.readingApplies a.action observations.instant


/-- Resolve the stated participants in their textual order, including
individual citations inside a coordinated argument. -/
def Cursor.participantIds [DecidableEq E] (argument : Cursor s) : Except Failure (List ObjectId) := do
  let members := (argument.projectedGroup.map (·.members)).getD [argument]
  let ids ← members.mapM fun member => do (← member.nominalHead).objectId
  unless ids.Nodup do throw .conflict
  return ids

/-- A finite complement has its own actor. This view covers a simple
intransitive embedded event, without importing its subject into the matrix. -/
structure ClausalAction (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  actors : List ObjectId
  action : ObjectId
  participant : ObjectId
  content : ObjectId
  kind : NKind

def Activity.clausalAction [DecidableEq E] (a : Activity s) : Except Failure (ClausalAction s) := do
  let some host := a.predicate.parent? | throw .missingField
  let some [verb,clause] := host.children | throw .wrongSource
  unless verb.id == a.predicate.id && clause.node.row.grammar.category == .S &&
      clause.node.row.grammar.dependency == some .ccomp && !clause.node.row.grammar.adjunction &&
      a.distributed.isEmpty do throw .wrongSource
  let some [actor,inner] := clause.children | throw .wrongSource
  unless inner.node.children.isEmpty && (← inner.conditionSubject).id == actor.id do throw .wrongSource
  let [participant] ← actor.participantIds | throw .conflict
  let some kind := a.modal.modality | throw .missingEvidence
  return ⟨verb,← a.subject.participantIds,← verb.objectId,participant,← inner.objectId,kind⟩

def ClausalAction.demand (c : ClausalAction s) (event : T) (office person : ObjectId) : FactKey T :=
  ⟨s.record.site,c.predicate.id,event,.action office c.action person c.content c.participant⟩

def ClausalAction.assess [DecidableEq T] (c : ClausalAction s) (event : T)
    (office person participant : ObjectId) (facts : Observations T) : FactStatus :=
  if c.actors.contains office && c.participant == participant then (c.demand event office person).read facts
  else .negated

/-- Permission conditioned on a controlled event concerning a grant.
Both objects must name the same principal. The determiner restricts the
particular exercise, independently of receipt of the grant. -/
structure DelegatedAction (s : Selected db key) where
  private mk ::
  holder : ObjectId
  principal : ObjectId
  receipt : Cursor s
  prerequisite : ObjectId
  grant : ObjectId
  action : Cursor s
  exercise : ObjectId
  target : ObjectId
  extent : ObjectId

def Predication.delegatedAction [DecidableEq E] (p : Predication s) : Except Failure (DelegatedAction s) := do
  unless p.modality == some .permission do throw .wrongSource
  let some parent := p.predicate.parent? | throw .missingField
  let some clause := parent.role .advcl | throw .missingField
  let g := clause.node.row.grammar
  unless g.category == .lex .VERB && g.adjunction && g.details.controlledSubject &&
      g.details.controlledSubjectFrom.isNone && clause.id < p.predicate.id do throw .wrongSource
  let some [receipt,grant] := clause.children | throw .wrongSource
  unless receipt.node.row.grammar.category == .lex .VERB && receipt.node.children.isEmpty &&
      receipt.node.row.grammar.dependency.isNone && grant.node.row.grammar.dependency == some .obj &&
      (parent.role .obj).map (·.id) == some p.object.id do throw .wrongSource
  let some issuer ← grant.nominalOwner | throw .missingEvidence
  unless (← p.object.nominalOwner) == some issuer do throw .wrongSource
  let some extent ← p.object.nominalModifier .det | throw .missingEvidence
  let [holder] ← p.subject.participantIds | throw .conflict
  return ⟨holder,issuer,receipt,← receipt.objectId,← (← grant.nominalHead).objectId,
    p.predicate,← p.predicate.objectId,← (← p.object.nominalHead).objectId,← extent.objectId⟩

def DelegatedAction.demands (a : DelegatedAction s) (event : T) (person mandate power : ObjectId) :
    FactKey T × FactKey T :=
  (⟨s.record.site,a.receipt.id,event,.action a.principal a.prerequisite person mandate a.grant⟩,
   ⟨s.record.site,a.action.id,event,.action mandate a.exercise power a.target a.extent⟩)

def DelegatedAction.assess [DecidableEq T] (a : DelegatedAction s) (event : T)
    (holder principal person mandate power : ObjectId) (facts : Observations T) : FactStatus :=
  if holder != a.holder || principal != a.principal then .negated else
    let (received,covered) := a.demands event person mandate power
    (received.read facts).and (covered.read facts)


/-- Resolve a unique institutional owner expressed as a possessive
or as the first component of a compound. -/
def Cursor.institutionalOwner [DecidableEq E] (c : Cursor s) : Except Failure ObjectId := do
  let [modifier] ← c.nominalDependents (fun role => role == .nmod || role == .compound)
    | throw .missingEvidence
  (← modifier.nominalHead).objectId

/-- The selected actor, action and owned target must agree before an
event observation can be used. A different meeting is a different fact. -/
def BoundTarget.performance [DecidableEq E] [DecidableEq T] (t : BoundTarget s)
    (event : T) (office action person target owner : ObjectId) (rows : Observations T) :
    Except Failure FactStatus := do
  let actual ← t.member.institutionalOwner
  let actors ← t.frame.subject.participantIds
  unless actors.contains office && (← t.frame.predicate.objectId) == action &&
      (← (← t.member.nominalHead).objectId) == target && actual == owner do return .negated
  let key : FactKey T := ⟨s.record.site,t.frame.predicate.id,event,.action office action person target owner⟩
  return key.read rows

/-- Each descriptive modifier applies to the very same matter. -/
def Predication.matterScope [DecidableEq E] [DecidableEq T] (p : Predication s)
    (matter : T) (actor : ObjectRef) (owner : ObjectId) (rows : Observations T) :
    Except Failure FactStatus := do
  let required ← p.subject.objectReference
  let some body ← p.object.nominalOwner | throw .missingEvidence
  unless actor == required && body == owner do return .negated
  let target ← (← p.object.nominalHead).objectId
  let conditions ← p.object.nominalDependents (· == .amod)
  if conditions.isEmpty then throw .missingEvidence
  let results ← conditions.mapM fun m => do
    let key : FactKey T := ⟨s.record.site,m.id,matter,.assessment body target (← m.objectId)⟩
    pure (key.read rows)
  return FactStatus.all results

/-- A caller selects actual source occurrences, not matching class labels.
Concrete parties, matter and dated event are independent factual inputs. -/
structure InstitutionalLinkCase (T : Type) where
  event : DatedOccurrenceKey T
  actorSource : Nat
  targetSource : Nat
  actor : ObjectId
  target : ObjectId
  matter : Option ObjectId

structure InstitutionalLinkReport where
  action : ObjectId
  matter : Option ObjectId
  classification : FactStatus
  relationship : FactStatus
  applicability : FactStatus
  performance : FactStatus
  deriving BEq

private def Cursor.institutionalParticipantRole (source : Cursor s) : Except Failure ObjectId := do
  let some (.participant role) := source.node.row.grammar.slot | throw .missingEvidence
  return role

private structure InstitutionalRoleConstraint where
  relation : ObjectId
  role : ObjectId

private def institutionalRoleConstraint (member : PreparedNominalMember s ObjectRef) :
    Except Failure (Option InstitutionalRoleConstraint) := do
  match member.qualifiers.nominal with
  | [] => return none
  | [edge] => do
    unless edge.governor == member.head.occurrence && edge.referring.isNone do throw .wrongSource
    let .object relation := edge.member.identity | throw .missingEvidence
    let some marker := Cursor.at? s edge.member.occurrence | throw .invalidTree
    return some ⟨relation,← marker.institutionalParticipantRole⟩
  | _ => throw .conflict

private def institutionalEvidence (data : RelationClaims.EvidenceAt T) (relation roleA roleB a b : ObjectId) :
    Except Failure FactStatus := do
  unless roleA != roleB && a != b do throw .wrongSource
  return ((data.answer relation [(roleA,a),(roleB,b)]).map FactStatus.ofBool).getD .undetermined

/-- Read either the explicitly related nominal roles or the actual
relative clause on a recipient. A relative subject is its own nominal
governor; its pronoun can only refer to the explicitly selected actor
source. Unsupported or competing constraints fail closed. -/
private def InstitutionalLink.relationship [DecidableEq E] (link : InstitutionalLink s)
    (actor target : PreparedNominalMember s ObjectRef) (request : InstitutionalLinkCase T)
    (data : RelationClaims.EvidenceAt T) : Except Failure FactStatus := do
  unless actor.qualifiers.relative.isEmpty do throw .missingEvidence
  let a ← institutionalRoleConstraint actor
  let b ← institutionalRoleConstraint target
  match target.qualifiers.relative with
  | [] =>
    match a,b with
    | none,none => return .established
    | some first,some second => do
      unless first.relation == second.relation do throw .wrongSource
      institutionalEvidence data first.relation first.role second.role request.actor request.target
    | none,some second => do
      let role ← link.subject.institutionalParticipantRole
      -- A shared subject role cannot silently choose among several hosts.
      unless link.actors.length == 1 do throw .conflict
      institutionalEvidence data second.relation role second.role request.actor request.target
    | some first,none => do
      let some selected := Cursor.at? s target.head.occurrence | throw .invalidTree
      let role ← selected.institutionalParticipantRole
      institutionalEvidence data first.relation first.role role request.actor request.target
  | [relative] => do
    unless a.isNone && b.isNone && relative.governor.occurrence == target.head.occurrence &&
      relative.attachment.node.row.grammar.dependency == some .acl do throw .wrongSource
    let frame := relative.frame
    unless frame.subject.isNone && frame.obliques.isEmpty && frame.modifiers.isEmpty do throw .wrongSource
    let some reference := frame.object | throw .missingField
    unless reference.node.row.grammar.category == .lex .PRON do throw .wrongSource
    let .sameFromSource antecedent ← reference.semanticMeaning (fun meaning => match meaning with
      | .referentConstraint constraint => some constraint
      | _ => none) | throw .missingEvidence
    let source ← s.syntaxEndpoint antecedent
    unless source.id == link.subject.id && link.actors.length == 1 do throw .wrongSource
    let some recipient := Cursor.at? s target.head.occurrence | throw .invalidTree
    institutionalEvidence data (← frame.predicate.objectId)
      (← reference.institutionalParticipantRole) (← recipient.institutionalParticipantRole)
      request.actor request.target
  | _ => throw .conflict

/-- Source authority, institution identity/classification and external
hierarchy/creation evidence are independent. Unknown or outside
classification supplies no conclusion about this legal relation, while a
verified negative relation remains distinct. Performance is separately
observed, never inferred from a legal duty or supervisory relationship. -/
def InstitutionalLink.evaluate [DecidableEq E] [Hashable E] [DecidableEq T] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)] (link : InstitutionalLink s)
    (request : InstitutionalLinkCase T) (windows : Edition.PreparedWindowLookup E T)
    (data : RelationClaims.EvidenceAt T) : Except Failure InstitutionalLinkReport := do
  unless request.actor != request.target && request.event.instant == data.instant &&
    windows.referenceInForceAt s.ref data.instant && request.matter == link.matter.map (·.identity)
    do throw .wrongSource
  let [actor] := link.actors.filter (·.head.occurrence == request.actorSource) | throw .outside
  let [target] := link.targets.filter (·.head.occurrence == request.targetSource) | throw .outside
  let classification := (data.referenceStatus request.actor actor.head.identity).and
    (data.referenceStatus request.target target.head.identity)
  let relationship ← link.relationship actor target request data
  let applicable := if classification == .established then relationship else .undetermined
  let action ← link.frame.predicate.objectId
  let performance := if applicable == .established then
      match request.matter with
      | none => .undetermined
      | some matter =>
        let actual : CnLaw.Syntax.RelationClaims.ActionCase :=
          ⟨request.event.event,request.actor,action,matter,[(⟨"role.target"⟩,request.target)]⟩
        if (data.reading? action).any (·.source == s.record.site.source) then
          ((actual.roles?.bind (data.answer action)).map FactStatus.ofBool).getD .undetermined
        else .undetermined
    else .undetermined
  return ⟨action,request.matter,classification,relationship,applicable,performance⟩

end CnLaw.Syntax.Static
