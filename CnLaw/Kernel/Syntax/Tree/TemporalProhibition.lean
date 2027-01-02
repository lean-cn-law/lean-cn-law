import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Qualification

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E T : Type} [DecidableEq E] {db : Registry E} {k : ProvisionId} {s : Selected db k}

/-- Every owner and qualification belongs to one actual protected nominal.
A concrete case referent is not substituted for a source category. -/
structure ProtectedOwner (s : Selected db k) where
  private mk ::
  object : SourceObjectOccurrence ObjectRef
  owner : SourceQualificationOccurrence ObjectRef
  qualifications : List (SourceQualificationOccurrence ObjectRef)

/-- One typed time scope, with the actual separately selectable objects of
its embedded event. Different scopes may have equal semantic identities. -/
structure TemporalContext (s : Selected db k) where
  private mk ::
  scope : DuringEvent s
  members : List SourceObjectOccurrence

structure TemporalProhibition (s : Selected db k) where
  private mk ::
  frame : PredicateContent s
  contexts : List (TemporalContext s)
  actorClass : SourceObjectOccurrence
  actorQualifications : List SourceQualificationOccurrence
  jurisdiction : Option SourceObjectOccurrence
  targets : List (ProtectedOwner s)

/-- Require each actual temporal modifier of this predicate, with a
subjectless relative clause directly under the common clause. The existing
DuringEvent reader supplies each source predicate and its own arguments. -/
def Cursor.temporalProhibition (verb : Cursor s) : Except Failure (TemporalProhibition s) := do
  let p ← verb.predicateContentFor none
  unless p.modal.any (·.modality == some .prohibition) do throw .wrongSource
  let some actor := p.subject | throw .missingField
  let some object := p.object | throw .missingField
  let modifiers := p.obliques ++ p.roleNodes.filter (fun c =>
    c.node.row.grammar.dependency == some .advmod &&
      c.node.row.grammar.adjunction && c.node.row.grammar.category == .lex .ADP)
  let modifiers := modifiers.mergeSort (fun a b => a.id ≤ b.id)
  unless !modifiers.isEmpty && (modifiers.map (·.id)).Nodup &&
      p.distributed.all (fun c => modifiers.any (·.id == c.id)) do throw .wrongSource
  let contexts ← modifiers.mapM fun modifier => do
    let scope ← modifier.duringEvent
    let some common := modifier.parent? | throw .invalidTree
    unless common.node.row.grammar.category == .S &&
        (common.role .nsubj).map (·.id) == some actor.id &&
        common.node.start <= verb.id && verb.id <= common.id &&
        scope.content.subject.isNone do throw .wrongSource
    let some context := scope.content.object | throw .missingField
    let members ← context.nominalSelections
    unless !members.isEmpty && members.all (fun m =>
      !m.collective && m.shared.isEmpty && m.dependents.isEmpty) do throw .missingEvidence
    let actual ← members.mapM fun m => m.head.objectOccurrence
    return (⟨scope,actual⟩ : TemporalContext s)
  let [(holderKind,holderQualifiers)] ← actor.nominalGroupQualifications | throw .missingEvidence
  -- A single direct genitival class qualifier can genuinely specify a
  -- jurisdiction, as in citizenship. Other actual qualification edges
  -- are individual facts, not an invented jurisdiction.
  let jurisdiction := match holderQualifiers with
    | [edge] => if edge.relation == .nmod && edge.governor == holderKind.occurrence
      then some edge.member else none
    | _ => none
  let targets ← object.nominalGroupReferenceQualifications
  let protectedTargets ← targets.mapM fun target => do
    unless target.qualifiers.relative.isEmpty do throw .missingEvidence
    let edges := target.qualifiers.nominal
    unless edges.all (·.governor == target.head.occurrence) do throw .wrongSource
    let (owners,qualifiers) := edges.partition (·.relation == .nmod)
    unless !owners.isEmpty && qualifiers.all (fun edge =>
      edge.relation == .amod && edge.referring.isNone) do throw .missingEvidence
    owners.mapM fun owner => do
      if owner.referring.isSome then
        unless owner.member.identity == .object holderKind.identity do throw .wrongSource
      return ({ object := target.head, owner := owner, qualifications := qualifiers } : ProtectedOwner s)
  return ⟨p,contexts,holderKind,holderQualifiers,jurisdiction,protectedTargets.flatten⟩

/-- A case picks a member of an actual temporal premise by that premise's
source occurrence. Missing choices and observations remain unknown. -/
structure TemporalEventSelection where
  period : Nat
  member : ObjectId
  deriving DecidableEq

structure TemporalScopeDemand (T : Type) where
  private mk ::
  period : Nat
  applicability : FactStatus
  observation : Option (FactKey T)
  actual : Option TemporalContextOccurrence

structure ProtectedObservation (T : Type) where
  target : ObjectRef
  owner : ObjectRef
  ownerIdentity : ObjectId
  constraint : FactStatus
  membership : Option (FactKey T)
  qualifiers : List (FactKey T)
  damage : Option (FactKey T)

structure TemporalProhibitionDemand (T : Type) where
  private mk ::
  holder : FactKey T
  contexts : List (TemporalScopeDemand T)
  reports : List (ProtectedObservation T)

/-- This is the same source member/nominal qualifier evidence contract used
by the other qualified membership readers. A jurisdiction, when explicit,
is retained. Otherwise no organization is fabricated. -/
private def TemporalProhibition.holderDemand (rule : TemporalProhibition s)
    (event : T) (person : ObjectId) (category : SourceObjectOccurrence)
    (occurrence : Nat) (qualifications : List SourceQualificationOccurrence) : FactKey T :=
  match rule.jurisdiction with
  | some authority => ⟨s.record.site,occurrence,event,
      .membership person authority.identity category.identity⟩
  | none => ⟨s.record.site,occurrence,event,.qualifiedMembership person category (qualifications.map SourceQualificationOccurrence.asReference)⟩

private def TemporalContext.demand (context : TemporalContext s) (event : T)
    (actor : ObjectId) (selection : Option TemporalEventSelection) :
    Except Failure (TemporalScopeDemand T) := do
  let period := context.scope.period.id
  let some choice := selection | return ⟨period,.undetermined,none,none⟩
  unless choice.period == period do throw .wrongSource
  let matchedMembers := context.members.filter (·.identity == choice.member)
  if matchedMembers.isEmpty then return ⟨period,.negated,none,none⟩
  let [member] := matchedMembers | throw .conflict
  let predicate ← context.scope.content.predicate.predicateOccurrence
  let some operator := predicate.identity | throw .missingEvidence
  let key : FactKey T := ⟨s.record.site,member.occurrence,event,.relation actor operator member.identity⟩
  return ⟨period,.established,some key,some ⟨period,predicate,member⟩⟩

private def ProtectedOwner.demand (p : ProtectedOwner s)
    (rule : TemporalProhibition s) (event : T)
    (actor other : ObjectId) (contexts : Option (List TemporalContextOccurrence)) :
    Except Failure (ProtectedObservation T) := do
  let .object target := p.object.identity | throw .wrongSource
  let .object ownerKind := p.owner.member.identity | throw .wrongSource
  let (owner,refers,membership) ← match p.owner.referring with
    | none => pure (ownerKind,FactStatus.established,none)
    | some (_,constraint) => do
      let status := match constraint with
        | .distinctFromDependency .nsubj => FactStatus.ofBool (actor != other)
        | .sameFromDependency .nsubj => FactStatus.ofBool (actor == other)
        | _ => .undetermined
      let ownerClass : SourceObjectOccurrence := ⟨p.owner.member.occurrence,ownerKind⟩
      -- An actor-specific adjectival qualifier does not constrain the
      -- independently selected referent. An actual jurisdiction is shared
      -- only for the same source class established by temporalProhibition.
      pure (other,status,some (rule.holderDemand event other ownerClass ownerClass.occurrence []))
  let qualifiers ← p.qualifications.mapM fun qualifier => do
    let .object identity := qualifier.member.identity | throw .wrongSource
    return (⟨s.record.site,qualifier.member.occurrence,event,
      .association owner identity target⟩ : FactKey T)
  let predicate ← rule.frame.predicate.objectId
  let damage := contexts.map fun actual =>
    (⟨s.record.site,p.object.occurrence,event,.contextualAction actor predicate actual target owner⟩ : FactKey T)
  return ⟨p.object.identity,p.owner.member.identity,owner,refers,membership,qualifiers,damage⟩

def TemporalProhibition.demands (rule : TemporalProhibition s) (event : T)
    (actor : ObjectId) (selections : List TemporalEventSelection) (other : ObjectId) :
    Except Failure (TemporalProhibitionDemand T) := do
  unless (selections.map (·.period)).Nodup && selections.all (fun c =>
      rule.contexts.any (fun scope => scope.scope.period.id == c.period)) do throw .wrongSource
  let contexts ← rule.contexts.mapM fun scope =>
    scope.demand event actor (selections.find? (·.period == scope.scope.period.id))
  let some holder := rule.frame.subject | throw .missingField
  let membership := rule.holderDemand event actor rule.actorClass holder.id rule.actorQualifications
  let actual := contexts.mapM (·.actual)
  let reports ← rule.targets.mapM fun owner => owner.demand rule event actor other actual
  return ⟨membership,contexts,reports⟩

structure ProtectedReport where
  target : ObjectRef
  owner : ObjectRef
  ownerIdentity : ObjectId
  applicable : FactStatus
  observed : FactStatus
  deriving BEq

def ProtectedReport.status (report : ProtectedReport) : FactStatus :=
  report.applicable.and report.observed

/-- All actual independent temporal scopes must hold. Source qualification
and damage are separate observations, not interchangeable evidence. -/
def TemporalProhibitionDemand.evaluate [DecidableEq T] (p : TemporalProhibitionDemand T)
    (scope : FactStatus) (facts : Observations T) : FactStatus × List ProtectedReport :=
  let contextStatus := p.contexts.map fun c =>
    c.applicability.and ((c.observation.map (·.read facts)).getD .undetermined)
  let due := scope.and ((p.holder.readCondition facts).and (FactStatus.all contextStatus))
  (due,p.reports.map fun branch =>
    let membership := (branch.membership.map (·.readCondition facts)).getD .established
    let applicable := due.and (FactStatus.all
      (branch.constraint :: membership :: branch.qualifiers.map (·.readCondition facts)))
    ⟨branch.target,branch.owner,branch.ownerIdentity,applicable,
      (branch.damage.map (·.read facts)).getD .undetermined⟩)

def TemporalProhibition.evaluate (rule : TemporalProhibition s) [DecidableEq T] (event : T)
    (actor : ObjectId) (selections : List TemporalEventSelection) (other : ObjectId)
    (scope : FactStatus) (facts : Observations T) : FactStatus × List ProtectedReport :=
  match rule.demands event actor selections other with
  | .ok demands => demands.evaluate scope facts
  | .error .outside => (.negated,[])
  | .error _ => (.undetermined,[])

end CnLaw.Syntax.Static
