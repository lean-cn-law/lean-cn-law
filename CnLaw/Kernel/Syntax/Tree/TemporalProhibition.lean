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

structure TemporalProhibition (s : Selected db k) where
  private mk ::
  frame : PredicateContent s
  sourceScope : DuringEvent s
  actorClass : SourceObjectOccurrence
  jurisdiction : SourceObjectOccurrence
  contextMembers : List SourceObjectOccurrence
  targets : List (ProtectedOwner s)

/-- Require the typed temporal modifier of this exact predicate and an
actual subjectless relative clause. Control by the matrix subject is
licensed only at the direct common clause, not an arbitrary ancestor. -/
def Cursor.temporalProhibition (verb : Cursor s) : Except Failure (TemporalProhibition s) := do
  let p ← verb.predicateContentFor none
  unless p.modal.any (·.modality == some .prohibition) && p.distributed.isEmpty do throw .wrongSource
  let some actor := p.subject | throw .missingField
  let some object := p.object | throw .missingField
  let [modifier] := p.obliques | throw .missingEvidence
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
  let contextMembers ← members.mapM fun m => m.head.objectOccurrence
  unless (contextMembers.map (·.identity)).Nodup do throw .conflict
  let (actorClass,qualifiers) ← actor.nominalStructure
  let [jurisdiction] := qualifiers | throw .missingEvidence
  unless jurisdiction.node.row.grammar.dependency == some .nmod do throw .wrongSource
  let authority ← (← jurisdiction.nominalHead).objectOccurrence
  let holderKind ← actorClass.objectOccurrence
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
  return ⟨p,scope,holderKind,authority,contextMembers,protectedTargets.flatten⟩

structure ProtectedObservation (T : Type) where
  target : ObjectRef
  owner : ObjectRef
  ownerIdentity : ObjectId
  constraint : FactStatus
  membership : Option (FactKey T)
  qualifiers : List (FactKey T)
  damage : FactKey T

structure TemporalProhibitionDemand (T : Type) where
  private mk ::
  holder : FactKey T
  context : FactKey T
  reports : List (ProtectedObservation T)

private def ProtectedOwner.demand (p : ProtectedOwner s)
    (rule : TemporalProhibition s) (event : T)
    (actor other : ObjectId) (context : SourceObjectOccurrence) :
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
      pure (other,status,some (⟨s.record.site,p.owner.member.occurrence,event,
        .membership other rule.jurisdiction.identity ownerKind⟩ : FactKey T))
  let qualifiers ← p.qualifications.mapM fun qualifier => do
    let .object identity := qualifier.member.identity | throw .wrongSource
    return (⟨s.record.site,qualifier.member.occurrence,event,
      .association owner identity target⟩ : FactKey T)
  let contextPredicate ← rule.sourceScope.content.predicate.predicateOccurrence
  let predicate ← rule.frame.predicate.objectId
  let damage : FactKey T := ⟨s.record.site,p.object.occurrence,event,
    .contextualAction actor predicate contextPredicate context target owner⟩
  return ⟨p.object.identity,p.owner.member.identity,owner,refers,membership,qualifiers,damage⟩

def TemporalProhibition.demands (rule : TemporalProhibition s) (event : T)
    (actor context other : ObjectId) : Except Failure (TemporalProhibitionDemand T) := do
  let [member] := rule.contextMembers.filter (·.identity == context) | throw .outside
  let operator ← rule.sourceScope.content.predicate.objectId
  let some holder := rule.frame.subject | throw .missingField
  let membership := (⟨s.record.site,holder.id,event,
    .membership actor rule.jurisdiction.identity rule.actorClass.identity⟩ : FactKey T)
  let contextKey := (⟨s.record.site,member.occurrence,event,
    .relation actor operator context⟩ : FactKey T)
  let reports ← rule.targets.mapM fun owner => owner.demand rule event actor other member
  return ⟨membership,contextKey,reports⟩

structure ProtectedReport where
  target : ObjectRef
  owner : ObjectRef
  ownerIdentity : ObjectId
  applicable : FactStatus
  observed : FactStatus
  deriving BEq

def ProtectedReport.status (report : ProtectedReport) : FactStatus :=
  report.applicable.and report.observed

/-- The current exercise and its holder establish the scope. Independent
damage and each victim's qualifications are never interchangeable. -/
def TemporalProhibitionDemand.evaluate [DecidableEq T] (p : TemporalProhibitionDemand T)
    (scope : FactStatus) (facts : Observations T) : FactStatus × List ProtectedReport :=
  let due := scope.and ((p.holder.read facts).and (p.context.read facts))
  (due,p.reports.map fun branch =>
    let membership := (branch.membership.map (·.read facts)).getD .established
    let applicable := due.and (FactStatus.all
      (branch.constraint :: membership :: branch.qualifiers.map (·.read facts)))
    ⟨branch.target,branch.owner,branch.ownerIdentity,applicable,branch.damage.read facts⟩)

def TemporalProhibition.evaluate (rule : TemporalProhibition s) [DecidableEq T] (event : T)
    (actor context other : ObjectId) (scope : FactStatus)
    (facts : Observations T) : FactStatus × List ProtectedReport :=
  match rule.demands event actor context other with
  | .ok demands => demands.evaluate scope facts
  | .error .outside => (.negated,[])
  | .error _ => (.undetermined,[])

end CnLaw.Syntax.Static
