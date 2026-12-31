import CnLaw.Kernel.Temporal.Edition.Prepared.Application
import CnLaw.Kernel.Syntax.Tree.Impersonal
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Entity.RelationEvidence

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} {db : Registry E} {a b : ProvisionId}
  {base : Selected db a} {ban : Selected db b}

/-- A holder can invoke a procedural safeguard before an event occurs. -/
structure Safeguard where
  holder : ObjectId
  position : NKind
  interest : ObjectId
  prohibited : ObjectId
  check : ObjectId → FactStatus

private def grounded (data : RelationClaims.EvidenceAt T) (id : ObjectId) (site : Site) : Bool :=
  (data.reading? id).any (·.source == site.source)

/-- Read a dated link between two selected clauses. The normative relation,
holder classification and occurrence are independent of the procedural steps.
A concrete interest needs separate instance evidence and is rejected here. -/
def PassivePosition.linked [DecidableEq E] (p : PassivePosition base)
    (procedure : Procedure ban) (data : RelationClaims.EvidenceAt T)
    (holder : ObjectId) (force : FactStatus := .established) :
    Except Failure (Except FactStatus Safeguard) := do
  unless base.edition == ban.edition && base.ref == ban.ref &&
      procedure.kind == .prohibition && p.relation.isNone &&
      (← (← procedure.subject.nominalHead).objectId) == p.holderClass do throw .wrongSource
  let some kind := p.modal.modality | throw .missingField
  let relation : ObjectId ← match kind with
    | .right => pure ⟨"relation.safeguards"⟩
    | .power => pure ⟨"relation.restricts"⟩
    | _ => throw .wrongSource
  let resolve := fun (answer : Option Bool) => (answer.map FactStatus.ofBool).getD .undetermined
  let scope := if grounded data p.category base.record.site &&
      grounded data procedure.action ban.record.site then
    resolve (data.answer relation [(⟨"role.interest"⟩,p.category),
      (⟨"role.prohibited-action"⟩,procedure.action),(⟨"role.holder-category"⟩,p.holderClass)])
    else .undetermined
  let eligible := resolve (data.classificationAt holder
    (.category Objects.RelationClaims.identitySystem p.holderClass))
  let status := (force.and scope).and eligible
  if status != .established then return .error status
  return .ok ⟨holder,kind,p.category,procedure.action,fun event =>
    let read := fun action roles =>
      if grounded data action ban.record.site then
        resolve (data.answer action ((⟨"role.holder"⟩,holder) :: (⟨"role.event"⟩,event) :: roles))
      else .undetermined
    let facts := (procedure.steps.zip (procedure.demands event holder)).map fun (step,_,key) =>
      (key,match step.actor with
        | .category system cls => read step.action
            [(⟨"role.authoritySystem"⟩,system),(⟨"role.authority"⟩,cls)]
        | .object org => read step.action [(⟨"role.authorityObject"⟩,org)]
        | .unidentified => .undetermined)
    match procedure.rule event holder scope eligible (read procedure.action []) with
    | .ok rule => rule.activeStatus facts
    | .error _ => .undetermined⟩

/-- A whole-exception assessment is an independently supplied legal
determination, not the absence of a matching citation. Positive exception
evidence needs a registered applicable statute; conflicting determinations
remain unknown. -/
structure StatutoryExceptionReport where
  premise : FactStatus
  exception : FactStatus
  applicability : FactStatus
  deriving BEq

def StatutoryExceptionDemand.evaluate [DecidableEq E] [Hashable E] [DecidableEq T] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)]
    {s : Selected db a} (d : StatutoryExceptionDemand s T)
    (windows : Edition.PreparedWindowLookup E T) (data : RelationClaims.EvidenceAt T)
    (citations : List LawSource.Provision) (facts : Observations (DatedOccurrenceKey T)) :
    Except Failure StatutoryExceptionReport := do
  unless data.instant == d.event.instant && windows.referenceInForceAt s.ref d.event.instant &&
    citations.Nodup do throw .wrongSource
  let cited ← citations.mapM d.citation
  let witness := cited.any (fun c => (c.authority.read facts).and (c.applicability.read facts) == .established)
  let whole := d.whole.read facts
  let exceptionStatus := if witness then
      if whole == .negated then .undetermined else .established
    else if whole == .negated then .negated else .undetermined
  let bound ← d.premiseSource.bind [d.premiseDemand]
  let premise := bound.evaluate facts
  let eligible := (data.referenceStatus d.holder d.holderClass).and premise
  let actualException := d.exceptionPlan.evaluate (fun name =>
    if name == d.exceptionInput then exceptionStatus else .undetermined)
  return ⟨eligible,actualException,if eligible == .established then actualException.not else .undetermined⟩

section LawfulPassive
structure LawfulPassiveReport where
  exercise : AscribedStatutoryReport
  interference : FactStatus
  violation : FactStatus
  deriving BEq

/-- The raw interference observation remains independent. No established
lawful exercise means no determination under this particular protection,
not a finding that the interference was lawful or did not occur. -/
def LawfulPassiveDemand.evaluate [DecidableEq T] [DecidableEq E] [Hashable E] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)] (d : LawfulPassiveDemand T)
    (windows : Edition.PreparedWindowLookup E T) (evidence : RelationClaims.EvidenceAt T)
    (lawful : Observations (DatedOccurrenceKey T))
    (events : Observations (ParticipationCase T)) : Option LawfulPassiveReport := do
  let case := d.infringement.instanceId
  guard (case.occurrence.instant == evidence.instant)
  guard (windows.referenceInForceAt d.source evidence.instant)
  let status := fun (ref : ObjectRef) (person : ObjectId) => evidence.referenceStatus person ref
  let exercise := d.exercise.evaluate (status d.holderClass case.holder) lawful
  let actual := d.infringement.read events
  return ⟨exercise,actual,if exercise.fulfilled == .established &&
    status d.actorClass case.actor == .established then actual else .undetermined⟩

end LawfulPassive

end CnLaw.Syntax.Static
