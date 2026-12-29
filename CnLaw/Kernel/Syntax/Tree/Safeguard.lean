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
  match (data.definitions.filter (·.id == id)).flatMap
      (fun d => d.meaningsAt data.readingApplies data.instant) with
  | [reading] => reading.source == site.source
  | _ => false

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
    (procedure.rule event holder scope eligible (read procedure.action [])).activeStatus facts⟩

end CnLaw.Syntax.Static
