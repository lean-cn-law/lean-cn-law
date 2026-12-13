import CnLaw.Semantics.Constitutional.Constitution.Personnel
import CnLaw.Semantics.Constitutional.Constitution.CommitteeLists

/-! Constitution 67(9–13), 2018 text; judicial and procuratorial clauses
were 67(11–12) in 2004. This models express competence, not a completed appointment. -/
namespace CnLaw.Semantics.Constitution.CommitteePersonnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Office where
  | cabinet (office : Personnel.Office) | militaryOtherMember
  | supervisionDeputy | supervisionMember | courtDeputy | judge | judicialCommittee | militaryCourtHead
  | procuratorDeputy | procurator | procuratorialCommittee | militaryProcuratorHead | provincialProcuratorHead
  deriving DecidableEq, Repr

inductive Basis where
  | nomination (byWhom : Personnel.Nominator)
  | submission (byWhom : Personnel.Office)
  | provincialAppointmentOrRemoval
  deriving DecidableEq, Repr

inductive Action where | decideCandidate | appointOrRemove | approveAppointmentOrRemoval
  deriving DecidableEq, Repr

structure Route where
  item : Nat
  action : Action
  basis : Basis
  recessRequired : Bool
  deriving DecidableEq, Repr

def route (edition : CommitteeLists.Edition) : Office → Option Route
  | .cabinet o =>
    if [Personnel.Office.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    then some ⟨9,.decideCandidate,.nomination .premier,true⟩ else none
  | .militaryOtherMember => some ⟨10,.decideCandidate,.nomination .militaryChair,true⟩
  | .supervisionDeputy | .supervisionMember =>
    if edition == .amended2018 then some ⟨11,.appointOrRemove,.submission .supervisionDirector,false⟩ else none
  | .courtDeputy | .judge | .judicialCommittee | .militaryCourtHead =>
    some ⟨if edition == .amended2018 then 12 else 11,.appointOrRemove,.submission .courtPresident,false⟩
  | .procuratorDeputy | .procurator | .procuratorialCommittee | .militaryProcuratorHead =>
    some ⟨if edition == .amended2018 then 13 else 12,.appointOrRemove,.submission .procuratorGeneral,false⟩
  | .provincialProcuratorHead =>
    some ⟨if edition == .amended2018 then 13 else 12,.approveAppointmentOrRemoval,.provincialAppointmentOrRemoval,false⟩

/-- Evidence concerns the specified transaction and office. The provincial
approval limb requires an underlying appointment/removal for approval; any
further submission procedures or personal qualifications require separate sources. -/
def supported (edition : CommitteeLists.Edition) (actor : OrgId) (office : Office)
    (requested : Action) (recess : FactStatus) (evidence : Basis → FactStatus) : Option FactStatus := do
  let r ← route edition office
  return FactStatus.all [.ofBool (actor == npcscOrgId && requested == r.action),
    if r.recessRequired then recess else .established, evidence r.basis]
end CnLaw.Semantics.Constitution.CommitteePersonnel
