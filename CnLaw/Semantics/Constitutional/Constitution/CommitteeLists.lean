import CnLaw.Semantics.Constitutional.Organization.Authority

/-! Constitution, Art. 65 final paragraph and Art. 67(6), in the 2004
and 2018 amended texts. The organ classes in 65 are broader than the
individual institutions named in 67(6). -/
namespace CnLaw.Semantics.Constitution.CommitteeLists

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Edition where | amended2004 | amended2018 deriving DecidableEq, Repr
inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr
inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

def incompatibleOffices : Edition → List OfficeClass
  | .amended2004 => [.administration, .adjudication, .prosecution]
  | .amended2018 => [.administration, .supervision, .adjudication, .prosecution]

/-- Membership and holding the classified office are facts about the same
person at the same time. Only the express incompatibility in Art. 65 is tested. -/
def expressIncompatibility (edition : Edition) (office : Option OfficeClass)
    (member holdsOffice : FactStatus) : FactStatus :=
  let listed := match office with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool ((incompatibleOffices edition).contains k)
  member.and (holdsOffice.and listed)

def oversightTargets : Edition → List OversightTarget
  | .amended2004 => [.stateCouncil, .militaryCommission, .supremeCourt, .supremeProcuratorate]
  | .amended2018 => [.stateCouncil, .militaryCommission, .supervisionCommission, .supremeCourt,
      .supremeProcuratorate]

def hasListedOversight (edition : Edition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target

end CnLaw.Semantics.Constitution.CommitteeLists
