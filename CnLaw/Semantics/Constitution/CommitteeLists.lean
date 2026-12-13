import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 2004及2018年宪法第65条末款与第67条第6项。前者列举机关类别，后者列举受监督的具体机关，两处范围不同。 -/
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

/-- 常委会成员身份和在相应机关任职须属于同一人在同一时间的事实；此处仅核验第65条明文规定的兼职限制。 -/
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
