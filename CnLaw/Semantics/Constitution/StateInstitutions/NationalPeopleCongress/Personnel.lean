import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 1982年宪法2018年修正本，第62条第四至九项与第63条第一至六项。
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。 -/
structure Power where
  actor : OrgId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

def selection (office : Office) : Power :=
  match office with
  | .premier => ⟨npcOrgId, .decideNominee, office, some .president⟩
  | .vicePremier | .stateCouncillor | .minister | .commissionDirector | .auditorGeneral | .secretaryGeneral =>
    ⟨npcOrgId, .decideNominee, office, some .premier⟩
  | .militaryMember => ⟨npcOrgId, .decideNominee, office, some .militaryChair⟩
  | .president | .vicePresident | .militaryChair | .courtPresident | .procuratorGeneral =>
    ⟨npcOrgId, .elect, office, none⟩
  | .supervisionDirector => ⟨Congress.Function.electSupervisionDirector.holder, .elect, office, none⟩

def removal (office : Office) : Power := ⟨npcOrgId, .remove, office, none⟩

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。 -/
def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment

end CnLaw.Semantics.Constitution.Personnel
