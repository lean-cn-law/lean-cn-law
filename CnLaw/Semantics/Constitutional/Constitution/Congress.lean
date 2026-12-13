import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! 1982年宪法（2018年修正文本）第59条第一、二款、第60条第一款、第61条第一款、
第62条第七项。法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.Congress

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
inductive Function where
  | presideDeputyElection | conveneSession | electSupervisionDirector
  deriving DecidableEq, Repr

def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSupervisionDirector => npcOrgId

/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任另行核定。 -/
def ordinaryTermYears : Nat := 5

/-- 第61条第一款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

end CnLaw.Semantics.Constitution.Congress
