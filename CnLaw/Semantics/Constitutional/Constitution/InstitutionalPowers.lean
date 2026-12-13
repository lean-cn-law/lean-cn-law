import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration

/-! 《中华人民共和国宪法》（1982年12月4日通过，本文取2018年3月11日修正文本）
第67条第1、4项与第89条第18项。仅建模所列职权的归属与个案授权证据。
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第67条第1项包含两项职能，第4项单列解释法律。 -/
inductive StandingCommitteeFunction where
  | interpretConstitution | superviseImplementation | interpretStatute
  deriving DecidableEq, Repr

def StandingCommitteeFunction.item : StandingCommitteeFunction → Nat
  | .interpretConstitution | .superviseImplementation => 1
  | .interpretStatute => 4

/-- 本条所列职权的行使机关。具体解释文件的通过、公布和效力另行核验。 -/
def holdsArt67Function (actor : OrgId) (_ : StandingCommitteeFunction) : Prop :=
  some actor = orgIdOfBody .standingCommittee

theorem holdsArt67Function_iff (actor : OrgId) (f : StandingCommitteeFunction) :
    holdsArt67Function actor f ↔ actor = npcscOrgId := by simp [holdsArt67Function, orgIdOfBody]

def StandingCommitteeFunction.interpretiveMatter :
    StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter
  | .interpretStatute => some .statuteMeaning
  | _ => none

theorem statutoryInterpretation_iff (f : StandingCommitteeFunction) :
    f.interpretiveMatter = some .statuteMeaning ↔ f.item = 4 := by cases f <;> decide

theorem statutoryInterpretation_competent (a : InterpretiveAuthority.InterpretiveAuthorization) :
    StandingCommitteeFunction.interpretStatute.interpretiveMatter.map (fun m =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := m }) =
      some .established := rfl

/-- 第89条第18项的一条实证路径：将既有内核对特定条款、事项、日期与地域的临时调整或
暂停适用结果接入兜底项。其余结果不能证明此项授权；其他授权路径仍须另行提供证据。 -/
def art89AdjustmentEvidence : CaseApplicability → FactStatus
  | .temporarilyAdjusted adj _ | .temporarilySuspended adj _ =>
    if (adj.grantor == npcOrgId || adj.grantor == npcscOrgId) && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

/-- 调用方提供经核定的其他职权授予证据。缺少认定保留为待定。 -/
def art89OtherPower (assessment : Option FactStatus) : FactStatus :=
  let residual : ComparisonConditions.Residual (Option FactStatus) :=
    .explicit (fun e => e.getD .undetermined)
  residual.assess .negated assessment

theorem art89OtherPower_established_iff (e : Option FactStatus) :
    art89OtherPower e = .established ↔ e = some .established := by
  cases e with
  | none => decide
  | some s => cases s <;> decide

end CnLaw.Semantics.Constitution
