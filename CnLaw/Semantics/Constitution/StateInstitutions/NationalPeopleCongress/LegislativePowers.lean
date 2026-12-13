import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 2018年修正宪法第62条第1至3项及第64条。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 此处识别本条明列的职权主体。第67条另行规定常委会的监督权；议案是否属于基本法律须另行认定。 -/
def holder (_ : Function) := orgIdOfBody .npc

/-- 第64条的修宪提议与临时会议提议虽可复用比例计算，法律事件各异。首项输入指常委会实际提出修宪提议。 -/
def amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  committeeProposes || (total > 0 && deputies ≤ total && 5 * deputies ≥ total)

inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

def adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => 3 * yes ≥ 2 * total
    | .lawOrOtherBill => 2 * yes > total

end CnLaw.Semantics.Constitution.LegislativePowers
