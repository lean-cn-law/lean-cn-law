import CnLaw.Kernel.Organization

/-! 2018年修正宪法第74条。代表身份及逮捕或刑事审判事实由调用方核定；此处只判断本条所规定的保障。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.DeputyProtection

open CnLaw.Organization

inductive Session where
  | sitting | recess
  deriving DecidableEq, Repr

/-- 许可证据须针对本次措施及该名代表。 -/
def protectionApplies (session : Session) (presidium standingCommittee : FactStatus) : FactStatus :=
  match session with
  | .sitting => presidium.not
  | .recess => standingCommittee.not

end CnLaw.Semantics.Constitution.DeputyProtection
