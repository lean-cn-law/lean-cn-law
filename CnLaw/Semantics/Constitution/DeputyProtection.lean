import CnLaw.Kernel.Organization

/-! Constitution, 2018-03-11 edition, Art. 74.
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm
The caller establishes NPC deputy status and an arrest or criminal trial.
This predicate reports only the protection asserted by this article.
-/
namespace CnLaw.Semantics.Constitution.DeputyProtection

open CnLaw.Organization

inductive Session where
  | sitting | recess
  deriving DecidableEq, Repr

/-- Evidence concerns permission for this particular deputy and measure. -/
def protectionApplies (session : Session) (presidium standingCommittee : FactStatus) : FactStatus :=
  match session with
  | .sitting => presidium.not
  | .recess => standingCommittee.not

end CnLaw.Semantics.Constitution.DeputyProtection
