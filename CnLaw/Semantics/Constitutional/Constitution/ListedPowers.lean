import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Arts. 62(10–16), Constitution as amended 2018-03-11.
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.ListedPowers
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- Competence under items 10–15 only. For item 12 the subject must actually
be a Standing Committee decision, and its impropriety must be assessed separately. -/
def listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  if some actor != orgIdOfBody .npc then .negated else
  match subject with
  | .developmentPlan | .planExecutionReport | .stateBudget | .budgetExecutionReport =>
    FactStatus.ofBool (action == .examine || action == .approve)
  | .standingCommitteeDecision =>
    (FactStatus.ofBool (action == .change || action == .revoke)).and impropriety
  | .provinceEstablishment | .autonomousRegionEstablishment | .municipalityEstablishment =>
    FactStatus.ofBool (action == .approve)
  | .sarEstablishment | .sarSystem | .warAndPeace => FactStatus.ofBool (action == .decide)

end CnLaw.Semantics.Constitution.ListedPowers
