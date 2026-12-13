import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年修正宪法第62条第10至16项。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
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

/-- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。 -/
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

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。 -/
def otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  (FactStatus.ofBool (some actor == orgIdOfBody .npc)).and (other.assess .negated matter)

end CnLaw.Semantics.Constitution.ListedPowers
