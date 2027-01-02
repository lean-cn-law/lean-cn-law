import tests.fixtures.authoring.syntax.NativeInstitutionalLinks

namespace CheckInstitutionalLink
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
#guard workCheck SupervisoryLeadership.article125 `leadership `leadership.lead `leadership.leadUpper
  .amended2018 ⟨"cn-nsc"⟩ ⟨"cn.action.lead"⟩ ⟨"cn.constitution.supervisoryWork"⟩
  [category "prc.local_supervision_commission"] (category "prc.supervision_organ") == some true
#guard accountabilityCheck SupervisoryAccountability.article126 `nationalAccountability `localAccountability
  `nationalAccountability.responsibility `localAccountability.responsibility .amended2018 ⟨"cn-nsc"⟩
  (category "prc.local_supervision_commission") (some (category "prc.supervision_organ")) (some immediate) == some true

end CheckInstitutionalLink
