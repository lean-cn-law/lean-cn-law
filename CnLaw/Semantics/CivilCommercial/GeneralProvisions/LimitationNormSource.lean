-- @norm-verify-advisory
import CnLawNormVerify
import CnLawNational.N.CivilCommercial.S001

namespace NormSemanticsPilot
open CnLaw

def civilCode : Snapshot :=
  ⟨"cn_03_001", "2020-05-28", CnLawNational.N.CivilCommercial.S001.items⟩

def defenseEvidence : CnLawNormVerify.EvidenceRow Bool :=
  ⟨{kind := .right, who := "义务人", what := "可以提出不履行义务的抗辩", cond := ["诉讼时效期间届满"],
    quote := "诉讼时效期间届满的，义务人可以提出不履行义务的抗辩。"}, true⟩

end NormSemanticsPilot
