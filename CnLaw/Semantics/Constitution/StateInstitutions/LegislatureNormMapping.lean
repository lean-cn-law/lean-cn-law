-- @norm-verify-advisory
import CnLawNormVerify
import CnLaw.Semantics.Constitutional.Organization.Authority

namespace NormSemanticsPilot
open CnLaw

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第57、58条的不同记录与有方向的机关关系。通用适配器负责选取唯一吻合的证据。 -/
def legislatureRecords : List (CnLawNormVerify.EvidenceRow (OrgId × OrgId)) :=
  [⟨{kind := .definition, who := "中华人民共和国全国人民代表大会",
      what := "是最高国家权力机关；它的常设机关是全国人民代表大会常务委员会",
      quote := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"},
    (npcscOrgId, npcOrgId)⟩,
   ⟨{kind := .power, who := "全国人民代表大会和全国人民代表大会常务委员会", what := "行使国家立法权",
      quote := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"}, (npcOrgId, npcscOrgId)⟩]

end NormSemanticsPilot
