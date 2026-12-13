-- @norm-verify-advisory
import CnLawNormVerify
import CnLawNational.N.Constitutional.S035

namespace NormSemanticsPilot
open CnLaw

/-- 版本键采用修正通过日。施行日用于审查适用时间，详见本版骨架 S035。 -/
def legislation2023 : Snapshot :=
  ⟨"cn_02_035", "2023-03-13", CnLawNational.N.Constitutional.S035.items⟩

def legislationEffectiveDay : Nat := 20230315

end NormSemanticsPilot
