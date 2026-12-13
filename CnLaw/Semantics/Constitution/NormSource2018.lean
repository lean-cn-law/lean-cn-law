-- @norm-verify-advisory
import CnLawNormVerify
import CnLawNational.N.Constitution.S001

namespace NormSemanticsPilot
open CnLaw

def constitution : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", CnLawNational.N.Constitution.S001.items⟩

end NormSemanticsPilot
