import CnLaw.Kernel.Metadata.Declarations

namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

/-- 第66条第一款以相应全国人大的届期为输入；届期可能依第60条延长。
两届长度用同一已核定数值口径比较。相等并不意味着起止日期已得到证明。 -/
@[legal_model] def sameTerm (committeeTerm congressTerm : Nat) : Bool := committeeTerm == congressTerm

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
