import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.VotingThreshold

/-!
# 候选解释的审阅支持度

审阅投票是意见与证据的记录，不是法定解释权、法律效力或采纳决定。
使用既有投票计数、分母和比例比较；不改变 Candidate.status，
不从支持比例推导法定优先关系，也不将审阅者视为有权解释机关。
正式法定表决仍须由相应法源校验机关权限和具体程序。
-/
namespace CnLaw.Interpretation

open CnLaw.VotingThreshold

/-- 同一候选解释的某次审阅记录。候选标识在其条文标识内使用；
轮次、日期和记录出处用于区分各次独立审阅，不跨轮次自动合并。
审阅方负责确认参与者资格和原始计数；本结构不把计数当成已确认事实。 -/
structure ReviewVote where
  provisionId : String
  candidateId : String
  roundId : String
  recordedOn : Nat
  evidenceRef : String
  tally : Tally
  denominatorBase : DenominatorBase
  deriving DecidableEq, Repr

/-- 仅作标识关联；不能从名称一致推断解释的法律效力或内容等价。 -/
def ReviewVote.matches (vote : ReviewVote) (candidate : Candidate C) : Bool :=
  vote.provisionId == candidate.provisionId && vote.candidateId == candidate.id

/-- 计数结构、记录标识、出处及所选分母均须有效。
不在缺证时默认为零支持，也不把零分母当作零比例。 -/
def ReviewVote.valid (vote : ReviewVote) : Bool :=
  !vote.provisionId.isEmpty && !vote.candidateId.isEmpty &&
  !vote.roundId.isEmpty && !vote.evidenceRef.isEmpty &&
  vote.tally.valid && decide (0 < vote.tally.denominator vote.denominatorBase)

/-- 返回精确的支持人数与选定分母，而非截断后的百分数。
结果仅用于审阅统计，不写入 Candidate 的解释状态。 -/
def ReviewVote.supportRatio? (vote : ReviewVote) (candidate : Candidate C) :
    Option (Nat × Nat) :=
  if vote.valid && vote.matches candidate then
    some (vote.tally.yes, vote.tally.denominator vote.denominatorBase)
  else none

/-- 可比较审阅支持度是否达到外部指定的统计门槛。
不从门槛通过推导正式法定表决通过或任何法律拘束力。 -/
def ReviewVote.meetsSupport? (vote : ReviewVote) (candidate : Candidate C)
    (threshold : RatioThreshold) : Option Bool := do
  guard threshold.valid
  let (yes, base) ← vote.supportRatio? candidate
  return threshold.meets yes base

-- 合成审阅记录：只检查精确计数与关联，不影射真实法律争议或审阅结果。
private def exampleCandidate : Candidate Unit where
  id := "candidate-a"
  provisionId := "fixture:v1:1"
  methods := [.literal]
  basis := { kind := .counterfactualOrDraft, sourceTitle := "合成候选" }
  status := .unverified
  applies := fun _ => True
  holds := fun _ => True

private def exampleVote : ReviewVote :=
  ⟨"fixture:v1:1", "candidate-a", "round-1", 20260101, "synthetic",
   ⟨12, 0, 10, 8⟩, .presentEligible⟩

example : exampleVote.supportRatio? exampleCandidate = some (8,10) := by decide
example : ({exampleVote with denominatorBase := .totalEligible}).supportRatio?
    exampleCandidate = some (8,12) := by decide
example : exampleVote.meetsSupport? exampleCandidate atLeastThreeQuarters = some true ∧
    ({exampleVote with denominatorBase := .totalEligible}).meetsSupport?
      exampleCandidate atLeastThreeQuarters = some false := by decide
example : ({exampleVote with candidateId := "candidate-b"}).supportRatio?
    exampleCandidate = none := by decide
example : ({exampleVote with provisionId := "fixture:v2:1"}).supportRatio?
    exampleCandidate = none := by decide
example : ({exampleVote with tally := ⟨12,0,0,0⟩}).supportRatio?
    exampleCandidate = none := by decide
example : ({exampleVote with tally := ⟨12,0,10,11⟩}).supportRatio?
    exampleCandidate = none := by decide
example : ({exampleVote with evidenceRef := ""}).supportRatio?
    exampleCandidate = none := by decide

/-- 即使合成审阅票全数支持，未核验的法律解释依旧不得作为现行规则。 -/
example : ({exampleVote with tally := ⟨10,0,10,10⟩}).meetsSupport?
      exampleCandidate strictHalf = some true ∧
    exampleCandidate.isCurrent = false := by decide

end CnLaw.Interpretation
