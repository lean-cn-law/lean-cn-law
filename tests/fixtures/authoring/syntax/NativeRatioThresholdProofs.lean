import CnLaw.Kernel.Syntax.Query.Quantifiers

namespace CnLaw.Syntax
open CnLaw.Organization CnLaw.VotingThreshold

/-- The native ratio projection uses the exact checked arithmetic already
proven in VotingThreshold; the source wrapper introduces no new comparison. -/
theorem SourceRatioOperand.statusExact (operand : SourceRatioOperand)
    (valid : operand.threshold.valid = true) (count total : Nat)
    (nonzero : 0 < total) (bounded : count ≤ total) :
    operand.threshold.status (some (count,total)) =
      FactStatus.ofBool (operand.threshold.meets count total) := by
  simp [RatioThreshold.status,valid,nonzero,bounded]

/-- The evaluator cannot supply an exclusion count from an absent observation. -/
theorem RatioTallySample.unknownExclusions (sample : RatioTallySample)
    (unknown : sample.excluded = none) : sample.tally?.isNone = true := by
  simp [RatioTallySample.tally?,unknown]

/-- A nonzero exclusion needs its independently verified legal source;
the standalone approval query does not silently subtract the population. -/
theorem SourceRatioCriterion.exclusionsUnresolved (criterion : SourceRatioCriterion)
    (tally : Tally) (excluded : tally.excluded ≠ 0) :
    criterion.approvalStatus tally = .undetermined := by
  simp [SourceRatioCriterion.approvalStatus,excluded]

/-- No expressed denominator policy means no standalone voting approval. -/
theorem SourceRatioCriterion.noDenominator (criterion : SourceRatioCriterion)
    (tally : Tally) (absent : criterion.base = none) :
    criterion.approvalStatus tally = .undetermined := by
  by_cases h : tally.excluded = 0
  · simp [SourceRatioCriterion.approvalStatus,h,absent]
  · simp [SourceRatioCriterion.approvalStatus,h]

end CnLaw.Syntax
