namespace Trace
open CnLaw.Semantics.SpousalJointDebt
-- Two different warrants can support the very same output.
theorem distinctWarrants :
    CommonIntent.jointSignature ≠ .subsequentRatification ∧
    assess (.commonIntent .jointSignature) .noExclusion =
    assess (.commonIntent .subsequentRatification) .noExclusion := by decide
theorem noAbsenceDefault :
    assess (.individualBeyondDailyNeeds ⟨.notProven,.notProven,.pending⟩) .noExclusion ≠
    assess (.individualBeyondDailyNeeds ⟨.notProven,.notProven,.notProven⟩) .noExclusion := by decide
end Trace

#print axioms Trace.distinctWarrants
#print axioms Trace.noAbsenceDefault
