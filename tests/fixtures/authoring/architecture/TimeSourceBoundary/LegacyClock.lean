import CnLaw.Kernel.Temporal.Clock

open CnLaw CnLaw.TemporalValidity

-- This old public import retains the moved clock-window operations and full resolver.
private def sourceWindow : ProvisionWindow := ⟨.corpus "fixture-source", 1, some (3, .expired)⟩
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 0) == some .notYetInForce
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 1) == some .inForce
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 3) == some .expired

example (cid : String) (art : ArticleId) (path : StructuralPath) (d : Day) :
    resolveProvision [] cid art path d = .unknown .missingValidityData := by
  apply (resolveProvision_unknown_iff_no_match).2
  simp

#check ProvisionWindow.contiguous?
#check BoundaryClock.recordedWindow?
