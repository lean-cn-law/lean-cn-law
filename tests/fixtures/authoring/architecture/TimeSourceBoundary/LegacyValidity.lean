import CnLaw.Kernel.Temporal.TemporalValidity

open CnLaw CnLaw.TemporalValidity

-- The original resolver and its explicit empty-evidence proof remain available.
example (cid : String) (art : ArticleId) (path : StructuralPath) (d : Day) :
    resolveProvision [] cid art path d = .unknown .missingValidityData := by
  apply (resolveProvision_unknown_iff_no_match).2
  simp

example (w : ProvisionWindow) (d : Day) :
    w.statusAt d = .inForce ↔
      w.begins ≤ d ∧ ∀ stop reason, w.ending = some (stop, reason) → d < stop :=
  ProvisionWindow.statusAt_inForce_iff w d

#check resolveProvisionWith_inForce_ancestors_authorized
#check DatedReference.resolveProvisionWith_determined_sound
