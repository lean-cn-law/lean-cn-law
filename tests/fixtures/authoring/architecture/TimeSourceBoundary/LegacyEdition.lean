import CnLaw.Kernel.Temporal.Edition

open CnLaw

-- This old entry retains the exact edit-lineage theorem and formerly
-- transitive public validity, clock, and pinned-position interfaces.
example (event : Edition.Event) (old new : TextPosition) :
    old ∈ event.predecessors new ↔ new ∈ event.successors old :=
  Edition.predecessor_iff_successor event old new

example (p : TextPosition) (d : TemporalValidity.Day) :
    p.resolveValidity (fun _ => none) [] [] d = .unknown .unverifiedDigest :=
  TextPosition.resolveValidity_unverified_digest (fun _ => none) [] [] p d (by simp)

#check Edition.Version.position
#check Edition.resolveWindowEvidence
#check TemporalValidity.RecordedWindow.statusAt?
#check TemporalValidity.resolveProvisionWith_determined_sound
