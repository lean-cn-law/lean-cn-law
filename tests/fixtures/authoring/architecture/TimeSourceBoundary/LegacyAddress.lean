import CnLaw.Kernel.Source.TextPosition

open CnLaw

-- Address compatibility keeps the pinned digest check and original proof API.
example (p : TextPosition) (d : TemporalValidity.Day) :
    p.resolveValidity (fun _ => none) [] [] d = .unknown .unverifiedDigest :=
  TextPosition.resolveValidity_unverified_digest (fun _ => none) [] [] p d (by simp)

example (p : TextPosition) : p.addr.path = p.path := rfl
example (p : TextPosition) : p.datedTarget? (fun _ => none) = none :=
  TextPosition.other_snapshot_not_resolved (fun _ => none) p (by simp)

#check TextPosition.ofLoc_hasPath
#check PinnedRef.validIn_sound
#check TextPosition.resolveValidityWith_inForce_ancestors_authorized
