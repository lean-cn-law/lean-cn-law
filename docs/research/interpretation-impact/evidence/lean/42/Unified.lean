import Bridge

namespace Unified
open Source42 Back42 Env41 Link41 Source40 Cert40 Text31 Bridge42
variable {X W T K J Q : Type}

/-- R41 certificate on the signed book compiled from a formula. -/
def exclude (f : F X) (r : X → Prop) :=
  ∀ n, ¬ reports r n → ∀ pick, ¬ viable (book f) pick (· = n)

/-- Either audit method can discharge this exact same obligation. -/
theorem auditIff [DecidableEq X] (f : F X) (r : X → Prop) :
    exclude f r ↔ ∀ x, ¬r x → can (both f (.atom x)) true = false :=
  (Env41.uniformIff (book f) (reports r)).symm.trans (Back42.onlyMissing f r)

/-- The witness for the marked reading prevents a vacuous audit.
    Nonemptiness of the actual legal domain is a separate question. -/
theorem release [DecidableEq (W × Head)] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (anchor : W × Head) (gs : List (List (Mark (W × Head))))
    (ext : W × Head → Bool)
    (faithful : ∀ x, scope law target x → ext x = true)
    (joint : accepts ext gs)
    (certificate : exclude (build anchor gs) (report code d facts))
    (licensed : ∀ w a, law w → code w ∈ p.seed →
      reading (d (code w)) (facts w) a → target w a)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (hi p)) = []) :
    feasible (book (build anchor gs)) ∧
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
  ⟨(Bridge42.survives _ _).mpr ⟨ext,joint⟩,
    Bridge42.integrated p law code target d facts bits e atom anchor gs ext faithful joint
      ((auditIff _ _).mp certificate) licensed done⟩

end Unified

#print axioms Unified.auditIff
#print axioms Unified.release
