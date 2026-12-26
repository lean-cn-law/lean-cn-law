import Synthesis44
import Cost
namespace Stress45
open Forward43 Source42 Back42 Bridge42 Hull44 Synthesis44 Cases42

/-- A nonempty, safe partial cover passes its own check but misses one reachable bit. -/
theorem partialTrap :
    let s := topF ()
    let y : F Unit := .neg (.atom ())
    let m := synth s [y]
    can m true = true ∧ emptyOn m (fun _ => False) ∧
    ¬emptyOn (except s m) (fun _ => False) ∧ ¬Unified.exclude s (fun _ => False) := by
  dsimp only
  refine ⟨by decide,?_,?_,?_⟩
  · intro x _
    cases x; decide
  · intro h
    have q := h () id
    have k : can (both (except (topF ()) (synth (topF ()) [.neg (.atom ())])) (.atom ())) true = true := by decide
    exact Bool.false_ne_true (q.symm.trans k)
  · intro h
    have q := (Unified.auditIff _ _).mp h () id
    have k : can (both (topF ()) (.atom ())) true = true := by decide
    exact Bool.false_ne_true (q.symm.trans k)

theorem oneMissing :
    gap (topF ()) (synth (topF ()) [.neg (.atom ())]) = true ∧
    gap (topF ()) (synth (topF ()) [.neg (.atom ()),.atom ()]) = false := by decide

/-- Even exact reconstruction on a shared input says nothing about hidden facts. -/
theorem sharedError :
    let s : F Unit := .atom ()
    let m := synth s [s]
    gap s m = false ∧ gap m s = false ∧
      ∃ (hidden : Bool) (t : Unit → Bool),
        (t () || hidden) = true ∧ eval t m = false := by
  exact ⟨by decide,by decide,true,fun _ => false,rfl,by decide⟩

/-- Each controlled fact change is locally silent. The block is not. -/
theorem block :
    let f := fun a b : Bool => a && b
    f false false = f false true ∧ f false false = f true false ∧
    f false false ≠ f true true := by decide

theorem underSpecified :
    let t : Bool → Prop := (· = true)
    let v := fun _ : Bool => ()
    ¬(∃ r : Unit → Prop, ∀ b, t b ↔ r (v b)) ∧
    (∀ b, upper id t b ↔ t b) ∧ (∀ b, lower id t b ↔ t b) := by
  dsimp only
  constructor
  · apply pointLost _ _ ()
    exact (ambiguity _ _ _).mpr ⟨true,false,rfl,rfl,rfl,Bool.false_ne_true⟩
  · simp [upper,lower]

/-- Every safe entry from a fixed finite grammar may disappear after
    removing a single distinction. Local completeness is still testable. -/
theorem actualRoute :
    gap duty nowClaim = true ∧ gap nowClaim duty = false ∧
    gap stopRule (topF 0) = false ∧ gap (topF 0) stopRule = true :=
  ⟨directional.2.1,directional.1,directional.2.2.2.2.1,directional.2.2.2.2.2⟩

theorem restored (t : Nat → Bool) :
    eval t (synth nowClaim (basis 0 nowClaim)) =
      (CnLaw.Semantics.TortLiabilityBoundaries.recourseAgainstThirdParty
        (CnLaw.Semantics.TortLiabilityBoundaries.safetyObligationOutcome
          (t 0) (t 1) (t 2) (t 3) (t 4)) && t 5) := by
  exact ((preciseBoth _ _).mp ⟨certified _ _,basisComplete _ _⟩ t).trans (nowExact t)

theorem unrelated (a : Bool) :
    let s : F Bool := .atom true
    let m := synth s [.atom true,.atom false]
    eval (fun b => if b then true else a) m = true := by
  apply (strongest _ _ _).mpr
  exact ⟨.atom true,.head _,fun _ e => e,rfl⟩

theorem growthOnFailure (s : F Nat) (p : List (F Nat)) (fail : gap s (synth s p) = true) :
    ∃ t c, eval t s = true ∧ eval t (synth s p) = false ∧ c ∈ basis 0 s ∧
      eval t (synth s (c :: p)) = true := by
  obtain ⟨t,h,m⟩ := (witness _ _).mp fail
  obtain ⟨c,k,d⟩ := (complete s _).mp (basisComplete 0 s) t h
  exact ⟨t,c,h,m,k,(repairs s c p t m).mpr d⟩
end Stress45

#print axioms Stress45.partialTrap
#print axioms Stress45.oneMissing
#print axioms Stress45.sharedError
#print axioms Stress45.block
#print axioms Stress45.underSpecified
#print axioms Stress45.actualRoute
#print axioms Stress45.restored
#print axioms Stress45.unrelated
#print axioms Stress45.growthOnFailure
