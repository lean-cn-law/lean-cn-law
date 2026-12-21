import SeriesWitnessS1

namespace S1End
open S1Cost S1Future
variable {A K : Type}

-- Reconnect the residuals, the decision observable, and the acceptance gate.
theorem zero_iff (ps : List (List A)) (g : A → Bool) (p : List A)
    (normal : ∀ q ∈ ps, q.Nodup) (picked : select g ps = some p) :
    (gap g p).length = 0 ↔ accepted ps g := by
  obtain ⟨ok,lo⟩ := minimum g ps p normal picked
  constructor
  · intro price
    rw [List.length_eq_zero_iff.mp price] at ok
    obtain ⟨q,hq,h⟩ := ok
    exact ⟨q,hq,fun a ha => (h a ha).resolve_right (by simp)⟩
  · rintro ⟨q,hq,h⟩
    exact Nat.eq_zero_of_le_zero (lo [] ⟨q,hq,fun a ha => .inl (h a ha)⟩)

open S1Witness

theorem range15 (i : Nat) : keep plans i ↔ i < 15 := by
  have inside : ∀ j ∈ List.range 15, ∃ p ∈ plans, j ∈ p := by decide +kernel
  have outside : ∀ p ∈ plans, ∀ j ∈ p, j < 15 := by decide +kernel
  exact ⟨fun ⟨p,hp,hi⟩ => outside p hp i hi,fun lt => inside i (List.mem_range.mpr lt)⟩

theorem exact_state (key : (Nat → Bool) → K) :
    safe plans key ↔ ∀ s t, key s = key t → ∀ i, i < 15 → s i = t i := by
  rw [safe_iff plans key anti_plans]
  simp only [range15]

-- One minimal representation is the ordered 15-bit vector. Larger encodings
-- and re-reading the ledger are not prohibited.
theorem sufficient_state : safe plans (fun s => fun i : Fin 15 => s i.val) := by
  apply (exact_state _).mpr
  intro s t eq i hi
  exact congrFun eq ⟨i,hi⟩

theorem ninth_threshold (k : Nat) :
    (∃ xs, List.length xs ≤ k ∧ S1Distance.separates plans shared 6 xs) ↔ 9 ≤ k := by
  constructor
  · rintro ⟨xs,le,ok⟩
    exact Nat.le_trans (lower9 xs ok) le
  · intro h
    exact ⟨nine,by simpa only [upper9.1] using h,upper9.2⟩
end S1End
