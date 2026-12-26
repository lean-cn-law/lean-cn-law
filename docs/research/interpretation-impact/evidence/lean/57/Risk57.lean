import Std

namespace Risk57

variable {α : Type}

/-- Each position is an equally likely ticket. Retain all multiplicities. -/
def samples (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => pool.flatMap fun x => (samples pool n).map (fun xs => x :: xs)

def quiet (hit : α → Bool) : List α → Bool :=
  fun xs => xs.all (fun x => ¬hit x)

theorem prepend_count (pool : List α) (tails : List (List α)) (p : α → Bool) :
    (pool.flatMap fun x => tails.map (fun xs => x :: xs)).countP (fun xs => xs.all p) =
      tails.countP (fun xs => xs.all p) * pool.countP p := by
  induction pool with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, ih]
    by_cases ha : p a = true
    · rw [List.countP_cons_of_pos ha, Nat.mul_succ, Nat.add_comm]
      simp [Function.comp_def, ha]
    · rw [List.countP_cons_of_neg ha]
      simp [Function.comp_def, Bool.eq_false_of_ne_true ha]

theorem all_count (pool : List α) (p : α → Bool) (n : Nat) :
    (samples pool n).countP (fun xs => xs.all p) = (pool.countP p) ^ n := by
  induction n with
  | zero => simp [samples]
  | succ n ih => rw [samples, prepend_count, ih, Nat.pow_succ]

theorem sample_size (pool : List α) (n : Nat) :
    (samples pool n).length = pool.length ^ n := by
  have hall : (fun xs : List α => xs.all (fun _ => true)) = (fun _ => true) := by
    funext xs
    exact List.all_eq_true.mpr (fun _ _ => rfl)
  simpa only [hall, List.countP_true] using all_count pool (fun _ => true) n

theorem zero_count (pool : List α) (hit : α → Bool) (n : Nat) :
    (samples pool n).countP (quiet hit) = (pool.length - pool.countP hit) ^ n := by
  have hc : pool.length - pool.countP hit = pool.countP (fun x => ¬hit x) :=
    (Nat.sub_eq_iff_eq_add' List.countP_le_length).mpr
      (List.length_eq_countP_add_countP hit)
  unfold quiet
  rw [all_count, hc]

theorem quiet_possible (pool : List α) (hit : α → Bool) (n : Nat) :
    0 < (samples pool n).countP (quiet hit) ↔ pool.countP hit < pool.length ∨ n = 0 := by
  rw [zero_count, Nat.pow_pos_iff, Nat.sub_pos_iff_lt]

/-- Cross products. The probability interpretation requires a nonempty pool and b > 0. -/
theorem risk_iff (pool : List α) (hit : α → Bool) {n a b : Nat}
    (hn : n ≠ 0) (hab : a ≤ b) :
    (samples pool n).countP (quiet hit) * b ^ n ≤
      (samples pool n).length * (b - a) ^ n ↔
    pool.length * a ≤ pool.countP hit * b := by
  rw [zero_count, sample_size, ← Nat.mul_pow, ← Nat.mul_pow,
      Nat.pow_le_pow_iff_left hn, Nat.sub_mul, Nat.mul_sub]
  constructor
  · intro h
    have h₁ := Nat.mul_le_mul_right b (show pool.countP hit ≤ pool.length from List.countP_le_length)
    have h₂ := Nat.mul_le_mul_left pool.length hab
    have t := Nat.sub_le_sub_left h (pool.length * b)
    rw [Nat.sub_sub_self h₂, Nat.sub_sub_self h₁] at t
    exact t
  · intro h
    exact Nat.sub_le_sub_left h _

theorem sensitivity_bound (pool : List α) (gap seen : α → Bool) (n : Nat)
    {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (mass : pool.length * a ≤ pool.countP gap * b)
    (detect : pool.countP gap * c ≤ pool.countP (fun x => gap x && seen x) * d) :
    (samples pool n).countP (quiet (fun x => gap x && seen x)) * (b * d) ^ n ≤
      (samples pool n).length * (b * d - a * c) ^ n := by
  by_cases hn : n = 0
  · simp [hn, zero_count, sample_size]
  apply (risk_iff pool (fun x => gap x && seen x) hn (Nat.mul_le_mul hab hcd)).mpr
  calc
    pool.length * (a * c) = pool.length * a * c := (Nat.mul_assoc ..).symm
    _ ≤ pool.countP gap * b * c := Nat.mul_le_mul_right c mass
    _ = pool.countP gap * c * b := Nat.mul_right_comm ..
    _ ≤ pool.countP (fun x => gap x && seen x) * d * b := Nat.mul_le_mul_right b detect
    _ = pool.countP (fun x => gap x && seen x) * (b * d) := by
      rw [Nat.mul_right_comm, Nat.mul_assoc]

/-- Only one random ticket is drawn, then copied to every coordinate. -/
def copies (n : Nat) : List (List Bool) :=
  [false, true].map (fun x => List.replicate n x)

theorem dependent_draws (n : Nat) :
    (copies (n + 2)).countP (quiet id) = 1 ∧
    (samples [false, true] (n + 2)).countP (quiet id) = 1 ∧
    (copies (n + 2)).length = 2 ∧
    2 < (samples [false, true] (n + 2)).length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold copies
    rw [List.countP_map]
    simp [Function.comp_def, quiet]
  · rw [zero_count]
    exact Nat.one_pow _
  · simp [copies]
  · rw [sample_size]
    exact Nat.lt_of_le_of_lt (Nat.le_add_left 2 n) Nat.lt_two_pow_self

theorem unsupported (k n : Nat) :
    (∀ i : Nat, i < k → i ∉ [k]) ∧
    (samples [k] n).countP (quiet (fun i => decide (i < k))) = 1 ∧
    (samples [k] n).length = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp [Nat.ne_of_lt hi]
  · rw [zero_count]
    simp
  · rw [sample_size]
    simp

theorem common_bias (k n : Nat) :
    (List.range (k + 1)).countP (fun _ => true) = k + 1 ∧
    (samples (List.range (k + 1)) n).countP (quiet (fun _ => false)) = (k + 1) ^ n ∧
    (samples (List.range (k + 1)) n).length = (k + 1) ^ n := by
  rw [zero_count, sample_size]
  simp

/-- Prior multiplicities u * 2^n and v. Count surviving world/sequence pairs separately. -/
theorem posterior_counts (n u v : Nat) :
    (u * 2 ^ n) * (samples [false, true] n).countP (quiet id) = u * 2 ^ n ∧
    v * (samples [false, true] n).countP (quiet (fun _ => false)) = v * 2 ^ n := by
  rw [zero_count, zero_count]
  change (u * 2 ^ n) * (1 : Nat) ^ n = u * 2 ^ n ∧ v * (2 : Nat) ^ n = v * 2 ^ n
  simp

end Risk57

#print axioms Risk57.prepend_count
#print axioms Risk57.all_count
#print axioms Risk57.sample_size
#print axioms Risk57.zero_count
#print axioms Risk57.quiet_possible
#print axioms Risk57.risk_iff
#print axioms Risk57.sensitivity_bound
#print axioms Risk57.dependent_draws
#print axioms Risk57.unsupported
#print axioms Risk57.common_bias
#print axioms Risk57.posterior_counts
