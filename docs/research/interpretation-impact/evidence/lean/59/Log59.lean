import Width59
namespace Log59
open Width59
def cond (n d : Nat) := decide (n ≤ 2^d)
def lg (n : Nat) := (seek (cond n) n).getD n
theorem grows {a b : Nat} (h : a ≤ b) : 2^a ≤ (2:Nat)^b := by
  induction b with
  | zero => have e : a = 0 := by omega
            rw [e]; exact Nat.le_refl _
  | succ b ih =>
    by_cases q : a ≤ b
    · have := ih q
      rw [Nat.pow_succ]
      omega
    · have : a = b + 1 := by omega
      rw [this]; exact Nat.le_refl _

theorem powLarge (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem lgIff (a d : Nat) : lg a ≤ d ↔ a ≤ 2^d := by
  unfold lg
  cases t : seek (cond a) a with
  | none =>
    have fail := (noneIff (cond a) a).mp t a (Nat.le_refl _)
    have := powLarge a
    exact (fail (decide_eq_true (by omega))).elim
  | some k =>
    obtain ⟨_,yes,least⟩ := chosen _ t
    have base : a ≤ 2^k := of_decide_eq_true yes
    change k ≤ d ↔ _
    exact ⟨fun h => Nat.le_trans base (grows h),fun h => Nat.le_of_not_gt fun l =>
      least d l (decide_eq_true h)⟩

theorem fits (n : Nat) : n ≤ 2^lg n := (lgIff n _).mp (Nat.le_refl _)
theorem small (n : Nat) : lg n = 0 ↔ n ≤ 1 := by
  have := lgIff n 0
  simpa using this

theorem halfLower (n m : Nat) (h : n ≤ 2*m) : lg n ≤ lg m + 1 := by
  apply (lgIff n _).mpr
  rw [Nat.pow_succ]
  have := fits m
  omega

theorem halfUpper (n m : Nat) (big : 1 < n) (h : 2*m ≤ n+1) : lg m + 1 ≤ lg n := by
  have hpos : lg n ≠ 0 := by rw [ne_eq,small]; omega
  have bound := fits n
  cases eq : lg n with
  | zero => contradiction
  | succ k =>
    rw [eq,Nat.pow_succ] at bound
    exact Nat.succ_le_succ ((lgIff m _).mpr (by omega))
end Log59
#print axioms Log59.grows
#print axioms Log59.powLarge
#print axioms Log59.lgIff
#print axioms Log59.fits
#print axioms Log59.small
#print axioms Log59.halfLower
#print axioms Log59.halfUpper
