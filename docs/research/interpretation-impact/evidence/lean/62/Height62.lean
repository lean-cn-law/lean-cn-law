import Chain62
import Branch62
/-!
Sharp worst-case bound even if size is the number of positive binary tests,
not the number of realized observation types. One synchronous update is one
application of Step from the universal predicate. No lower bound on running
time or number of external questions is claimed.
-/
namespace Height62
open Core62 Converge62 Chain62 Weak62
def bit : Nat → Nat → Prop
| 0, x => x % 2 = 1
| i+1, x => bit i (x / 2)

theorem index_le (m x y : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (has : ∀ i < m, bit i x → bit i y) : x ≤ y := by
  induction m generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at hx hy
    have low : x%2 = 1 → y%2 = 1 := has 0 (Nat.zero_lt_succ _)
    have small := ih (x/2) (y/2) (by omega) (by omega)
      (fun i a => has (i+1) (Nat.succ_lt_succ a))
    omega

def reads (m : Nat) (i : Fin m) (w : Fin (2 ^ m)) := bit i.val w.val

theorem order (m : Nat) (w v : Fin (2 ^ m)) (le : Follows (reads m) w v) :
    w.val ≤ v.val :=
  index_le m w.val v.val w.isLt v.isLt (fun i a => le ⟨i,a⟩)

def sequence (m : Nat) :=
  Stage (Group (idx (2 ^ m))) (reads m) (reply (idx (2 ^ m))) want

theorem transfer (m k : Nat) :
    sequence m k = At (idx (2 ^ m)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let h := idx (2 ^ m)
    change Step (Group h) (reads m) (reply h) want (sequence m k) =
        At h (k+1)
    rw [ih]
    funext w
    apply propext
    constructor
    · intro a v b X x z
      have same : w = v := b w rfl
      subst v
      exact a w (fun _ t => t) X x z
    · intro a v b X x z
      have ok : At (idx (2 ^ m)) (k+1) v :=
        (finite_stage _ _ v).mpr (Nat.le_trans ((finite_stage _ _ w).mp a) (order m w v b))
      exact ok v (fun _ t => t) X x z

theorem tight (m : Nat) :
    (∀ k < 2 ^ m, sequence m k ≠ sequence m (k+1)) ∧ ∀ w, ¬sequence m (2 ^ m) w := by
  constructor
  · intro k b
    rw [transfer,transfer]
    exact (Chain62.sharp _).1 k b
  · rw [transfer]
    exact (Chain62.sharp _).2

end Height62
