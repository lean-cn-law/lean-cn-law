import Horizon

namespace Rent
-- Each demand costs one. A permanent sufficient item costs b+1.
-- The stream of buy decisions is fixed before the end time is known.
def charge (b : Nat) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p 0 then b+1 else 1 + charge b (fun j => p (j+1)) n

def opt (b n : Nat) := min n (b+1)
def waits (t : Nat) : Nat → Bool := fun i => decide (i = t)

theorem lower (b n : Nat) (p : Nat → Bool) : opt b n ≤ charge b p n := by
  induction n generalizing p with
  | zero => simp [opt,charge]
  | succ n ih =>
    rw [charge]
    have sub := ih (fun j => p (j+1))
    unfold opt at *
    split <;> omega

theorem cost_wait (b n t : Nat) :
    charge b (waits t) n = if n ≤ t then n else t + (b+1) := by
  induction n generalizing t with
  | zero => simp [charge]
  | succ n ih =>
    cases t with
    | zero => simp [charge,waits]
    | succ t =>
      have h : (fun j => waits (t+1) (j+1)) = waits t := by
        funext j
        simp [waits]
      have f : waits (t+1) 0 = false := by simp [waits]
      rw [charge,f,h,ih]
      simp only [Bool.false_eq_true,ite_false]
      split <;> split <;> omega

theorem offline (b n : Nat) :
    (∃ p, charge b p n = opt b n) ∧ ∀ p, opt b n ≤ charge b p n := by
  refine ⟨?_,lower b n⟩
  by_cases e : n ≤ b+1
  · exact ⟨waits n, by rw [cost_wait,opt,Nat.min_eq_left e];simp⟩
  · refine ⟨waits 0,?_⟩
    rw [cost_wait]
    unfold opt
    split <;> omega

-- Either no purchase before the cutoff, or a prefix ends exactly
-- when the first purchase is made.
theorem adversary (b n : Nat) (p : Nat → Bool) :
    charge b p n = n ∨ ∃ k < n, charge b p (k+1) = k+(b+1) := by
  induction n generalizing p with
  | zero => exact .inl rfl
  | succ n ih =>
    by_cases f : p 0 = true
    · exact .inr ⟨0,by omega,by simp [charge,f]⟩
    · rcases ih (fun j => p (j+1)) with e|⟨k,lt,g⟩
      · left
        rw [charge,ite_eq_right f,e];omega
      · right
        refine ⟨k+1,by omega,?_⟩
        rw [charge,ite_eq_right f,g];omega

theorem upper (b n : Nat) :
    charge b (waits b) n ≤ opt b n + b ∧
    (b+1) * charge b (waits b) n ≤ (b+1+b) * opt b n := by
  rw [cost_wait]
  unfold opt
  split
  next h =>
    rw [Nat.min_eq_left (by omega : n ≤ b+1)]
    exact ⟨by omega,Nat.mul_le_mul_right n (by omega)⟩
  next h =>
    rw [Nat.min_eq_right (by omega : b+1 ≤ n)]
    constructor
    · omega
    · rw [Nat.add_comm b (b+1),Nat.mul_comm (b+1)]
      exact Nat.le_refl _

theorem hard_prefix (b : Nat) (p : Nat → Bool) :
    ∃ n, 0 < n ∧ n ≤ b+1+b ∧
    opt b n + b ≤ charge b p n ∧
    (b+1+b) * opt b n ≤ (b+1) * charge b p n := by
  rcases adversary b (b+1+b) p with e|⟨k,lt,g⟩
  · refine ⟨b+1+b,by omega,by omega,?_⟩
    rw [e,opt,Nat.min_eq_right (by omega : b+1 ≤ b+1+b),Nat.mul_comm (b+1+b)]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · refine ⟨k+1,by omega,by omega,?_⟩
    rw [g]
    have a : opt b (k+1) ≤ k+1 := Nat.min_le_left _ _
    have c : opt b (k+1) ≤ b+1 := Nat.min_le_right _ _
    refine ⟨by omega,?_⟩
    rw [Nat.add_mul (b+1) b]
    have h := Nat.mul_le_mul_left (b+1) a
    have j := Nat.mul_le_mul_left b c
    rw [Nat.mul_comm b (b+1)] at j
    rw [show k+(b+1) = (k+1)+b by omega,Nat.mul_add]
    exact Nat.add_le_add h j

theorem regret_exact (b k : Nat) :
    (∃ p, ∀ n, charge b p n ≤ opt b n + k) ↔ b ≤ k := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨n,_,_,lo,_⟩ := hard_prefix b p
    have := h n
    omega
  · intro h
    exact ⟨waits b,fun n => Nat.le_trans (upper b n).1 (Nat.add_le_add_left h _)⟩

theorem cannot_foresee (b : Nat) (pos : 0 < b) :
    ¬∃ p, ∀ n, charge b p n = opt b n := by
  rintro ⟨p,h⟩
  obtain ⟨n,_,_,lo,_⟩ := hard_prefix b p
  rw [h] at lo
  omega

-- A common upper bound for any finite list of independent validity blocks.
-- The b and the horizon may vary between blocks.
def paid (a : Nat × Nat) := charge a.1 (waits a.1) a.2
def ideal (a : Nat × Nat) := opt a.1 a.2

theorem reset_bound (blocks : List (Nat × Nat)) :
    (blocks.map paid).sum ≤ 2 * (blocks.map ideal).sum := by
  induction blocks with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b,n⟩
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    change charge b (waits b) n ≤ 2 * opt b n
    rw [cost_wait,opt]
    split <;> omega
end Rent
