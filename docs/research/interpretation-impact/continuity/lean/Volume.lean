import Rent

namespace Volume

-- A block has a standing offer B=b+1. Single-use fees, already
-- grouped by the current request, may be arbitrary nonnegative amounts.
-- Buy as soon as the fee about to be paid crosses the remaining budget.
def online (b paid : Nat) : List Nat → Nat
  | [] => paid
  | x :: xs =>
    if paid+x ≤ b then online b (paid+x) xs else paid+(b+1)

def best (b : Nat) (xs : List Nat) := min xs.sum (b+1)

-- Legal choices are rent now and continue, or buy and cover this block.
inductive Run (b : Nat) : List Nat → Nat → Prop where
  | nil : Run b [] 0
  | buy (x : Nat) (xs : List Nat) : Run b (x::xs) (b+1)
  | rent {n : Nat} {xs : List Nat} (x : Nat) : Run b xs n → Run b (x::xs) (x+n)

theorem legal (b paid : Nat) (xs : List Nat) :
    ∃ n, Run b xs n ∧ online b paid xs = paid+n := by
  induction xs generalizing paid with
  | nil => exact ⟨0,.nil,rfl⟩
  | cons x xs ih =>
    rw [online]
    split
    · obtain ⟨n,h,e⟩ := ih (paid+x)
      exact ⟨x+n,.rent x h,e.trans (Nat.add_assoc _ _ _)⟩
    · exact ⟨b+1,.buy x xs,rfl⟩

theorem floor (b : Nat) (xs : List Nat) (n : Nat) (h : Run b xs n) :
    best b xs ≤ n := by
  induction h with
  | nil => simp [best]
  | buy => exact Nat.min_le_right _ _
  | rent x _ ih =>
    simp only [best,List.sum_cons] at *
    omega

theorem rent_all (b : Nat) (xs : List Nat) : Run b xs xs.sum := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .rent x ih

theorem offline (b : Nat) (xs : List Nat) : Run b xs (best b xs) := by
  cases xs with
  | nil => simpa [best] using Run.nil (b:=b)
  | cons x xs =>
    unfold best
    by_cases h : (x::xs).sum ≤ b+1
    · rw [Nat.min_eq_left h]; exact rent_all _ _
    · rw [Nat.min_eq_right (by omega : b+1 ≤ (x::xs).sum)]
      exact .buy _ _

theorem dichotomy (b paid : Nat) (xs : List Nat) (p : paid ≤ b) :
    (paid + xs.sum ≤ b ∧ online b paid xs = paid + xs.sum) ∨
    (b < paid + xs.sum ∧ online b paid xs ≤ b+(b+1)) := by
  induction xs generalizing paid with
  | nil => exact .inl ⟨p,rfl⟩
  | cons x xs ih =>
    simp only [List.sum_cons,online]
    split
    next t =>
      rw [← Nat.add_assoc]
      exact ih _ t
    next => right;constructor <;> omega

theorem uniform (b : Nat) (xs : List Nat) :
    Run b xs (online b 0 xs) ∧ best b xs ≤ online b 0 xs ∧
    online b 0 xs ≤ best b xs + b ∧
    (b+1) * online b 0 xs ≤ (b+1+b) * best b xs := by
  obtain ⟨n,h,e⟩ := legal b 0 xs
  rw [Nat.zero_add] at e
  have good : Run b xs (online b 0 xs) := e.symm ▸ h
  refine ⟨good,floor _ _ _ good,?_⟩
  have d := dichotomy b 0 xs (Nat.zero_le _)
  rw [Nat.zero_add] at d
  unfold best
  rcases d with ⟨lt,r⟩|⟨lt,r⟩
  · rw [r,Nat.min_eq_left (by omega : xs.sum ≤ b+1)]
    exact ⟨by omega,Nat.mul_le_mul_right _ (by omega)⟩
  · rw [Nat.min_eq_right (by omega : b+1 ≤ xs.sum)]
    refine ⟨by omega,?_⟩
    rw [Nat.mul_comm (b+1+b)]
    exact Nat.mul_le_mul_left _ (by omega)

abbrev Block := Nat × List Nat
def expense (i : Block) := online i.1 0 i.2
def benchmark (i : Block) := best i.1 i.2

-- Different validity blocks or non-overlapping pools. Future fees
-- can be correlated. Additivity of the benchmark requires no shared
-- alternative across blocks. This is a pointwise guarantee.
theorem blocks (ds : List Block) :
    (ds.map expense).sum ≤ 2 * (ds.map benchmark).sum ∧
    (ds.map expense).sum ≤ (ds.map benchmark).sum + (ds.map Prod.fst).sum := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b,fees⟩
    have d := dichotomy b 0 fees (Nat.zero_le _)
    have h : online b 0 fees ≤ 2 * best b fees := by
      unfold best
      omega
    have g := (uniform b fees).2.2.1
    change expense (b,fees) ≤ 2 * benchmark (b,fees) at h
    change expense (b,fees) ≤ benchmark (b,fees) + b at g
    simp only [List.map_cons,List.sum_cons]
    omega
end Volume
