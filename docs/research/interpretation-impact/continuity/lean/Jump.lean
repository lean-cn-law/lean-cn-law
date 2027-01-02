import Horizon

namespace Horizon
-- Buy now for B or spend 1 and then, if another demand arrives, spend L.
-- The two streams are identical through the first irrevocable action.
def jump (B L short long : Nat) : Game :=
  .pick (.pay B (.fork (.finish short) (.finish long)))
        (.pay 1 (.fork (.finish short) (.pay L (.finish long))))

theorem choices (B L s l k : Nat) :
    possible 0 k (jump B L s l) ↔
      (B ≤ k+s ∧ B ≤ k+l) ∨ (1 ≤ k+s ∧ 1+L ≤ k+l) := by
  simp only [jump,pick_iff]
  have pre (n : Nat) (g : Game) : possible 0 k (.pay n g) ↔ possible n k g := by
    simp [possible,meets]
  rw [pre,pre,fork_iff,fork_iff]
  simp [possible,meets]

theorem known_future (B L : Nat) (h : 1 ≤ B) (t : B ≤ 1+L) :
    min B 1 = 1 ∧ min B (1+L) = B :=
  ⟨Nat.min_eq_right h,Nat.min_eq_left t⟩

theorem jump_spend (B L : Nat) (h : 1 ≤ B) (t : B ≤ 1+L) :
    value 0 (jump B L 0 0) = some B := by
  rw [minimum]
  constructor
  · rw [choices]
    omega
  · intro k e
    rw [choices] at e
    omega

theorem jump_regret (B L : Nat) (h : 1 ≤ B) (t : B ≤ 1+L) :
    value 0 (jump B L 1 B) = some (min (B-1) (1+L-B)) := by
  rw [minimum]
  constructor
  · rw [choices]
    omega
  · intro k e
    rw [choices] at e
    omega

-- For every proposed integer factor C and additive allowance A there
-- is a two-stream instance defeating both. Even the short/long offline
-- benchmarks are explicitly witnessed, not arbitrary terminal labels.
theorem no_uniform_bound (C A : Nat) :
    ∃ B L : Nat, min B 1 = 1 ∧ min B (1+L) = B ∧
       ¬possible 0 A (jump B L C (C*B)) := by
  let B := A+C+2
  let L := A+C*B+B
  refine ⟨B,L,Nat.min_eq_right (by unfold B;omega),
    Nat.min_eq_left (by unfold L;omega),?_⟩
  rw [choices]
  have early : A+C < B := by unfold B;omega
  have late : A+C*B < 1+L := by unfold L;omega
  omega

theorem objectives_differ :
    value 0 (jump 4 4 0 0) = some 4 ∧ value 0 (jump 4 4 1 4) = some 1 ∧
    (∀ p, meets p 0 4 (jump 4 4 0 0) → p [] = false) ∧
    (∀ p, meets p 0 1 (jump 4 4 1 4) → p [] = true) := by
  refine ⟨jump_spend _ _ (by decide) (by decide),
    jump_regret 4 4 (by decide) (by decide),?_,?_⟩
  · intro p h
    cases t : p [] <;> simp [jump,meets,t] at *
  · intro p h
    cases t : p [] <;> simp [jump,meets,t] at *
end Horizon
