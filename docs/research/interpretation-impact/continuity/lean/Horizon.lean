import Std

namespace Horizon

-- A fork discloses a public observation. A pick is a decision, not a forecast.
inductive Game where
  | finish (credit : Nat)
  | dead
  | pay (fee : Nat) (next : Game)
  | pick (left right : Game)
  | fork (left right : Game)

abbrev Rule := List Bool → Bool
def after (p : Rule) (b : Bool) : Rule := fun xs => p (b :: xs)
def join (root : Bool) (l r : Rule) : Rule
  | [] => root
  | false :: xs => l xs
  | true :: xs => r xs

-- The policy sees only the prefix of moves. At a pay node no choice is made.
def meets (p : Rule) (s k : Nat) : Game → Prop
  | .finish credit => s ≤ k + credit
  | .dead => False
  | .pay n g => meets p (s+n) k g
  | .pick l r => if p [] then meets (after p true) s k r else meets (after p false) s k l
  | .fork l r => meets (after p false) s k l ∧ meets (after p true) s k r

def possible (s k : Nat) (g : Game) := ∃ p, meets p s k g

theorem pick_iff (s k : Nat) (l r : Game) :
    possible s k (.pick l r) ↔ possible s k l ∨ possible s k r := by
  constructor
  · rintro ⟨p,h⟩
    rw [meets] at h
    cases t : p [] with
    | true => simp [t] at h; exact .inr ⟨_,h⟩
    | false => simp [t] at h; exact .inl ⟨_,h⟩
  · rintro (⟨p,h⟩|⟨p,h⟩)
    · exact ⟨join false p p,h⟩
    · exact ⟨join true p p,h⟩

theorem fork_iff (s k : Nat) (l r : Game) :
    possible s k (.fork l r) ↔ possible s k l ∧ possible s k r := by
  constructor
  · rintro ⟨p,h⟩
    rw [meets] at h
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  · rintro ⟨⟨p,a⟩,⟨q,b⟩⟩
    exact ⟨join false p q,a,b⟩

def cheaper : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)
def worse : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

def value (s : Nat) : Game → Option Nat
  | .finish credit => some (s-credit)
  | .dead => none
  | .pay n g => value (s+n) g
  | .pick l r => cheaper (value s l) (value s r)
  | .fork l r => worse (value s l) (value s r)

def within (k : Nat) (v : Option Nat) := ∃ a, v = some a ∧ a ≤ k

theorem cheap_iff (k : Nat) (x y : Option Nat) :
    within k (cheaper x y) ↔ within k x ∨ within k y := by
  cases x <;> cases y <;> simp [within,cheaper] <;> omega
theorem worse_iff (k : Nat) (x y : Option Nat) :
    within k (worse x y) ↔ within k x ∧ within k y := by
  cases x <;> cases y <;> simp [within,worse] <;> omega

theorem exact_budget (g : Game) (s k : Nat) :
    within k (value s g) ↔ possible s k g := by
  induction g generalizing s with
  | finish c =>
    simp [value,within,possible,meets]
  | dead => simp [value,within,possible,meets]
  | pay n g h =>
    rw [value,h]
    simp only [possible,meets]
  | pick l r a b => rw [value,cheap_iff,a,b,pick_iff]
  | fork l r a b => rw [value,worse_iff,a,b,fork_iff]

theorem minimum (g : Game) (s v : Nat) :
    value s g = some v ↔ possible s v g ∧ ∀ k, possible s k g → v ≤ k := by
  constructor
  · intro e
    refine ⟨(exact_budget g _ _).1 ⟨v,e,Nat.le_refl _⟩,?_⟩
    intro k h
    obtain ⟨d,h,c⟩ := (exact_budget g _ _).2 h
    rw [e] at h
    exact (Option.some.inj h) ▸ c
  · rintro ⟨h,lo⟩
    obtain ⟨d,e,c⟩ := (exact_budget g _ _).2 h
    have dOK := (exact_budget g s d).1 ⟨d,e,Nat.le_refl _⟩
    rw [Nat.le_antisymm c (lo d dOK)] at e
    exact e

theorem fail_iff (g : Game) (s : Nat) :
    value s g = none ↔ ∀ k, ¬ possible s k g := by
  constructor
  · intro h k a
    obtain ⟨v,t,_⟩ := (exact_budget g s k).2 a
    simp [h] at t
  · intro h
    cases z : value s g with
    | none => rfl
    | some v => exact False.elim (h v ((exact_budget g s v).1 ⟨v,z,Nat.le_refl _⟩))

-- If each branch sees a different optimal first action, revealing that
-- branch after choosing can matter. No policy can read a future fork.
theorem clairvoyance (a b c d : Game) (s k : Nat) :
    possible s k (.pick (.fork a b) (.fork c d)) →
    possible s k (.fork (.pick a c) (.pick b d)) := by
  simp only [pick_iff,fork_iff]
  rintro (⟨h,i⟩|⟨h,i⟩)
  · exact ⟨.inl h,.inl i⟩
  · exact ⟨.inr h,.inr i⟩

theorem strict_info :
    let a := Game.finish 0
    let b := Game.pay 1 a
    possible 0 0 (.fork (.pick a b) (.pick b a)) ∧
    ¬possible 0 0 (.pick (.fork a b) (.fork b a)) := by
  dsimp only
  simp only [← exact_budget]
  simp [within,value,cheaper,worse]
end Horizon
