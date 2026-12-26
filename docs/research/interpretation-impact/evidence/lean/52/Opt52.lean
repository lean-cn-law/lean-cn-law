import Solve52
namespace Opt52
open Adaptive Tree52 Pool52 Solve52
variable {T X Q Y : Type}
def upto (f : Nat → Option T) : Nat → Option (Nat × T)
  | 0 => (f 0).map fun t => (0,t)
  | n+1 =>
    match upto f n with
    | some a => some a
    | none => (f (n+1)).map fun t => (n+1,t)

theorem fails (f : Nat → Option T) (n : Nat) :
    upto f n = none ↔ ∀ i, i ≤ n → f i = none := by
  induction n with
  | zero =>
    simp [upto]
  | succ n ih =>
    rw [upto]
    cases e : upto f n with
    | some a =>
      constructor
      · intro h; cases h
      · intro h
        have r := ih.mpr fun i l => h i (by omega)
        rw [e] at r
        cases r
    | none =>
      change (f (n+1)).map _ = none ↔ _
      rw [Option.map_eq_none_iff]
      constructor
      · intro c i lt
        by_cases le : i ≤ n
        · exact ih.mp e i le
        · rwa [show i = n+1 by omega]
      · exact fun g => g _ (Nat.le_refl _)

theorem minimum (f : Nat → Option T) (n j : Nat) (a : T) (hit : upto f n = some (j,a)) :
    f j = some a ∧ ∀ i, i < j → f i = none := by
  induction n with
  | zero =>
    rw [upto] at hit
    cases e : f 0 <;> rw [e] at hit
    · cases hit
    · cases hit
      exact ⟨e,fun i lt => (Nat.not_lt_zero i lt).elim⟩
  | succ n ih =>
    rw [upto] at hit
    cases e : upto f n <;> rw [e] at hit
    · cases h : f (n+1) with
      | none => simp [h] at hit
      | some v =>
        simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨h,fun i lt => (fails f n).mp e i (by omega)⟩
    · cases hit; exact ih e

variable [DecidableEq Y] (read : X → Q → Bool) (out : X → Y) (price : Q → Nat)
    (qs : List Q) (y : Y) (xs : List X)
def plan := upto (solve read out price qs y xs.length xs) (total price qs)

/-- This is exact over every finite adaptive tree, including zero-cost nodes
and repeated questions, with one feasible joint state per path. -/
theorem optimal (cost : Nat) (t : Plan Q Y) (h : plan read out price qs y xs = some (cost,t)) :
    good read out price qs xs cost t ∧ ∀ j, doable read out price qs xs j → cost ≤ j := by
  obtain ⟨e,l⟩ := minimum _ _ _ _ h
  refine ⟨sound _ _ _ _ _ _ _ _ _ e,?_⟩
  intro j u
  obtain ⟨s,v⟩ := (synthesis read out price qs y xs j).mpr u
  by_cases lt : j < cost
  · rw [l j lt] at v; cases v
  · omega

theorem impossible : plan read out price qs y xs = none ↔ ¬sufficient read out qs xs := by
  constructor
  · intro no e
    obtain ⟨s,h⟩ := (synthesis read out price qs y xs _).mpr (askAll read out price qs y xs e)
    rw [(fails _ _).mp no _ (Nat.le_refl _)] at h
    cases h
  · intro no
    apply (fails _ _).mpr
    intro i _
    cases h : solve read out price qs y xs.length xs i with
    | none => rfl
    | some t => exact (no (noBypass read out price qs xs i
        ((synthesis _ _ _ _ _ _ _).mp ⟨t,h⟩))).elim

theorem collision : plan read out price qs y xs = none ↔
    ∃ x ∈ xs, ∃ z ∈ xs, out x ≠ out z ∧ ∀ q ∈ qs, read x q = read z q := by
  rw [impossible]
  constructor
  · intro n
    apply Classical.byContradiction
    intro miss
    exact n fun x m z l eq => Classical.byContradiction fun ne => miss ⟨x,m,z,l,ne,eq⟩
  · rintro ⟨x,m,z,l,ne,e⟩ s
    exact ne (s x m z l e)
end Opt52

#print axioms Opt52.fails
#print axioms Opt52.minimum
#print axioms Opt52.optimal
#print axioms Opt52.impossible
#print axioms Opt52.collision
