import Anchor59
namespace Width59
open Mask59 Refine59 Anchor59
def seek (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n+1 => match seek test n with
    | some v => some v
    | none => if test (n+1) then some (n+1) else none

theorem noneIff (f : Nat → Bool) (n : Nat) :
    seek f n = none ↔ ∀ k ≤ n, f k ≠ true := by
  induction n with
  | zero => cases h : f 0 <;> simp [seek,h]
  | succ n ih =>
    have step : seek f (n+1) = none ↔ seek f n = none ∧ f (n+1) ≠ true := by
      cases h : seek f n <;> cases b : f (n+1) <;> simp [seek,h,b]
    rw [step,ih]
    constructor
    · rintro ⟨prior,last⟩ k le
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · exact eq.symm ▸ last
      · exact prior k (by omega)
    · exact fun h => ⟨fun j le => h j (by omega),h _ (by omega)⟩

theorem chosen (f : Nat → Bool) {n k : Nat} (ok : seek f n = some k) :
    k ≤ n ∧ f k = true ∧ ∀ j < k, f j ≠ true := by
  induction n with
  | zero =>
    cases h : f 0 <;> simp [seek,h] at ok
    subst k
    simp [h]
  | succ n ih =>
    cases r : seek f n with
    | some v =>
      have e : v = k := Option.some.inj (by simpa only [seek,r] using ok)
      subst v
      exact ⟨Nat.le_succ_of_le (ih r).1,(ih r).2⟩
    | none =>
      cases b : f (n+1) <;> simp [seek,r,b] at ok
      subst k
      exact ⟨Nat.le_refl _,b,fun j lt => (noneIff f n).mp r j (by omega)⟩

variable {T D W V A : Type} (t : List T) (tags : List D)
    (obs : Site T D → W → V) (pairs : List (W × W)) (out : W → A)
theorem monotone {k l : Nat} (le : k ≤ l) (h : Safe t tags obs pairs out k) :
    Safe t tags obs pairs out l :=
  fun p m eq => h p m (fun a ha => eq a (expands le ha))

theorem bounded (k : Nat) (h : Safe t tags obs pairs out k) :
    Safe t tags obs pairs out ((t.length+1)/2) :=
  fun p m eq => h p m (fun a ha => eq a (cap t tags a k ha))

variable [DecidableEq T] [DecidableEq D] [DecidableEq V] [DecidableEq A]
def test (k : Nat) := (solve (Input t tags obs pairs out k)).witness.isNone
def width := seek (test t tags obs pairs out) ((t.length+1)/2)

theorem testIff (k : Nat) :
    test t tags obs pairs out k = true ↔ Safe t tags obs pairs out k := by
  rw [← decideIff]
  simp [test]

theorem optimal {k : Nat} (ok : width t tags obs pairs out = some k) :
    ∀ l, Safe t tags obs pairs out l ↔ k ≤ l := by
  have spec := chosen (test t tags obs pairs out) ok
  have safe := (testIff t tags obs pairs out k).mp spec.2.1
  intro l
  exact ⟨fun h => Nat.le_of_not_lt fun lt =>
    spec.2.2 l lt ((testIff t tags obs pairs out l).mpr h),
    fun le => monotone t tags obs pairs out le safe⟩

theorem impossible : width t tags obs pairs out = none ↔
    ∃ p ∈ pairs, out p.1 ≠ out p.2 ∧
      ∀ k a, spell t tags k a → obs a p.1 = obs a p.2 := by
  unfold width
  rw [noneIff]
  let m := (t.length+1)/2
  constructor
  · intro no
    apply Classical.byContradiction
    intro miss
    apply no m (by exact Nat.le_refl _)
    apply (testIff t tags obs pairs out m).mpr
    intro p hp eq
    exact Classical.byContradiction fun diff =>
      miss ⟨p,hp,diff,fun k a h => eq a (cap t tags a k h)⟩
  · rintro ⟨p,mq,ne,all⟩ k _ yes
    exact ne ((testIff t tags obs pairs out k).mp yes p mq (all k))
end Width59
#print axioms Width59.noneIff
#print axioms Width59.chosen
#print axioms Width59.monotone
#print axioms Width59.bounded
#print axioms Width59.testIff
#print axioms Width59.optimal
#print axioms Width59.impossible
