import Sparse59
import Width59
namespace Cost59
open Sparse59 Mask59 Anchor59 Width59
variable {T D W V A : Type}
def cheapest (bad : Nat) (fee : A → Nat) : List A → Nat
  | [] => bad
  | x::xs => min (fee x) (cheapest bad fee xs)

theorem low (bad k : Nat) (hk : k < bad) (fee : A → Nat) (xs : List A) :
    cheapest bad fee xs ≤ k ↔ ∃ x ∈ xs, fee x ≤ k := by
  induction xs with
  | nil => simp [cheapest,Nat.not_le.mpr hk]
  | cons a t ih =>
    have join (x y : Nat) : min x y ≤ k ↔ x ≤ k ∨ y ≤ k := by omega
    simp [cheapest,join,ih]

def hardest (fee : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => max (fee x) (hardest fee xs)
theorem high (k : Nat) (fee : A → Nat) (xs : List A) :
    hardest fee xs ≤ k ↔ ∀ x ∈ xs, fee x ≤ k := by
  induction xs with
  | nil => simp [hardest]
  | cons a t ih => simp [hardest,Nat.max_le,ih]

variable [DecidableEq T] [DecidableEq D] [DecidableEq V] [DecidableEq A]
    (t : List T) (tags : List D) (rows : List (Entry D))
    (f : Site T D → W → V) (pairs : List (W × W)) (out : W → A)

def fee (p : W × W) (a : Entry D) : Nat :=
  if a.1 ∈ tags ∧ a.2.length = t.length ∧ f (encode t a) p.1 ≠ f (encode t a) p.2
  then blocks a.2 else budget t + 1
def cost (p : W × W) : Nat :=
  if out p.1 = out p.2 then 0 else cheapest (budget t+1) (fee t tags f p) rows
def score := hardest (cost t tags rows f out) pairs

omit [DecidableEq T] in
theorem one (p : W × W) (k : Nat) (hk : k ≤ budget t) :
    cost t tags rows f out p ≤ k ↔
      (out p.1 ≠ out p.2 → ∃ a ∈ rows, legal t tags a ∧ blocks a.2 ≤ k ∧
        f (encode t a) p.1 ≠ f (encode t a) p.2) := by
  unfold cost
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [low _ _ (by omega)]
    simp only [ne_eq,h,not_false_eq_true,true_implies]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    unfold fee
    unfold legal
    split
    · rename_i h
      exact ⟨fun l => ⟨⟨h.1,h.2.1⟩,l,h.2.2⟩,fun p => p.2.1⟩
    · rename_i h
      exact ⟨fun l => by omega,fun g => False.elim (h ⟨g.1.1,g.1.2,g.2.2⟩)⟩

theorem sharp (k : Nat) (hk : k ≤ budget t) :
    score t tags rows f pairs out ≤ k ↔ Safe t tags (observe t tags rows f) pairs out k := by
  rw [score,high,separated]
  exact forall_congr' fun p => forall_congr' fun _ => (one t tags rows f out p k hk).trans
    (imp_congr_right fun _ => (character t tags rows f k p).symm)

def fast := let n := score t tags rows f pairs out
            if n ≤ budget t then some n else none

theorem exactFast :
    fast t tags rows f pairs out = width t tags (observe t tags rows f) pairs out := by
  let w := width t tags (observe t tags rows f) pairs out
  let m := score t tags rows f pairs out
  let cap := budget t
  unfold fast
  change (if m ≤ cap then some m else none) = w
  cases e : w with
  | none =>
    have fail := (noneIff (test t tags (observe t tags rows f) pairs out) cap).mp e
    have no : ¬ m ≤ cap := fun small => fail cap (Nat.le_refl _) <|
      (testIff t tags _ pairs out cap).mpr
        ((sharp t tags rows f pairs out cap (Nat.le_refl _)).mp small)
    rw [ite_eq_right no]
  | some k =>
    have bound : k ≤ cap := (chosen (test t tags (observe t tags rows f) pairs out) e).1
    have opt := optimal t tags (observe t tags rows f) pairs out e
    have below : m ≤ k := (sharp t tags rows f pairs out k bound).mpr <| (opt k).mpr (Nat.le_refl _)
    have small := Nat.le_trans below bound
    have inv : k ≤ m := (opt m).mp ((sharp t tags rows f pairs out m small).mp (Nat.le_refl _))
    rw [ite_eq_left small,Nat.le_antisymm below inv]
end Cost59
#print axioms Cost59.low
#print axioms Cost59.high
#print axioms Cost59.one
#print axioms Cost59.sharp
#print axioms Cost59.exactFast
