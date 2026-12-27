import Supports
import Noisy
namespace Trace46
open Audit46 Supports Chronicle
variable {X A W E V I R : Type} (f : Packet X A W E V)
variable (dep : I → E → Prop) (k : Nat)

-- A finite external catalogue is enough if its action covers every allowed
-- footprint ON THE ACTIVE MENU. Exact equality of latent source identifiers
-- and completeness outside the menu are unnecessary.
def catalog (B : List (List I)) :=
  (∀ a ∈ B, a.length ≤ k) ∧ ∀ xs : List I, xs.length ≤ k →
    ∃ a ∈ B, ∀ e, active f e → Groups48.hit dep xs e → Groups48.hit dep a e

variable [hitDec : ∀ l q, Decidable (Groups48.hit dep l q)]
def screen (B : List (List I)) (w : W) (r : E → Bool) : Bool :=
  B.any fun a => (tab f).menu.all fun q =>
    decide (Groups48.hit dep a q) || (r q == f.model.read w q)

theorem screen_correct (B : List (List I)) (cat : catalog f dep k B) :
    correct f (damage dep k) (screen f dep B) := by
  intro w _ r
  simp only [screen,List.any_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨a,ma,h⟩
    exact ⟨_,⟨a,cat.1 a ma,rfl⟩,fun q u no => (h q u).resolve_left no⟩
  · rintro ⟨_,⟨xs,n,rfl⟩,read⟩
    obtain ⟨a,t,h⟩ := cat.2 xs n
    refine ⟨a,t,fun q u => ?_⟩
    by_cases b : Groups48.hit dep xs q
    · exact .inl (h q u b)
    · exact .inr (read q u b)

variable (g : Net R E) (init : R → Prop)
-- Only uninterrupted supports may carry OLD provenance. A fresh issue can
-- rebuild a new plan in a fresh session; it does not revive that old ticket.
def inventory (es : List (Event R)) :=
  ∀ q ∈ f.model.menu, f.held q = true ↔ Valid g (retained init es) q

def survivingPairs (es : List (Event R)) :=
  ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
    ∀ xs : List I, xs.length ≤ 2*k →
      ∃ q ∈ f.model.menu, f.model.read a q ≠ f.model.read b q ∧
        ¬ Groups48.hit dep xs q ∧ ¬ Cut g init (dropped es) q

omit hitDec in
theorem after (es : List (Event R)) (h : inventory f g init es) :
    survives f dep k ↔ survivingPairs f dep k g init es := by
  constructor
  · intro test a b l r ne xs n
    obtain ⟨q,m,d,o⟩ := test a b l r ne xs n
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact ⟨q,u,d,o,fun z => (propagate g init es q).2 z ((h q u).1 v)⟩
  · intro test a b l r ne xs n
    obtain ⟨q,m,d,o,u⟩ := test a b l r ne xs n
    have v := Classical.byContradiction fun nv => u ((propagate g init es q).1 nv)
    exact ⟨q,List.mem_filter.mpr ⟨m,(h q m).2 v⟩,d,o⟩

variable [DecidableEq E] [DecidableEq V] [Inhabited V]
def gate (B : List (List I)) :=
  let samples := expand f (screen f dep B)
  Policy.live f.history && !f.rows.isEmpty &&
    Policy.can (paper f) samples (samples.length * ((tab f).menu.map f.model.price).sum)

theorem complete (c : Evidence f) (B : List (List I)) (cat : catalog f dep k B)
    (src : Nat → Event R) (a len : Nat) (xs : List (Nat × Event R))
    (bindLog : Policy.live f.history = true ↔ linked src a (a+len) xs)
    (inv : inventory f g init (xs.map Prod.snd)) :
    gate f dep B = true ↔ xs = fetch src a len ∧ (∃ x, f.domain x) ∧
       survivingPairs f dep k g init ((fetch src a len).map Prod.snd) := by
  have inhabited : (!f.rows.isEmpty) = true ↔ ∃ x, f.domain x := by
    rw [inhabited_iff f c]
    cases f.rows <;> simp
  simp only [gate,Bool.and_eq_true,bindLog,anchored,inhabited,
    decideAll f (damage dep k) _ c (screen_correct f dep k B cat),
    priceOfFault f dep k c,after f dep k g init _ inv,and_assoc]
  exact and_congr_right fun e => by rw [e]

-- Without an exact domain, under-approximated observations and overestimated
-- dependencies only give a sufficient release test if every true row is covered.
omit hitDec [DecidableEq E] [DecidableEq V] [Inhabited V] in
theorem oneWay (m : Family E)
    (cover : ∀ x, f.domain x → ∃ w ∈ f.rows, tied f x w)
    (ok : rowsUnique f m) : unique f m := by
  intro x y r hx hy px py
  obtain ⟨a,ha,t⟩ := cover x hx
  obtain ⟨b,hb,u⟩ := cover y hy
  exact t.1.trans ((ok a b r ha hb ((agree f t m r).1 px)
    ((agree f u m r).1 py)).trans u.1.symm)
end Trace46
