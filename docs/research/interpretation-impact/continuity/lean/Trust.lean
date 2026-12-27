import Alignment
namespace Trust
open Audit46 Trace46 Chronicle HistoryWindow Supports Provenance Origin
variable {X A W E V I R N : Type} (f : Packet X A W E V)
variable (doc : E → N) (origin : I → N) (k : Nat) (g : Net R E) (init : R → Prop)

-- Each channel may have a different certificate and a different closed set.
-- Only the channels actually protecting separation need a certificate.
def protects (poss : Scenario R N → Prop) (hi : E → N → Prop)
    (seen dead : E → R → Prop) (q : E) :=
  Valid g (fun r => init r ∧ seen q r ∧ ¬dead q r) q ∧
  ∀ z, poss z → Whole z.2 (doc q) (hi q) ∧ (∀ r, seen q r → deaths z.1 r → dead q r)

theorem localPositive (c : Evidence f) (poss : Scenario R N → Prop)
    (hi : E → N → Prop) (seen dead : E → R → Prop)
    (probe : ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
      ∀ xs : List I, xs.length ≤ 2*k →
        ∃ q, active f q ∧ protects doc g init poss hi seen dead q ∧
          (∀ i ∈ xs, ¬hi q (origin i)) ∧ f.model.read a q ≠ f.model.read b q) :
    unique f (obscured doc origin k g init poss) := by
  apply (joint f doc origin k g init poss c).2
  intro a b ha hb ne z t hz ht u v hu hv
  obtain ⟨q,m,⟨liveQ,s⟩,free,diff⟩ := probe a b ha hb ne (u++v) (by rw [List.length_append]; omega)
  refine ⟨q,m,Receipt.accept g init q _ _ _ (s z hz).2 liveQ,
    Receipt.accept g init q _ _ _ (s t ht).2 liveQ,?_,?_,diff⟩
  · rintro ⟨i,w,p⟩
    exact free i (List.mem_append.mpr (.inl w)) (upper (s z hz).1 p)
  · rintro ⟨i,w,p⟩
    exact free i (List.mem_append.mpr (.inr w)) (upper (s t ht).1 p)

-- A proved interruption or a proved dependency suffices for the negative test.
-- Its paths must be realized in the same scenario on each side.
def lostAt (z : Scenario R N) (xs : List I) (q : E) :=
  (∃ dead, (∀ r, dead r → deaths z.1 r) ∧ Cut g init dead q) ∨
    Groups48.hit (footprint doc origin z.2) xs q

theorem lostIff (z : Scenario R N) (xs : List I) (q : E) :
    lostAt doc origin g init z xs q ↔ ¬Valid g (retained init z.1) q ∨
      Groups48.hit (footprint doc origin z.2) xs q := by
  constructor
  · rintro (⟨d,h,c⟩ | b)
    · exact .inl (Receipt.reject g init q d _ h c)
    · exact .inr b
  · rintro (n|b)
    · exact .inl ⟨deaths z.1,fun _ => id,(propagate g init z.1 q).1 n⟩
    · exact .inr b

theorem localNegative (c : Evidence f) (poss : Scenario R N → Prop)
    (a b : W) (ha : a ∈ f.rows) (hb : b ∈ f.rows) (ne : f.model.target a ≠ f.model.target b)
    (z t : Scenario R N) (hz : poss z) (ht : poss t)
    (u v : List I) (hu : u.length ≤ k) (hv : v.length ≤ k)
    (bad : ∀ q, active f q → f.model.read a q ≠ f.model.read b q →
       lostAt doc origin g init z u q ∨ lostAt doc origin g init t v q) :
    ¬unique f (obscured doc origin k g init poss) := by
  intro safe
  obtain ⟨q,h,x,y,i,j,d⟩ := (joint f doc origin k g init poss c).1 safe a b ha hb ne z t hz ht u v hu hv
  rcases bad q h d with l|r
  · exact ((lostIff doc origin g init z u q).1 l).elim (fun no => no x) i
  · exact ((lostIff doc origin g init t v q).1 r).elim (fun no => no y) j
end Trust
