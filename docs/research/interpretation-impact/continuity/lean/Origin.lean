import Provenance
import Window
namespace Origin
open Audit46 Trace46 Chronicle HistoryWindow Supports Provenance
variable {X A W E V I R N : Type} (f : Packet X A W E V)
variable (doc : E → N) (origin : I → N) (k : Nat) (g : Net R E) (init : R → Prop)

-- A scenario is one joint assignment of history and dependency graph.
-- The two realisations explaining an identical report need not be the same.
abbrev Scenario (R N : Type) := List (Event R) × (N → N → Prop)
def obscured (poss : Scenario R N → Prop) : Family E := fun m =>
  ∃ z, poss z ∧ ∃ us : List I, us.length ≤ k ∧
    m = fun q => Cut g init (dropped z.1) q ∨ Groups48.hit (footprint doc origin z.2) us q

theorem joint (poss : Scenario R N → Prop) (c : Evidence f) :
    unique f (obscured doc origin k g init poss) ↔
      ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
      ∀ z t, poss z → poss t → ∀ u v : List I, u.length ≤ k → v.length ≤ k →
      ∃ q, active f q ∧ Valid g (retained init z.1) q ∧ Valid g (retained init t.1) q ∧
        ¬ Groups48.hit (footprint doc origin z.2) u q ∧
        ¬ Groups48.hit (footprint doc origin t.2) v q ∧ f.model.read a q ≠ f.model.read b q := by
  rw [collisionTest f c]
  constructor
  · intro test a b l n ne z t az at' u v hu hv
    obtain ⟨q,m,x,y,d⟩ := test a b l n ne _ _ ⟨z,az,u,hu,rfl⟩ ⟨t,at',v,hv,rfl⟩
    exact ⟨q,m,Classical.byContradiction fun h => x (.inl ((propagate g init z.1 q).1 h)),
      Classical.byContradiction fun h => y (.inl ((propagate g init t.1 q).1 h)),
      fun h => x (.inr h),fun h => y (.inr h),d⟩
  · rintro test a b l n ne _ _ ⟨z,az,u,hu,rfl⟩ ⟨t,at',v,hv,rfl⟩
    obtain ⟨q,m,x,y,i,j,d⟩ := test a b l n ne z t az at' u v hu hv
    exact ⟨q,m,fun h => h.elim (fun v => (propagate g init z.1 q).2 v x) i,
      fun h => h.elim (fun v => (propagate g init t.1 q).2 v y) j,d⟩

def criterion (hi : N → N → Prop) (seen dead : R → Prop) :=
  ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
    ∀ xs : List I, xs.length ≤ 2*k →
    ∃ q, active f q ∧ Valid g (fun r => init r ∧ seen r ∧ ¬dead r) q ∧
      ¬Groups48.hit (footprint doc origin hi) xs q ∧ f.model.read a q ≠ f.model.read b q

def bounded (hi : N → N → Prop) (seen dead : R → Prop) (z : Scenario R N) :=
  consistent seen dead z.1 ∧ ∀ x y, z.2 x y → hi x y

-- Independent of tightness: this direction works under arbitrary correlation.
theorem sound (poss : Scenario R N → Prop) (c : Evidence f) (hi : N → N → Prop)
    (seen dead : R → Prop) (fits : ∀ z, poss z → bounded hi seen dead z)
    (yes : criterion f doc origin k g init hi seen dead) :
    unique f (obscured doc origin k g init poss) := by
  apply (joint f doc origin k g init poss c).2
  intro a b l n ne z t p r u v hu hv
  obtain ⟨q,m,w,d,i⟩ := yes a b l n ne (u++v) (by rw [List.length_append]; omega)
  have old := (supportCertificate g init q seen dead).2 w
  refine ⟨q,m,old _ (fits z p).1,old _ (fits t r).1,?_,?_,i⟩
  · rintro ⟨j,h,e⟩
    exact d ⟨j,List.mem_append.mpr (.inl h),extend (fits z p).2 e⟩
  · rintro ⟨j,h,e⟩
    exact d ⟨j,List.mem_append.mpr (.inr h),extend (fits t r).2 e⟩

-- A common worst completion is sufficient for necessity. It is not assumed
-- by sound. Nonempty actual target domain is a separate release condition.
theorem tight (poss : Scenario R N → Prop) (c : Evidence f) (hi : N → N → Prop)
    (seen dead : R → Prop) (fits : ∀ z, poss z → bounded hi seen dead z)
    (attained : poss ([block (fun r => ¬seen r ∨ dead r)],hi)) :
    unique f (obscured doc origin k g init poss) ↔ criterion f doc origin k g init hi seen dead := by
  refine ⟨?_,sound f doc origin k g init poss c hi seen dead fits⟩
  intro ok a b ha hb ne xs l
  obtain ⟨q,m,w,_,nu,nv,i⟩ := (joint f doc origin k g init poss c).1 ok a b ha hb ne
    _ _ attained attained (xs.take k) (xs.drop k) (List.length_take_le _ _)
      (by rw [List.length_drop]; omega)
  refine ⟨q,m,?_,?_,i⟩
  · have v := (original g init q _).1 w
    rw [realizes] at v
    exact enlarge g (a := live init (fun r => ¬seen r ∨ dead r))
      (fun r p => ⟨p.1,Classical.byContradiction fun e => p.2 (.inl e),fun e => p.2 (.inr e)⟩) v
  · intro hit
    have e := (Groups48.union (footprint doc origin hi) (xs.take k) (xs.drop k) q).mp
    rw [List.take_append_drop] at e
    exact (e hit).elim nu nv

theorem endToEnd (c : Evidence f) (hi : N → N → Prop) (seen dead : R → Prop) :
    let poss := bounded hi seen dead
    ((∃ x, f.domain x) ∧ (∃ z, poss z) ∧ unique f (obscured doc origin k g init poss)) ↔
    ((∃ w, w ∈ f.rows) ∧ criterion f doc origin k g init hi seen dead) := by
  intro poss
  have feasible : poss ([block (fun r => ¬seen r ∨ dead r)],hi) := by
    refine ⟨?_,fun _ _ => id⟩
    intro r m
    rw [realizes]
    exact or_iff_right (fun u => u m)
  have eq := tight f doc origin k g init poss c hi seen dead (fun _ => id) feasible
  rw [eq, and_iff_right (show ∃ z, poss z from ⟨_,feasible⟩)]
  exact and_congr (inhabited_iff f c) Iff.rfl
end Origin
