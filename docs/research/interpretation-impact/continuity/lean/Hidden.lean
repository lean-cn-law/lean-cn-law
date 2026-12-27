import FastTrace
namespace Trace46
open Audit46 Supports Chronicle
variable {X A W E V I R : Type} (f : Packet X A W E V)
variable (dep : I → E → Prop) (k : Nat) (g : Net R E) (init : R → Prop)
-- Histories in one observable fibre. A stale (untrusted) answer may be
-- arbitrary, not a recognisable erasure. No cross-history signature release.
def hidden (poss : List (Event R) → Prop) : Family E := fun b =>
  ∃ es, poss es ∧ ∃ xs : List I, xs.length ≤ k ∧
    b = fun q => Cut g init (dropped es) q ∨ Groups48.hit dep xs q

theorem uncertain (poss : List (Event R) → Prop) (c : Evidence f) :
    unique f (hidden dep k g init poss) ↔
      ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
      ∀ p r, poss p → poss r → ∀ u v : List I, u.length ≤ k → v.length ≤ k →
      ∃ q, active f q ∧ Valid g (retained init p) q ∧ Valid g (retained init r) q ∧
        ¬ Groups48.hit dep (u++v) q ∧ f.model.read a q ≠ f.model.read b q := by
  rw [collisionTest f c]
  constructor
  · intro test a b l n ne p r ap ar u v hu hv
    obtain ⟨q,m,x,y,d⟩ := test a b l n ne _ _ ⟨p,ap,u,hu,rfl⟩ ⟨r,ar,v,hv,rfl⟩
    exact ⟨q,m,Classical.byContradiction fun z => x (.inl ((propagate g init p q).1 z)),
      Classical.byContradiction fun z => y (.inl ((propagate g init r q).1 z)),
      fun h => ((Groups48.union dep u v q).mp h).elim
        (fun i => x (.inr i)) (fun i => y (.inr i)),d⟩
  · rintro test a b l n ne _ _ ⟨p,ap,u,hu,rfl⟩ ⟨r,ar,v,hv,rfl⟩
    obtain ⟨q,m,x,y,no,d⟩ := test a b l n ne p r ap ar u v hu hv
    exact ⟨q,m,fun h => h.elim (fun t => (propagate g init p q).2 t x)
      (fun z => no ((Groups48.union dep u v q).2 (.inl z))),
      fun h => h.elim (fun t => (propagate g init r q).2 t y)
      (fun z => no ((Groups48.union dep u v q).2 (.inr z))),d⟩

-- A common transcript joins alternative histories even if each history
-- individually leaves a perfect witness for both values.
theorem wrongOrder :
    (∀ bad : Bool, Fault38.safe (fun _ => True) (id : Bool → Bool) (fun x _ => x)
      (fun _ => True) (fun _ b => b = fun q => q = bad)) ∧
    ¬ Fault38.safe (fun _ => True) (id : Bool → Bool) (fun x _ => x)
      (fun _ => True) (fun _ b => ∃ bad : Bool, b = fun q => q = bad) := by
  refine ⟨?_,?_⟩
  · rintro bad x y r _ _ ⟨_,rfl,u⟩ ⟨_,rfl,v⟩
    have ne : (!bad) ≠ bad := by cases bad <;> decide
    exact (u (!bad) trivial ne).symm.trans (v (!bad) trivial ne)
  · intro h
    have z := h false true id trivial trivial
      ⟨_,⟨true,rfl⟩,fun q _ n => by cases q <;> simp_all⟩
      ⟨_,⟨false,rfl⟩,fun q _ n => by cases q <;> simp_all⟩
    exact Bool.noConfusion z
end Trace46
