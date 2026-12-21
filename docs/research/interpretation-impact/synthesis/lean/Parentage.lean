import Independent
/- A local certificate over *actual* parents. No acyclicity or fixed
   depth required. Uninspected parent lists are not negative evidence. -/
namespace S6
open S5Envelope
structure Trail (N E J : Type) where
  start : E → N
  parent : N → N → Prop
  origin : N → J → Prop

namespace Trail
variable {N E J I : Type} (a : Trail N E J)
inductive At (e : E) : N → Prop where
  | start : At e (a.start e)
  | up {n m} : At e n → a.parent n m → At e m

def lost (j : J) (e : E) := ∃ n, a.At e n ∧ a.origin n j
variable (b : File I) (dep : E → I → Prop) (s : E → Prop)

-- Frontiers can over-approximate. The same cover must work for all
-- affected claims of a given cause, not just for each path in isolation.
def Warrant :=
  ∃ (visit : E → N → Prop) (cover : J → I → Prop),
    (∀ e, s e → visit e (a.start e)) ∧
    (∀ e n m, s e → visit e n → a.parent n m → visit e m) ∧
    (∀ j, b.Cluster (cover j)) ∧
    (∀ e n j, s e → visit e n → a.origin n j → ∃ i, dep e i ∧ cover j i)

theorem parents : a.Warrant b dep s ↔ b.Each dep s a.lost := by
  constructor
  · rintro ⟨visit,cover,init,step,good,terminal⟩ j
    refine ⟨cover j,good j,?_⟩
    rintro e he ⟨n,t,c⟩
    have closed : ∀ l, a.At e l → visit e l := by
      intro l u
      induction u with
      | start => exact init e he
      | up _ h p => exact step e _ _ he p h
    exact terminal e n j he (closed n t) c
  · intro h
    let cover := fun j => Classical.choose (h j)
    have spec := fun j => Classical.choose_spec (h j)
    exact ⟨a.At,cover, fun _ _ => .start,fun _ _ _ _ i p => .up i p,
      fun j => (spec j).1,fun e n j hs v o => (spec j).2 e hs ⟨n,v,o⟩⟩

theorem audit (ok : b.OK) :
    a.Warrant b dep s ↔
      ∀ k, (File.outside a.lost k).Predicts (b.reduced k dep) s :=
  (a.parents b dep s).trans (b.allBudgets dep s a.lost ok)

-- A supervised upper ledger of losses suffices. Failure on the
-- lower ledger refutes a universal guarantee. Nothing follows merely
-- from failure on the upper ledger and success on the lower one.
theorem transfer {lo hi : J → E → Prop} (subset : ∀ j e, s e → lo j e → hi j e)
    (h : b.Each dep s hi) : b.Each dep s lo := by
  intro j
  obtain ⟨z,c,t⟩ := h j
  exact ⟨z,c,fun e u a => t e u (subset j e u a)⟩

theorem bounds (lo hi : J → E → Prop)
    (p : ∀ j e, s e → lo j e → a.lost j e) (q : ∀ j e, s e → a.lost j e → hi j e) :
    (b.Each dep s hi → a.Warrant b dep s) ∧ (¬ b.Each dep s lo → ¬ a.Warrant b dep s) :=
  ⟨fun h => (a.parents b dep s).mpr (transfer b dep s q h),
   fun no yes => no (transfer b dep s p ((a.parents b dep s).mp yes))⟩

-- Missing a shared upstream cause may destroy every restriction.
variable {W : Type}
theorem blackbox (j : J) (blind : ∀ e, s e → a.lost j e) (k : Nat) (nz : 0 < k)
    (d : W → Prop) (report : E → W → Prop) (w : W) :
    ((File.outside a.lost k).observe d report).May s w ↔ d w := by
  constructor
  · rintro ⟨_,i,_,_⟩
    exact i
  · intro i
    exact ⟨fun _ => some j,i,trivial,
      fun e u left => (left ⟨⟨0,nz⟩,j,rfl,blind e u⟩).elim⟩

theorem noFreeRelease (j : J) (blind : ∀ e, s e → a.lost j e)
    (k : Nat) (nz : 0 < k) (d : W → Prop) (report : E → W → Prop) (p : W → Prop) :
    ((File.outside a.lost k).observe d report).Release s p ↔
      (∃ w, d w) ∧ ∀ w, d w → p w := by
  unfold S5Trust.Model.Release S5Trust.Model.Live S5Trust.Model.Entails
  simp only [a.blackbox s j blind k nz d report]
end Trail
end S6
