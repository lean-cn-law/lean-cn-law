import Fuse7
/- A genuine refinement can preserve BOTH full endpoint sets and every
   old implication yet break optimality. No priors on source independence. -/
namespace S7.Cheaper
open S6.Opposed

def prior : Register Bool Bool Unit := ⟨base,inspected⟩
def after : Register Bool Bool Unit := ⟨base,all⟩
def same (_ : Bool) (x : Bool) := x = false
def bad (w : Bool) := w = true
def exactOne (e : Bool) := fun i => i = e
open Classical
noncomputable def fee (s : Bool → Prop) : Nat :=
  (if s false then 7 else 0) + (if s true then 1 else 0)
def free (_ : Bool → Prop) := True

theorem tightens : prior.refines after :=
  (prior.exact after).mpr ⟨prior.self,fun _ _ => .inl trivial⟩

theorem validOne (c s : Bool → Prop) (w : Bool) :
    (Register.hi ⟨base,c⟩ s 1 all same w) ↔
      (∀ i, s i → c i → w = false) := by
  unfold Register.hi
  rw [base.secure c s 1 all same () (by decide)]
  constructor
  · rintro ⟨_,_,_,p⟩ i u v
    apply p i
    · refine ⟨u,?_⟩
      intro n m
      cases m with
      | start => exact v
      | up _ h => exact False.elim h
    · rintro ⟨_,_,_,_,_,o⟩
      exact o
  · intro p
    refine ⟨fun _ => none,trivial,trivial,?_⟩
    exact fun i u _ => p i u.1 (u.2 _ .start)

theorem identity (c s : Bool → Prop) :
    ((Register.mk base c).test bad 1 all same).safe s ↔ ∃ e, s e ∧ c e := by
  rw [Register.readAt]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h true rfl
    exact (validOne c s true).mpr fun i u v => False.elim (no ⟨i,u,v⟩)
  · rintro ⟨i,u,v⟩ w h g
    exact Bool.noConfusion (h.symm.trans ((validOne c s w).mp g i u v))

theorem endpoint (c : Bool → Prop) :
    ((Register.mk base c).lo all 1 all same false) :=
  ⟨fun _ => none,trivial,trivial,fun _ _ _ => rfl⟩

theorem twoPrices :
    (prior.test bad 1 all same).best (exactOne false) free fee ∧
    (after.test bad 1 all same).best (exactOne true) free fee ∧
    fee (exactOne false) = 7 ∧ fee (exactOne true) = 1 := by
  refine ⟨⟨trivial,(identity inspected _).mpr ⟨false,rfl,rfl⟩,?_⟩,
    ⟨trivial,(identity all _).mpr ⟨true,rfl,trivial⟩,?_⟩,?_,?_⟩
  · intro t _ lt p
    obtain ⟨i,u,h⟩ := (identity inspected _).mp p
    change i = false at h
    subst i
    simp [fee,exactOne,u] at lt
    omega
  · intro t _ lt p
    obtain ⟨i,u,_⟩ := (identity all _).mp p
    cases i <;> simp [fee,exactOne,u] at lt <;> omega
  · simp [fee,exactOne]
  · simp [fee,exactOne]

theorem sameDecision :
    prior.support bad 1 all same all (exactOne false) ∧
    after.support bad 1 all same all (exactOne false) ∧
    (∀ x, prior.lo all 1 all same x ↔ after.lo all 1 all same x) ∧
    (∀ x, prior.hi all 1 all same x ↔ after.hi all 1 all same x) ∧
    ¬ (after.test bad 1 all same).best (exactOne false) free fee := by
  have p : prior.support bad 1 all same all (exactOne false) :=
    ⟨fun _ _ => trivial,⟨false,endpoint inspected⟩,twoPrices.1.2.1⟩
  refine ⟨p,prior.disclosure bad after 1 all same tightens p,fun _ => Iff.rfl,?_,?_⟩
  · intro x
    exact ⟨fun h =>
      (validOne all all x).mpr fun _ _ _ => (validOne inspected all x).mp h false trivial rfl,
      (prior.narrow after all 1 all same tightens x).2⟩
  · intro best
    exact best.2.2 (exactOne true) trivial (by rw [twoPrices.2.2.1,twoPrices.2.2.2]; decide)
      twoPrices.2.1.2.1
end S7.Cheaper
