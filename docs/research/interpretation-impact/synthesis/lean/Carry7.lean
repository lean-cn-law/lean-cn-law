import Haikou7
/- Do not use shared names to identify two dossiers. A typed, admitted
   correspondence is input. Images allow splits, mergers, and omission.
   This theorem is about counterexample coverage, not about restoring a
   digital signature or multiplying the number of independent sources. -/
namespace S7.Carry
open S7.System
variable {E F : Type} (R : E → F → Prop) (s : E → Prop)
def image (j : F) := ∃ i, s i ∧ R i j
def back (q : F → Prop) (i : E) := ∃ j, R i j ∧ q j
def pull (b : S7.System F) : S7.System E :=
  ⟨fun r => ∃ q, b.row q ∧ r = back R q⟩

theorem onRow (q : F → Prop) :
    hit (image R s) q ↔ hit s (back R q) := by
  constructor
  · rintro ⟨j,⟨i,u,v⟩,w⟩
    exact ⟨i,u,j,v,w⟩
  · rintro ⟨i,u,j,v,w⟩
    exact ⟨j,⟨i,u,v⟩,w⟩

theorem onAll (b : S7.System F) : b.safe (image R s) ↔ (pull R b).safe s := by
  constructor
  · rintro h _ ⟨q,y,rfl⟩
    exact (onRow R s q).mp (h q y)
  · intro h q y
    exact (onRow R s q).mpr (h _ ⟨q,y,rfl⟩)

theorem transport (a : S7.System E) (b : S7.System F) :
    (∀ t, a.safe t → b.safe (image R t)) ↔ a.covers (pull R b) := by
  simp only [onAll]
  exact a.universal _

-- Finite OLD alphabet suffices, even if the new alphabet is infinite.
theorem after (a : S7.System E) (b : S7.System F)
    (xs : List E) (full : ∀ i, i ∈ xs) (old : a.safe s) :
    b.safe (image R s) ↔ (a.basis (pull R b)).safe s :=
  (onAll R s b).trans (a.replay _ s xs full old)

variable {N J W M K V : Type} (a : Register N E J) (b : Register M F K)
theorem admitted {bad : W → Prop} {d : W → Prop} {r : E → W → Prop}
    {k : Nat} {all : E → Prop} (p : V → Prop) (l : Nat) (d' : V → Prop)
    (r' : F → V → Prop) (all' : F → Prop) (xs : List E)
    (full : ∀ i, i ∈ xs) (old : a.support bad k d r all s) :
    b.support p l d' r' all' (image R s) ↔
      (∀ j, image R s j → all' j) ∧ (∃ x, b.lo all' l d' r' x) ∧
        ((a.test bad k d r).basis (pull R (b.test p l d' r'))).safe s := by
  unfold Register.support
  rw [after R s _ _ xs full old.2.2]

-- Identifying two packages or bidders by procurement number alone can
-- invent evidence for the next party. This is a hypothetical bad join.
open S7.Haikou
def byNumber (a b : Address) := a.purchase = b.purchase
def one (x : Address) : S7.System Address := ⟨fun r => r = (· = x)⟩
theorem tooLoose :
    let s := (· = oldKey)
    (one second).safe (image byNumber s) ∧
    ¬ (one second).safe (image Eq s) ∧
    (one otherLot).safe (image byNumber s) ∧
    ¬ (one otherLot).safe (image Eq s) := by
  have yes (u : Address) (h : byNumber oldKey u) :
      (one u).safe (image byNumber (· = oldKey)) := by
    rintro r y
    change r = (· = u) at y
    subst r
    exact ⟨u,⟨oldKey,rfl,h⟩,rfl⟩
  have no (u : Address) (ne : oldKey ≠ u) :
      ¬ (one u).safe (image Eq (· = oldKey)) := by
    intro h
    obtain ⟨i,⟨j,y,z⟩,k⟩ := h (· = u) rfl
    exact ne (y.symm.trans (z.trans k))
  exact ⟨yes _ rfl,no _ (by decide),yes _ rfl,no _ (by decide)⟩

-- The old residual basis is least among actual rows for all selections.
-- A restricted, nonempty family may require strictly fewer tests.
def noneNeeded : S7.System Bool := ⟨fun _ => False⟩
def needTrue : S7.System Bool := ⟨fun q => q = (· = true)⟩
def fixedMenu (s : Bool → Prop) := s true
theorem restriction :
    (∃ s, fixedMenu s ∧ noneNeeded.safe s) ∧
    (∀ s, fixedMenu s → noneNeeded.safe s → needTrue.safe s) ∧
    ¬ noneNeeded.covers needTrue := by
  refine ⟨⟨fun _ => True,trivial,fun _ f => f.elim⟩,?_,?_⟩
  · intro s h _ r y
    change r = (· = true) at y
    subst r
    exact ⟨true,h,rfl⟩
  · intro h
    obtain ⟨_,u,_⟩ := h (· = true) rfl
    exact u.elim
end S7.Carry
