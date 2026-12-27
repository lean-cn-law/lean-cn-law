import SequenceAudit
namespace Check46
open Audit46 OpenExt

-- The raw state is a predicate. A row is just the boolean carried by one
-- question. Only the two valid configurations are kept in this example.
abbrev F := Packet Nat Unit Bool Unit Bool
noncomputable def bit (w : State Nat) : Bool := by
  classical
  exact decide (w 0)
noncomputable def card (on valid : Bool) : F where
  domain := fun w => ∀ i, w i → i = 0
  source := fun _ p => p = ⟨[0],[]⟩
  truth := bit
  seen := fun w _ => bit w
  kind := fun v _ => v = true
  heads := [()]
  model := ⟨fun w _ => w, id, [()],fun _ => 2⟩
  rows := [true,false]
  atRow := fun b i => i = 0 ∧ b = true
  held := fun _ => on
  history := [true,valid,true]

theorem matched (on valid : Bool) : Evidence (card on valid) := by
  have equ (w : State Nat) (j : Sum Unit Unit) :
      Gives (card on valid).source j w ↔ w 0 :=
    JointRows.reflects w 0
  have dec (w : State Nat) : bit w = true ↔ w 0 := by
    classical
    simp [bit]
  refine ⟨⟨1,0,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro j p hp
    change p = ⟨[0],[]⟩ at hp
    subst p
    exact Nat.le_refl _
  · intro j w no
    refine ⟨[],Nat.le_refl _,(block_iff _ _ _ _).mpr ⟨by simp [inside,fromList],?_⟩⟩
    exact fun v _ sub yes => no ((equ w j).2 (sub 0 ((equ v j).1 yes)))
  · intro w hw l le sub
    have eq : (card on valid).atRow (bit w) = w := by
      funext i
      change (i = 0 ∧ bit w = true) = w i
      rw [dec]
      exact propext ⟨fun ⟨e,h⟩ => e.symm ▸ h,fun h => ⟨hw i h,(hw i h) ▸ h⟩⟩
    exact ⟨w,hw,sub,fun _ a => a,bit w,by cases e : bit w <;> simp [card],eq⟩
  · intro a b eq
    have e : a = true ↔ b = true := eq () (by simp [card])
    cases a <;> cases b <;> simp_all
  · intro x dx j _
    rw [equ]
    cases j <;> exact dec x
  · exact fun _ _ _ h => h.1
  · intro w _ j _
    rw [equ]
    cases j <;> simp [mark,card]

theorem charge : quote (card true true) = some 2 ∧
    quote (card false true) = none ∧ quote (card true false) = none := by decide

noncomputable def demo : Schedule Nat Unit Bool Unit Bool :=
  .pick (.review (card false true) (.done 0)) (.review (card true true) (.done 0))

theorem attained :
    (∃ p, works p 0 2 demo) ∧ ∀ k, (∃ p, works p 0 k demo) → 2 ≤ k :=
  (optimum demo ⟨⟨matched _ _,trivial⟩,matched _ _,trivial⟩ 0 2).mp (by decide)

-- The feasible points do not change, but omitting one real row makes
-- release free on the table and infeasible externally.
noncomputable def lost : F := {card false true with rows := [false]}
theorem bad : quote lost = some 0 ∧ ¬Evidence lost := by
  refine ⟨by decide,fun c => ?_⟩
  obtain ⟨w,hw,t⟩ := (represent lost c).1 (fun i => i = 0) (fun _ a => a)
  have z : w = false := by simpa [lost] using hw
  have e := t.1
  change bit (fun i => i = 0) = w at e
  simp [z,bit] at e

-- Worst-case reservation is conservative when two epochs share a state.
theorem coupled (n : Nat) :
    (∀ x : Bool, (if x then n else 0) + (if x then 0 else n) = n) ∧
    (∀ r : Nat, (∀ x : Bool, (if x then n else 0) ≤ r) → n ≤ r) ∧
    (∀ r : Nat, (∀ x : Bool, (if x then 0 else n) ≤ r) → n ≤ r) :=
  ⟨fun x => by cases x <;> simp,fun _ h => h true,fun _ h => h false⟩
end Check46
