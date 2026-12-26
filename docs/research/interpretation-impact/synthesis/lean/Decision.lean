import Marginal

namespace S1Decision
open JMJoint S1List

-- Stable presentation order from decision.json. The domain is Nat including
-- infinitely many other possible labels. Only the recorded incidence is finite.
inductive Check where
  | cpu | display | system
  deriving DecidableEq
open Check

def rows (b : Nat) : Check → Prop
  | cpu => b ∈ [0,1,2,3]
  | display => b ∈ [1,2,3]
  | system => b ∈ [4,0,5,3]

theorem all_checks (q : Check → Prop) :
    (∀ i, q i) ↔ q cpu ∧ q display ∧ q system := by
  refine ⟨fun h => ⟨h _,h _,h _⟩, ?_⟩
  rintro ⟨a,b,c⟩ i
  cases i <;> assumption

theorem single (b : Nat) : candidate rows b ↔ b = 3 := by
  unfold candidate
  rw [all_checks]
  simp [rows]
  omega

def optionCell (x : Nat × Check) : Prop :=
  x = (0,display) ∨ x = (1,system) ∨ x = (2,system)

theorem one_short (x : Nat × Check) : soleGap rows x ↔ optionCell x := by
  obtain ⟨b,i⟩ := x
  unfold soleGap optionCell
  rw [all_checks]
  cases i <;> simp [rows] <;> omega

theorem lower (xs : List (Nat × Check)) (h : three (candidate (extend rows xs))) :
    2 ≤ xs.length := at_least_two rows 3 (fun b => (single b).mp) xs h

theorem pairs (x y : Nat × Check) :
    three (candidate (extend rows [x,y])) ↔
      x.1 ≠ y.1 ∧ optionCell x ∧ optionCell y := by
  rw [exact_pairs rows 3 (fun b => (single b).mp) ((single 3).mpr rfl),one_short,one_short]
  have other : ∀ z, optionCell z → z.1 ≠ 3 := by
    intro z h
    rcases h with rfl|rfl|rfl <;> decide
  exact ⟨fun ⟨a,_,_,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,other x b,other y c,b,c⟩⟩

theorem attained : ∃ xs : List (Nat × Check),
    xs.length = 2 ∧ three (candidate (extend rows xs)) :=
  ⟨[(0,display),(1,system)],rfl,(pairs _ _).mpr ⟨by decide,.inl rfl,.inr (.inl rfl)⟩⟩

def axes : Check → Bool
  | cpu => false
  | _ => true

theorem still_not_enough (x y : Nat × Check) (diff : x.1 ≠ y.1)
    (hx : optionCell x) (hy : optionCell y) :
    ∃ e f : Nat → Bool → Check → Prop,
      projected e = extend rows [x,y] ∧ projected f = extend rows [x,y] ∧
      three (joint e) ∧ ¬ three (joint f) :=
  same_display_opposite _ axes cpu system (by decide) ((pairs x y).mpr ⟨diff,hx,hy⟩)
end S1Decision
