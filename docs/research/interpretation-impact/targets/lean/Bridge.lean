import Chain61
import Replay
import Cut

namespace Bridge
open Discover Chain61 Cross
variable {W K Y : Type}

theorem linked [DecidableEq K] [DecidableEq Y] (xs : List W)
    (key : W → K) (target : W → Y) (cost : W × W → Nat) (adj : Pairs W)
    (cover : Covers (tested (fun w => w ∈ xs) key adj) (fiber (fun w => w ∈ xs) key)) :
    search xs key target cost = none ↔ Agrees (tested (fun w => w ∈ xs) key adj) target := by
  rw [search_none, fixed_sound cover target]
  constructor
  · exact fun h x y r => h x r.1 y r.2.1 r.2.2
  · exact fun h x hx y hy k => h x y ⟨hx,hy,k⟩

theorem food_disconnected :
    ¬ Covers (tested (fun w => w ∈ fRows true) (observe field [0,3,4])
       (fun x y => dist (x,y) ≤ 1)) (fiber (fun w => w ∈ fRows true) (observe field [0,3,4])) := by
  intro connected
  have ag := (fixed_sound connected Row.goal).mp
    (fun x y h => role_joint.1 x h.1.1 y h.1.2.1 h.2 h.1.2.2)
  exact role_joint.2 (fun x hx y hy eq => ag x y ⟨hx,hy,eq⟩)

def cheap (r : Pairs W) (cost : W × W → Nat) (n : Nat) : Pairs W :=
  fun x y => r x y ∧ cost (x,y) ≤ n
def hasGap (r : Pairs W) (t : W → Y) := ∃ x y, r x y ∧ t x ≠ t y

theorem no_gap (r : Pairs W) (t : W → Y) : ¬hasGap r t ↔ Agrees r t := by
  exact ⟨fun h x y e => Classical.byContradiction fun ne => h ⟨x,y,e,ne⟩,
    fun h ⟨x,y,e,ne⟩ => ne (h x y e)⟩

-- Cover at all budgets characterizes preservation of least cost for every Boolean target.
theorem budgets (sample full : Pairs W) (cost : W × W → Nat)
    (sub : ∀ x y, sample x y → full x y) :
    (∀ n, Covers (cheap sample cost n) (cheap full cost n)) ↔
      ∀ n (t : W → Bool), hasGap (cheap sample cost n) t ↔ hasGap (cheap full cost n) t := by
  constructor
  · intro cov n t
    constructor
    · exact fun ⟨x,y,e,d⟩ => ⟨x,y,⟨sub x y e.1,e.2⟩,d⟩
    · intro bad
      exact Classical.byContradiction fun ok => (no_gap _ _).mpr
        (fun _ _ h => along ((no_gap _ _).mp ok) (cov n _ _ h)) bad
  · intro h n
    apply (force_iff _ _ false true (by decide)).mp
    exact fun t ag => (no_gap _ _).mp fun bad => (no_gap _ _).mpr ag ((h n t).mpr bad)

-- Three possible keys 00, 01 and 10. Only compare 00-01 and 01-10.
def sample3 : Pairs Nat := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
def full3 : Pairs Nat := fun x y => sample3 x y ∨ (x = 0 ∧ y = 2)
def price (p : Nat × Nat) := if p = (1,2) then 2 else 1

theorem cost_loss : Covers sample3 full3 ∧
    hasGap (cheap full3 price 1) (fun n => n == 2) ∧
    ¬hasGap (cheap sample3 price 1) (fun n => n == 2) := by
  refine ⟨?_,⟨0,2,⟨Or.inr ⟨rfl,rfl⟩, by decide⟩,?_⟩,?_⟩
  · intro x y h
    rcases h with h | ⟨rfl,rfl⟩
    · exact .step h
    · exact .link (.step (y:=1) (Or.inl ⟨rfl,rfl⟩)) (.step (Or.inr ⟨rfl,rfl⟩))
  · decide
  · rintro ⟨x,y,⟨h,c⟩,ne⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne rfl
    · exact (by decide : ¬ price (1,2) ≤ 1) c
end Bridge

#print axioms Bridge.linked
#print axioms Bridge.food_disconnected
#print axioms Bridge.no_gap
#print axioms Bridge.budgets
#print axioms Bridge.cost_loss
