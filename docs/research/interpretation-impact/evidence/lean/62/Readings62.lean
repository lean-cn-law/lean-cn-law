import Std
/-!
Semantic stress tests suggested by the database literature.
Small independent statements only, without any mechanisation of an entire paper.
-/
namespace Readings62
variable {X : Type}
def projected (r : X → Prop) (x : X) := r x ∧ ∃ y, r y

theorem redundant (r : X → Prop) (x : X) : projected r x ↔ r x :=
  ⟨And.left,fun h => ⟨h,x,h⟩⟩

/-- Under set semantics, even a projected CQ can reduce to a full table query. -/
theorem projection (a i : X → Prop) (sub : ∀ x, a x → i x) :
    (∀ x, projected a x ↔ projected i x) ↔ (∀ x, i x → a x) := by
  simp only [redundant]
  exact ⟨fun h x => (h x).mpr,fun h x => ⟨sub x,h x⟩⟩

def tailLoop (r : X → X → Prop) (x : X) := ∃ y, r x y ∧ r y y

/-- An edge with a successor is available. The output x may merely precede a loop. -/
theorem tail (a i : X → X → Prop) (sub : ∀ x y, a x y → i x y)
    (tc : ∀ x y z, i x y → i y z → a x y) (x : X) :
    tailLoop a x ↔ tailLoop i x := by
  constructor
  · rintro ⟨y,h,k⟩
    exact ⟨y,sub _ _ h,sub _ _ k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨y,tc _ _ _ h k,tc _ _ _ k k⟩

def edge (_ y : Bool) := y = true

theorem tail_not_cycle : tailLoop edge false ∧ ¬∃ y, edge y false :=
  ⟨⟨true,rfl,rfl⟩,fun ⟨_,h⟩ => Bool.false_ne_true h⟩

/-- Union is not conjunction. Requiring simultaneous insertion of both
branch witnesses would mask a legal gain in the first branch. -/
def legal (s : Bool) := s = false
def either (r s : Bool) := r = true ∨ s = true
theorem alternatives :
    ¬either false false ∧ ¬legal true ∧ legal false ∧ either true false := by
  simp [legal,either]

/-- Every completion keeps the old answer, yet neither path is always available. -/
def path (b t : Bool) := b = t
theorem switching :
    (∀ t, ∃ b, path b t) ∧ ¬∃ b, ∀ t, path b t := by
  refine ⟨fun t => ⟨t,rfl⟩,?_⟩
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((show b = false from h false).symm.trans (h true))

/-- Asking for only a reported answer can hide every change in the cited basis. -/
theorem stability_gap : (∀ t, ∃ b, path b t) ∧ path false false ∧ ¬path false true :=
  ⟨switching.1,rfl,Bool.false_ne_true⟩

end Readings62
