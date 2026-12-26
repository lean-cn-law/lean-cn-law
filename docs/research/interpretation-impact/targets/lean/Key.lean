import Std
namespace M4Key
-- An arbitrary class of eligible identities. Left/right are separate, unrestricted tests.
def safe {W K : Type} (scope : W → Prop) (key : W → K) : Prop :=
  ∀ l r : W → Prop,
    (∃ x y, scope x ∧ scope y ∧ key x = key y ∧ l x ∧ r y) →
    ∃ z, scope z ∧ l z ∧ r z

theorem all_tests {W K : Type} (scope : W → Prop) (key : W → K) :
    safe scope key ↔ ∀ x y, scope x → scope y → key x = key y → x = y := by
  constructor
  · intro h x y hx hy eq
    obtain ⟨z,_,hz,hz'⟩ := h (fun t => t = x) (fun t => t = y) ⟨x,y,hx,hy,eq,rfl,rfl⟩
    exact hz.symm.trans hz'
  · intro h l r linked
    obtain ⟨x,y,hx,hy,k,hl,hr⟩ := linked
    obtain rfl := h x y hx hy k
    exact ⟨x,hx,hl,hr⟩

-- Sufficient for a fixed pair even with key collisions. This weaker guarantee is not universal.
theorem fixed {W K : Type} (scope : W → Prop) (key : W → K) (l r : W → Prop)
    (stable : ∀ x y, scope x → scope y → key x = key y → r y → r x)
    (linked : ∃ x y, scope x ∧ scope y ∧ key x = key y ∧ l x ∧ r y) :
    ∃ z, scope z ∧ l z ∧ r z := by
  obtain ⟨x,y,hx,hy,k,hl,hr⟩ := linked
  exact ⟨x,hx,hl,stable x y hx hy k hr⟩

theorem collision : ¬ safe (fun _ : Bool => True) (fun _ => ()) := by
  intro ok
  have bad := (all_tests (fun _ : Bool => True) (fun _ => ())).mp ok false true trivial trivial rfl
  cases bad
#print axioms M4Key.all_tests
#print axioms M4Key.fixed
#print axioms M4Key.collision
end M4Key
