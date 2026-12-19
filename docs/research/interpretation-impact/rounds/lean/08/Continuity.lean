namespace Memory
open Realizable
variable {I S : Type}
def relevant (u : Req I S) (x : S) := ∃ i, u i x
def eqOn (u : Req I S) (a b : S → Prop) := ∀ x, relevant u x → (a x ↔ b x)
def set (a : S → Prop) (j : S × Bool) := Transition.put a j.1 (j.2 = true)
def later (u : Req I S) (a b : S → Prop) :=
  ∀ actions : List (S × Bool), ∀ i, live u (actions.foldl set a) i ↔ live u (actions.foldl set b) i

theorem sufficient (u : Req I S) (a b : S → Prop) (eq : eqOn u a b) : later u a b := by
  intro actions
  induction actions generalizing a b with
  | nil =>
    intro i
    exact ⟨fun h x hx => (eq x ⟨i,hx⟩).mp (h x hx),
           fun h x hx => (eq x ⟨i,hx⟩).mpr (h x hx)⟩
  | cons j js ih =>
    apply ih
    intro x hx
    simp only [set,Transition.put,eq x hx]

def restore (xs : List S) : List (S × Bool) := xs.map fun x => (x,true)
theorem restoration (xs : List S) (a : S → Prop) (x : S) :
    (restore xs).foldl set a x ↔ x ∈ xs ∨ a x := by
  induction xs generalizing a with
  | nil => simp [restore]
  | cons y ys ih =>
    change (restore ys).foldl set (set a (y,true)) x ↔ _
    rw [ih]
    by_cases eq : x = y <;> simp [eq,Transition.put,set,or_comm]

theorem isolate (u : Req I S) (all : List S) (total : ∀ x, x ∈ all)
    (i : I) (x : S) (hx : u i x) :
    ∃ actions : List (S × Bool), ∀ b : S → Prop,
      live u (actions.foldl set b) i ↔ b x := by
  classical
  refine ⟨restore (all.filter (fun y => decide (y ≠ x))),?_⟩
  intro b
  constructor
  · intro h
    have e := h x hx
    rw [restoration] at e
    simpa using e
  · intro h y _
    rw [restoration]
    by_cases e : y = x
    · exact .inr (e.symm ▸ h)
    · exact .inl (by simp [total,e])

theorem exactState (u : Req I S) (all : List S) (total : ∀ x, x ∈ all) (a b : S → Prop) :
    later u a b ↔ eqOn u a b := by
  refine ⟨?_,sufficient _ _ _⟩
  rintro h x ⟨i,hx⟩
  obtain ⟨js,hit⟩ := isolate u all total i x hx
  exact (hit a).symm.trans ((h js i).trans (hit b))

theorem keyBound {K : Type} (u : Req I S) (all : List S) (total : ∀ x, x ∈ all)
    (key : (S → Prop) → K)
    (sound : ∀ a b, key a = key b → later u a b) (a b : S → Prop)
    (x : S) (hx : relevant u x) (diff : ¬(a x ↔ b x)) : key a ≠ key b := by
  exact fun h => diff (((exactState u all total a b).mp (sound a b h)) x hx)

open External Dependency
theorem starScope : ∀ s, relevant (needs star) s := by
  change ∀ s, ∃ i, star i s = true
  decide

theorem triangleScope : ∀ s, relevant (needs triangle) s ↔ s ≠ 3 := by
  change ∀ s, (∃ i, triangle i s = true) ↔ s ≠ 3
  decide
end Memory

#print axioms Memory.sufficient
#print axioms Memory.restoration
#print axioms Memory.isolate
#print axioms Memory.exactState
#print axioms Memory.keyBound
#print axioms Memory.starScope
#print axioms Memory.triangleScope
