namespace Delay30
open Formula30 Atom28
def q : F := .atom 0
def taut : F := .alt q (.neg q)
def extra (n j : Nat) := if j < n then taut else q

theorem delayed (n : Nat) :
    (∀ m, m ≤ n → ∀ b x, prior (extra n) q b m x ↔ prior (fun _ => taut) q b m x) ∧
    (∃ x : Compact30.Stream, eval x q = false ∧ ∀ _j : Nat, eval x taut = true) ∧
    ¬(∃ x : Compact30.Stream, eval x q = false ∧ ∀ j : Nat, eval x (extra n j) = true) := by
  refine ⟨?_,⟨fun _ => false,rfl,fun _ => rfl⟩,?_⟩
  · intro m le b x
    unfold prior
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a,fun i w => by simpa [extra,Nat.lt_of_lt_of_le w le] using h i w⟩
    · rintro ⟨a,h⟩
      exact ⟨a,fun i w => by simpa [extra,Nat.lt_of_lt_of_le w le] using h i w⟩
  · rintro ⟨x,h,a⟩
    have e := a n
    simp [extra,h] at e
end Delay30

#print axioms Delay30.delayed
