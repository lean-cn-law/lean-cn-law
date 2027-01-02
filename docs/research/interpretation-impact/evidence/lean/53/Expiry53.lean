import History53
namespace Expiry53
open Rank53 History53

def tick {d : Nat} (x : Fin (d+2)) (_ : Unit) : Fin (d+2) :=
  ⟨x.val-1,by omega⟩
def due {d : Nat} (x : Fin (d+2)) := decide (x.val = 0)
def early (d : Nat) : Fin (d+2) := ⟨d,by omega⟩
def late (d : Nat) : Fin (d+2) := ⟨d+1,by omega⟩

theorem jump {d : Nat} (x : Fin (d+2)) (w : List Unit) :
    future tick due x w = true ↔ x.val ≤ w.length := by
  induction w generalizing x with
  | nil => simp [future,due]
  | cons a w ih =>
    change future tick due (tick x a) w = true ↔ _
    rw [ih,List.length_cons]
    simp only [tick]
    omega

theorem two (d : Nat) : rank (List.finRange (d+2)) due = 2 := by
  have full : ∀ a : Bool, a ∈ tags due (List.finRange (d+2)) := by
    intro a
    apply (member _ _ _).mpr
    cases a
    · exact ⟨late d,by simp,by simp [due,late]⟩
    · exact ⟨⟨0,by omega⟩,by simp,by simp [due]⟩
  apply Nat.le_antisymm
  · have sup : tags due (List.finRange (d+2)) ⊆ [true,false] := by
      intro a _
      cases a <;> simp
    exact (unique _ _).length_le_of_subset sup
  · have nd : [true,false].Nodup := by decide
    exact nd.length_le_of_subset (fun a _ => full _)

theorem sharp (d m : Nat) : untilD tick due m (early d) (late d) ↔ m < d := by
  constructor
  · intro h
    by_cases v : m < d
    · exact v
    let w := List.replicate d ()
    have l : w.length = d := by simp [w]
    have a := (jump (early d) w).mpr (by simp [early,l])
    have b := h w (by omega)
    rw [b] at a
    have := (jump _ _).mp a
    simp [late,l] at this
    omega
  · intro h w m
    have no (x : Fin (d+2)) (k : d ≤ x.val) : future tick due x w = false :=
      Bool.eq_false_iff.mpr fun e => by have := (jump x w).mp e; omega
    rw [no (early d) (by simp [early]),no (late d) (by simp [late])]

theorem tight (d : Nat) :
    (List.finRange (d+2)).length - rank (List.finRange (d+2)) due = d ∧
    (∀ m, m < d → untilD tick due m (early d) (late d)) ∧
    future tick due (early d) ≠ future tick due (late d) := by
  refine ⟨by simp [two],fun m => (sharp d m).mpr,?_⟩
  intro h
  have := (sharp d d).mp (fun w _ => congrFun h w)
  omega

theorem noUniformDepth (m : Nat) : ∃ d, untilD tick due m (early d) (late d) ∧
    future tick due (early d) ≠ future tick due (late d) :=
  ⟨m+1,(sharp _ _).mpr (by omega),(tight (m+1)).2.2⟩
end Expiry53

#print axioms Expiry53.jump
#print axioms Expiry53.two
#print axioms Expiry53.sharp
#print axioms Expiry53.tight
#print axioms Expiry53.noUniformDepth
