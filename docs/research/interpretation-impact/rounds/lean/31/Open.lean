namespace Open31
open Atom28 Compact30 Formula30 Twin31 Decide31 Read31

def external (x : Stream) := x 0 = true ↔ ∃ k, x (k+1) = true
theorem recoverAll (x y : Stream) (a : external x) (b : external y)
    (o : ∀ i, x (i+1) = y (i+1)) : x 0 = y 0 := by
  apply Bool.eq_iff_iff.mpr
  unfold external at a b
  rw [a,b]
  exact ⟨fun ⟨k,p⟩ => ⟨k,(o k).symm.trans p⟩,fun ⟨k,p⟩ => ⟨k,(o k).trans p⟩⟩

def late (n : Nat) (i : Nat) := decide (i = 0 ∨ i = n+1)
theorem noBound (n : Nat) : ∃ x y, external x ∧ external y ∧
    (∀ i, i < n → x (i+1) = y (i+1)) ∧ x 0 ≠ y 0 := by
  refine ⟨fun _ => false, late n, ?_, ?_, ?_, ?_⟩
  · simp [external]
  · exact ⟨fun _ => ⟨n,by simp [late]⟩,fun _ => by simp [late]⟩
  · intro i l
    simp [late,Nat.ne_of_lt l]
  · simp [late]

def policy (_ : Nat) : F := .alt (.neg (.atom 1)) (.atom 0)
def obs (i : Nat) : F := .atom i
def sole : F := .conj (.atom 1) (.neg (.atom 2))
def alternatives (m : Nat) :=
  let s := fun i => m.testBit i
  (query policy obs sole 3 s false).toNat + 2*(query policy obs sole 3 s true).toNat
#eval (List.range 4).map (fun n => (check policy obs sole n).toNat)
#eval (List.range 8).map alternatives
end Open31

#print axioms Open31.recoverAll
#print axioms Open31.noBound
