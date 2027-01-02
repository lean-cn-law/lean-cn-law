namespace Witness29
open Search29 Refine29
def weight (n mask : Nat) := ((List.range (n+1)).filter (fun k => mask.testBit k)).length
def corpus (n : Nat) := List.range (2^(n+1))
def ok (n x : Nat) : Bool := ((x % 2^n) == 2^n - 1) == decide (x ≥ 2^n)
def same (m x y : Nat) : Bool := x &&& m == y &&& m
def cert (n x : Nat) : Nat :=
  (seek (weight n) (fun u => blocks ((corpus n).filter (ok n)) (same u) x) (corpus n)).getD 0
def bad (n : Nat) := (corpus n).filter (fun x => !(ok n x))
def repair (n : Nat) :=
  learn (ok n) (fun x => same (cert n x) x) (corpus n).length (corpus n)
def widths : List Nat := [5,5,6,1,6,3]
def matchActor (obligor source : Bool) (done : Bool → Bool) := decide (obligor = source) && done source
theorem actor (p q : Bool) (done : Bool → Bool) (ne : p ≠ q) :
    matchActor p q done = false := by simp [matchActor,ne]
theorem swap : let done := fun x : Bool => x
               (done true = true ∧ matchActor false true done = false) ∧
               (done false = false ∧ matchActor true true done = true) := by decide

#eval "neg:" ++ reprStr (widths.map bad)
#eval "masks:" ++ reprStr (widths.map fun n => (bad n).map (cert n))
#eval "valid:" ++ reprStr (widths.map repair)
end Witness29

#print axioms Witness29.actor
#print axioms Witness29.swap
