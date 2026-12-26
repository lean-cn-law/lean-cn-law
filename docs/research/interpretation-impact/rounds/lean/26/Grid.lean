namespace Grid26
open Search26
def bits (m x : Nat) := m / (2 ^ x) % 2 == 1
def piece (code i : Nat) := (code / 8^i) % 8
def pool := [0,1,2]
def solve (a code : Nat) (auth : List Nat → Bool) :=
  gen pool (runCheck (bits a) (fun i => bits (piece code i)) auth pool)
def mask (s : List Nat) := (s.map (fun x => 2^x)).sum
def result (a code : Nat) := ((solve a code (fun _ => true)).map (fun s => 2^(mask s))).sum
def grid (a : Nat) := (List.range 512).map (result a)
def rejectPair (s : List Nat) := !(s.contains 0 && s.contains 1)
theorem pairOrWhole : result 3 209 = 24 := by decide
theorem incompatible : (solve 3 209 rejectPair).map mask = [4] := by decide
theorem incomplete : result 7 17 = 0 := by decide
theorem twoRequired : result 3 17 = 8 := by decide
theorem leak : result 1 3 = 0 := by decide
theorem vacuity : result 0 0 = 0 := by decide
end Grid26
#eval "row1:" ++ toString (Grid26.grid 1)
#eval "row2:" ++ toString (Grid26.grid 2)
#eval "row3:" ++ toString (Grid26.grid 3)
#eval "row4:" ++ toString (Grid26.grid 4)
#eval "row5:" ++ toString (Grid26.grid 5)
#eval "row6:" ++ toString (Grid26.grid 6)
#eval "row7:" ++ toString (Grid26.grid 7)

#print axioms Grid26.pairOrWhole
#print axioms Grid26.incompatible
#print axioms Grid26.incomplete
#print axioms Grid26.twoRequired
#print axioms Grid26.leak
#print axioms Grid26.vacuity
