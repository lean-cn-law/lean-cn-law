namespace Rows33
open Atom28 Compile33 Core33
abbrev E := Expr Nat
def a : Nat → E := .atom
def n (i : Nat) := Expr.neg (a i)
def together (l : E) (r : List E) := r.foldl Expr.conj l
def forces (l r : E) := Expr.alt (.neg l) r
def iffY (y : Nat) (l : E) := [forces l (a y),forces (a y) l]
def topic1176 := iffY 6 (together (a 0) [a 1,a 2,a 3,n 4,n 5])
def topic506 := [forces (.conj (a 0) (.alt (a 1) (.conj (a 2) (.alt (a 3) (a 4))))) (a 5)]
def topic64 := [forces (.conj (a 0) (n 1)) (n 2)]
def topic65 : List E := []
def topic90 := [Expr.alt (a 0) (.alt (a 1) (a 2)),forces (a 0) (n 1),
  forces (a 0) (n 2),forces (a 1) (n 2)] ++ iffY 4 (n 3)
def topic189 := iffY 6 (together (a 0) [a 1,n 2,a 3,a 4,a 5])
def digit (i : Nat) (c : Cube Nat) :=
  if c.contains (i,true) then (if c.contains (i,false) then "!" else "1")
  else if c.contains (i,false) then "0" else "*"
def showCube (w : Nat) (c : Cube Nat) := String.join ((List.range w).map fun i => digit i c)
def requests (i : Nat) : Nat → List (Cube Nat)
  | 0 => [[]]
  | w+1 =>
    let t := requests (i+1) w
    t ++ (t.map fun q => (i,false)::q) ++ (t.map fun q => (i,true)::q)
def allW (w : Nat) := (List.range (2^w)).map (fun d i => d.testBit i)
def witnessTable (w : Nat) (r : List E) :=
  let v := worlds (allW w) r
  let showQ := fun q => if check v fits q then "X" else "O"
  String.join ((requests 0 w).map showQ)
def run (name : String) (w : Nat) (r : List E) :=
  name ++ ":" ++ String.intercalate "," ((bans r).map (showCube w)) ++ "|" ++ witnessTable w r
#eval run "1176" 7 topic1176
#eval run "506" 6 topic506
#eval run "64" 3 topic64
#eval run "65" 3 topic65
#eval run "90" 5 topic90
#eval run "189" 7 topic189
def hidden : List E := [forces (a 0) (a 1),forces (n 0) (a 1)]
def findCores (w : Nat) (r : List E) (s : Cube Nat) :=
  (generate (check (worlds (allW w) r) fits) s).map (showCube w)
#eval "hidden:" ++ String.intercalate "," (findCores 2 hidden [(1,false)])
#eval "w1176:" ++ String.intercalate "," (findCores 7 topic1176
  [(0,false),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)])
#eval "w90:" ++ String.intercalate "," (findCores 5 topic90
  [(0,true),(1,true),(2,false),(3,false),(4,false)])
theorem consensusCore :
    findCores 2 hidden [(1,false)] = ["*0"] ∧ findCores 2 hidden [] = [] := by decide
end Rows33

#print axioms Rows33.consensusCore
