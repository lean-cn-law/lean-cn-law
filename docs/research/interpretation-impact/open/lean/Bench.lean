import Check
import Limits

open OpenExt
namespace Bench
def sets (n : Nat) (m : Nat) := (List.range n).filter fun i => m.testBit i
def pool (m : Nat) := (sets 8 m).map (sets 3)

def mainGrid : IO Unit := do
  for i in [0:256] do
    let d := pool i
    for j in [0:256] do
      if j &&& i == j then
        let f := pool j
        let row := (List.range 4).map fun n => if verify d f n then "1" else "0"
        IO.println s!"{i},{j},{String.join row}"

def states (s : List Char) : List (List Bool) :=
  match s with
  | [] => [[]]
  | x :: xs =>
    let opts := if x == '?' then [true,false] else [x == '1']
    opts.flatMap fun t => (states xs).map fun rest => t :: rest

def answer (s : List Char) (ignored : Nat) : String :=
  let values := (states s).map fun w => (List.range 3).all fun i => i == ignored || w[i]!
  if values.all id then "yes" else if values.any id then "unknown" else "no"
def profile (s : String) : String :=
  String.intercalate "," <| [3,0,1,2].map fun k => answer s.toList k
end Bench

def main : IO Unit := do
  for a in ['0','1','?'] do
    for b in ['0','1','?'] do
      for c in ['0','1','?'] do
        let line := String.ofList [a,b,c]
        IO.println s!"partial,{line},{Bench.profile line}"
  Bench.mainGrid
