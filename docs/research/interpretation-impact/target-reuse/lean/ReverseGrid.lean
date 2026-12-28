import Trial
import Preimage
open Trial CnLaw.Semantics.AdministrativePenaltyCapacity
namespace ReverseGrid

def start (phase : String) : IO Unit := do
  let ages := [0,9,11,13,14,17,18,19,70]
  let people := ages.flatMap fun y => states.map fun s => (y,s)
  for ((x,s),i) in people.zipIdx do
    let e := assess x s
    for ((y,t),j) in people.zipIdx do
      emit phase "D" i j (acode e)
        (Preimage.penalty e y t) (fun _ => acode (assess y t))
  for (x,i) in files.zipIdx do
    let e := WorkPolicy.answer x
    for (y,j) in files.zipIdx do
      emit phase "W" i j (wcode e)
        (Preimage.paid e y) (fun _ => wcode (WorkPolicy.answer y))

end ReverseGrid

def main (args : List String) : IO Unit := do
  let [phase] := args | throw (IO.userError "one phase required")
  unless ["plan","inc"].contains phase do throw (IO.userError "unexpected phase")
  ReverseGrid.start phase
