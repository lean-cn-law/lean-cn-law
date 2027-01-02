import Trial
import Hidden
open Trace46 Audit46
namespace BenchTrace

-- The executable tests parity on projected data. For claims about sources
-- use Trial.typed; never assume Evidence for an arbitrary projection.
def projected (r : Bool → Trial.Q → Bool) (held : Trial.Q → Bool) (checks : List Bool) :
    Packet Unit Unit Bool Trial.Q Bool :=
  ⟨fun _ => True, fun _ _ => False, fun _ => false, fun _ _ => false, fun v _ => v = true, [()],
    ⟨r,id,Trial.roots,fun _ => 1⟩,[false,true],Trial.place,held,checks⟩

theorem sameComputation (held : Trial.Q → Bool) (checks : List Bool)
    (d : Trial.Q → Trial.Q → Prop) [DecidableRel d] :
    let data := projected (fun w _ => w) held checks
    let origin := Trial.sample held checks
    quick data d Trial.allOne = quick origin d Trial.allOne ∧
    gate data d Trial.allOne = gate origin d Trial.allOne := ⟨rfl,rfl⟩

def run (r : Bool → Trial.Q → Bool) (held : Trial.Q → Bool) (checks : List Bool)
    (d : Trial.Q → Trial.Q → Prop) [DecidableRel d] (name : String) : IO Unit := do
  let f := projected r held checks
  let tbl := expand f (screen f d Trial.allOne)
  let pairs := quick f d Trial.allOne
  let slow := gate f d Trial.allOne
  let charges := [0,1,2,3].map fun b => Policy.can (paper f) tbl b
  IO.println s!"{name}|{tbl.length}|{pairs}|{slow}|{charges}"

end BenchTrace
open Trial BenchTrace
def main : IO Unit := do
  run (fun w _ => w) allOn [true] direct "three"
  run (fun w _ => w) allOn [true] duplicates "copies"
  run (fun w _ => w) loseThird [true] direct "dropped"
  run (fun w _ => w) allOn [false,true] direct "history"
  run (fun _ _ => false) allOn [true] direct "omitted"
