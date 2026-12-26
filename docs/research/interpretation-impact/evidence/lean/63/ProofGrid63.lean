import Probe63
import Master63
import Profiles63
/-!
Replay the verified certificate checker independently of the exhaustive
enumeration of licence subfamilies. The final decoder is evaluated directly
on the extremal tests, not in place of its universal theorem.
-/
namespace ProofGrid63
open Lean Probe63 Cards63 Merits63 Circuit63 Boundary63 Plan63 Tokens63
def ids := [4224,5760,7808,7688,0,8192]
def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]
def mask (ys : List Bool) := ys.foldl (fun j t => j*2+code t) 0
def suite (s l : Bool) : IO Json := do
  let facts := ((List.range 16384).map row).filter (fun x => decide (D s x))
  let rs := listOf l
  let signature := fun x => rs.foldl (fun j r => j*4 + resultPair (joint x r)) 0
  let mut profiles : List (Nat × Facts) := []
  for x in facts do
    let sig := signature x
    unless profiles.any (fun p => p.1 == sig) do profiles := (sig,x)::profiles
  let check := Search63.check rs joint (profiles.map Prod.snd)
  let t := Spectrum63.catalogue s l
  let scopes := [[],[Concrete63.hidden],[Tight63.almost],[Basis63.linkedRow],
    [Concrete63.hidden,Basis63.linkedRow],[Tight63.almost,Basis63.linkedRow]]
  let checks := scopes.map fun tests => code (check tests)
  let activations := ids.map fun i =>
    let x := row i
    if decide (D s x) then
      [i,mask (pairs.map (decoder sheet l t (observe t x))),
       mask (pairs.map (feasible x l))]
    else [i]
  let mut passes := 0
  let mut detail : Array (List Nat) := #[]
  for i in [:2^rs.length] do
    let low := ((rs.zipIdx).filter (fun (_,j) => i.testBit j)).map Prod.fst
    let keep := ((low.any fun r => !r.narrow) &&
      low.contains ⟨true,.substance⟩ && low.contains ⟨true,last l⟩)
    let hit := fun x => rs.all fun r => low.any fun d => joint x r == joint x d
    let short := hit Tight63.almost && (!l || hit Basis63.linkedRow)
    unless keep == short do throw (IO.userError "gate")
    if short then passes := passes+1
    detail := detail.push [i,code short]
  return Json.mkObj [("conditional",toJson s),("link",toJson l),("rows",toJson facts.length),
    ("unique",toJson (profiles.map Prod.fst)),("checks",toJson checks),("passes",toJson passes),("profiles",toJson detail),("executed",toJson activations)]
def runAll : IO Unit := do
  let mut cases : Array Json := #[]
  for s in [false,true] do
    for l in [false,true] do
      cases := cases.push (← suite s l)
  IO.println (toJson cases).compress
#eval runAll
end ProofGrid63
