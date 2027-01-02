import Repair
import Lean.Data.Json
open Lean
namespace Evaluate

structure Input where
  x : List Nat
  y : List Nat
  deriving FromJson

structure TaskData where
  id : String
  board : String
  view : List Nat
  claims : List (List (List Nat))
  deriving FromJson

structure Entry where
  idx : Nat
  fact : Input
  code : Nat
  outputs : List (List Nat)

def column (e : Entry) (k : Nat) := e.fact.x[k]?.getD 0
def target (e : Entry) := e.fact.y
def distance (fs : List Nat) (p : Entry × Entry) :=
  (fs.filter fun k => column p.1 k != column p.2 k).length

def shared (e : Entry) : Bool := match e.outputs with
  | [a,b,c] => a == b && b == c && a != e.fact.y
  | _ => false
def split (e : Entry) : Bool := match e.outputs with
  | [a,b,c] => a != b || b != c
  | _ => false

def run (boards : Json) (t : TaskData) : Except String Json := do
  let ws ← boards.getObjValAs? (List Input) t.board
  let first :: _ := ws | throw "no board"
  if ws.length != t.view.length || ws.length != t.claims.length then throw "missing rows"
  if ws.any (fun w => w.x.length != first.x.length || w.y.length != first.y.length) then throw "ragged board"
  if t.claims.any (fun r => r.length != 3 || r.any (fun y => y.length != first.y.length)) then throw "ragged outputs"
  let rs := ((ws.zip (t.view.zip t.claims)).zipIdx.map fun ((w,(k,a)),i) => Entry.mk i w k a)
  let fs := List.range first.x.length
  let least := Discover.search rs Entry.code target (distance fs)
  let add := Repair.cheapest rs Entry.code target column fs List.length
  return Json.mkObj [
    ("id",toJson t.id),
    ("pair",toJson (least.map fun p => [p.1.idx,p.2.idx])),
    ("distance",toJson (least.map (distance fs))),
    ("shared",toJson ((rs.filter shared).map Entry.idx)),
    ("split",toJson ((rs.filter split).map Entry.idx)),
    ("repairs",toJson add)]

end Evaluate
def main : IO Unit := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile "boards.json"))
  let bs ← IO.ofExcept (data.getObjVal? "boards")
  let packet ← IO.ofExcept (Json.parse (← IO.FS.readFile "challenge.json"))
  let tests ← IO.ofExcept (packet.getObjValAs? (List Evaluate.TaskData) "cases")
  for t in tests do
    let j ← IO.ofExcept (Evaluate.run bs t)
    IO.println j.compress
