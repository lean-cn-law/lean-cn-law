import Lean
import Permissions63
import Index63
/-!
Transparent runtime probes. This file contains no theorem. Exhaust all
fourteen resolved coordinates; keep invalid rows separate as negative controls.
-/
namespace Probe63
open Cards63 Merits63 Compile63 Boundary63 Plan63 Tokens63 Source63 Lean
def num : Fact → Nat
 | .safety => 0 | .health => 1 | .quality => 2 | .activated => 3 | .tried => 4
 | .near => 5 | .shownNear => 6 | .defect => 7 | .shownDefect => 8
 | .requiredStep => 9 | .prominent => 10 | .once => 11 | .active => 12 | .through => 13
def schemes : List Scheme :=
  [false,true].flatMap fun b => [Reading.substance,.parallel,.channel].map fun v => ⟨b,v⟩
def doc : Doc → Nat
 | .A7 => 0 | .A20 => 1 | .C19 => 2 | .L25 => 3
def order : List Doc := [.A7,.A20,.C19,.L25]
def code (b : Bool) : Nat := if b then 1 else 0
def resultPair (y : Pair) : Nat := 2*code y.1 + code y.2
def row (x : Nat) : Facts := fun k => x.testBit (num k)
def slot (z : Fact × Bool) := 2*num z.1 + code z.2
def tag (m : Mark Doc) := [doc m.doc,m.atPos,m.phrase.head!.toNat]
def altered (d : Doc) (i : Nat) : Corpus Doc := fun k =>
  if d = k then (sheet k).set i '.' else sheet k
def cuts (r g) := order.flatMap fun d =>
  (((sheet d).zipIdx).filter (fun (t,_) => t != '.')).filterMap fun (_,i) =>
    if (extract (altered d i) r g).isNone then some [doc d,i] else none
def cards (r : Scheme) (g : Goal) : Json :=
  match extract sheet r g with
  | none => .null
  | some f => Json.mkObj [
    ("consulted",toJson ((Index63.consulted r g).map tag)),
    ("cuts",toJson (cuts r g)),
    ("support",toJson ((inputs f true).map slot)),
    ("normal",toJson ((plan false r g).map num)),
    ("conditional",toJson ((plan true r g).map num)),
    ("pos",toJson ((clauses f true).map fun c => c.map slot)),
    ("neg",toJson ((clauses f false).map fun c => c.map slot))]
abbrev Check := (Form Fact × Form Fact)
def forms : List Check :=
  schemes.filterMap fun r => do
    let a ← extract sheet r .configure
    let b ← extract sheet r .block
    pure (a,b)
def pack (cs : List Check) (i : Nat) : Nat :=
  let x := row i
  let k := cs.foldl (fun j (a,b) => j*4 + resultPair (eval x a,eval x b)) 0
  let t (j : Nat) (l : Bool) :=
    let y := ([(false,false),(false,true),(true,false),(true,true)] : List Pair).foldl
      (fun z p => z*2 + code (feasible x l p)) 0
    let r := (Ask63.ask x l).length
    let f := Groups63.costOf x l
    ((j*16 + y)*4 + r)*4 + f
  (t (t k false) true * 2 + code (decide (D false x))) * 2 + code (decide (D true x))

open Events63
def events := [good false,good true,alien,other,defaultOnly,{good true with time:=false}]
def history (i : Nat) := (events.zipIdx.filter fun (_,j) => i.testBit j).map Prod.fst
def obs (i : Nat) :=
  let es := history i
  [code (A es),code (H es),code (pooled es),code (es.any outside)]

def preview : IO Unit := do
  let cs := forms
  if cs.length != 6 then throw (IO.userError "Incomplete recipe set")
  let mut data : Array Nat := #[]
  for i in [:16384] do data := data.push (pack cs i)
  let rr := schemes.flatMap fun r => [cards r .configure,cards r .block]
  let cat := [false,true].flatMap fun s => [false,true].map fun l =>
      (Spectrum63.catalogue s l).map num
  IO.println (Json.mkObj [("data",toJson data),("cards",toJson rr),
    ("catalogues",toJson cat),("events", toJson ((List.range 64).map obs))]).compress
#eval preview
end Probe63
