import Trial

namespace MaskTrial
open Selector Precheck Trial

def observations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun x => (observations n).map (x :: ·)
def showObs (s : Row) := String.join (s.map fun i => if i == 2 then "?" else toString i)
def known (s : Row) : Row := s.zipIdx.filterMap fun (v,n) =>
  if v < 2 then some (2*n+v) else none
def rejected (s : Row) : Row := s.zipIdx.map fun (v,n) => 2*n+(1-v)

structure World where
  row : Row
  now : Nat
  allowedOld : List Nat

def ages : List World := bits.flatMap fun x => bits.map fun g =>
  ⟨[bit x,bit g],bit (x && g),[0,1]⟩

def foodStates (pair : Bool) : List World := bits.flatMap fun n => bits.flatMap fun p =>
  bits.flatMap fun k => bits.map fun x =>
    let output := fun q => if pair then joint (branches n q k x) else bit (fires n q k x)
    ⟨[bit n,bit p,bit (!p),bit k,bit x],output p,[output false,output true]⟩

def partialRows (kind : String) (width count : Nat) (ws : List World) : IO Unit := do
  for old in [:count] do
    for shared in (if kind == "A" then [false] else bits) do
      let chosen := ws.filter fun w => !shared || w.allowedOld.contains old
      let live := trim (chosen.map fun w => rejected w.row)
      let bad := trim ((chosen.filter fun w => w.now != old).map fun w => rejected w.row)
      let images := (List.range count).map fun y =>
        trim ((chosen.filter fun w => w.now == y).map fun w => rejected w.row)
      for obs in observations width do
        let s := known obs
        let ok := decideAt live bad true s
        let deny := decideAt live bad false s
        let image := String.join (images.zipIdx.filterMap fun (x,n) =>
          if anyAt x s then some (toString n) else none)
        IO.println (String.intercalate "\t"
          [kind,toString old,showObs obs,toString (bit shared),toString (bit ok),
            toString (bit deny),image])

def setBits (size word : Nat) := (List.range size).filter fun n => word.testBit n
def tiny : IO Unit := do
  for k in [:256] do
    let l := (setBits 8 k).map (setBits 3)
    let cut := trim l
    for j in [:8] do
      let s := setBits 3 j
      IO.println s!"T\t{k}\t{j}\t{bit (anyAt l s)}\t{bit (anyAt cut s)}\t{cut.length}"

end MaskTrial
def main : IO Unit := do
  MaskTrial.partialRows "A" 2 2 MaskTrial.ages
  MaskTrial.partialRows "F" 5 2 (MaskTrial.foodStates false)
  MaskTrial.partialRows "J" 5 3 (MaskTrial.foodStates true)
  MaskTrial.tiny
