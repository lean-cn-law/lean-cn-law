namespace Stress
open Meeting Matrix FullMeeting
def matched (c : RecallCase) (target : Bool) : Nat :=
  (List.finRange 6).foldl (fun k i => if bit c i == target then k+2^i.val else k) 0

def testFamily (name : String) (values : Array Nat) : IO Unit := do
  let mut miss1 := 0
  let mut miss2 := 0
  let mut miss3 := 0
  let mut total := 63
  for i in [:values.size] do
    let a := values[i]!
    total := total &&& a
    if a == 0 then miss1 := miss1+1
    for j in [i+1:values.size] do
      let b := a &&& values[j]!
      if b == 0 then miss2 := miss2+1
      for k in [j+1:values.size] do
        if b &&& values[k]! == 0 then
          if miss3 == 0 then IO.println s!"W {name} {i} {j} {k}"
          miss3 := miss3+1
  IO.println s!"T {name} {values.size} {miss1} {miss2} {miss3} {total}"

#eval show IO Unit from do
  let rows := (List.range 64).map switches
  let privateRows := (List.range 6).map (fun i => switches (2^i))
  let abc := [compactWitnessA,compactWitnessB,compactWitnessC]
  let tighter := fun c => decide (mutant c = .established)
  let charter := fun c => bit c 1
  for (name,cs,query) in [("majority",rows,synthetic), ("mutant",rows,tighter),
       ("charter",rows,charter), ("three",abc,tighter), ("four",abc++[charterWitness],tighter),
       ("private",privateRows,fun _ => false)] do
    let masks := cs.map fun c => matched c (query c)
    testFamily name masks.toArray
end Stress
