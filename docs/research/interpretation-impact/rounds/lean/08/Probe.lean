namespace Probe8
open Meeting Ballot Dependency External Transition EventTime CnLaw.Semantics.PropertyRenewal

def mark : FactStatus → String
  | .established => "1"
  | .negated => "0"
  | .undetermined => "?"

def evidence : Evidence → String
  | .yes => "1"
  | .no => "0"
  | .unknown => "?"

#eval show IO Unit from do
  for p in [:61] do
    let mut line := ""
    for y in [:61] do
      let x := literalRecall (record 60 p y)
      let v := decisionPasses 60 y
      let z := changedDenominator 60 p y
      let q := mark x ++ mark v ++ mark z
      if q.contains '?' then
        line := line ++ (if q == "11?" then "u" else q ++ "!")
      else
        line := line ++ toString ((x == .established).toNat + 2*(v == .established).toNat + 4*(z == .established).toNat)
    IO.println s!"B {p} {line}"
  for q in [FactStatus.established,.undetermined,.negated] do
    IO.println s!"X {mark q} {mark (literalRecall (proxy q))}"
  for g in ([-1,0,1,90] : List Int) do
    for p in [Phase.before,.atExpiry,.after] do
      for t in [Period.statutory,.agreedOne,.agreedZero] do
        let z := answer g p t
        IO.println s!"D {g} {p.ctorIdx} {t.ctorIdx} {(decide (allowed g p)).toNat} {evidence z.1}{evidence z.2}{evidence (earlierDateOnly g p t)}"
  let missing := answer 0 .unknown .agreedZero
  IO.println s!"U {evidence missing.1}{evidence missing.2}"
  for a in [false,true] do
    for e in [false,true] do
      let mut v := ""
      for (g,p) in ([(90,.before),(1,.before),(0,.before),(0,.atExpiry),(0,.after),(-1,.after)] : List (Int × Phase)) do
        v := v ++ evidence (Debate.asEv (Debate.cut a e g p))
      IO.println s!"F {a.toNat}{e.toNat} {v}"
  for (name,u) in [("star",star),("triangle",triangle)] do
    for y in [:8] do
      for n in [:8] do
        if (y &&& n) == 0 then
          let c := canonical u y
          let f := (List.finRange 16).filter (fun k => decide (matchesSpec u y n k))
          let mask := (List.finRange 4).foldl (fun (x : Nat) i => if c i then x+2^i.val else x) 0
          IO.println s!"Q {name} {y} {n} {mask} {observed u c} {f.length}"
    for k in [:16] do
      for off in [true,false] do
        for i in List.finRange 4 do
          IO.println s!"E {name} {k} {i.val} {off.toNat} {observed u (paused k)} {observed u (step (paused k) i off)}"
end Probe8
