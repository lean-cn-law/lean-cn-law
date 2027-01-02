namespace Rows34
open Law34 Delta34 CnLaw.Examples.GuidingCases CnLaw.Interpretation
def bs := [false,true]
def digit (v : Bool) := if v then "1" else "0"
def code (xs : List Bool) := String.join (xs.map digit)
def row53 :=
  bs.flatMap fun e => bs.flatMap fun o => bs.flatMap fun k => bs.flatMap fun p =>
  bs.flatMap fun i => bs.map fun g => code [onGround e o p i g,onGround e k p i g]
def row16 :=
  bs.flatMap fun a => bs.flatMap fun b => bs.flatMap fun c => bs.map fun d =>
    code [refusal16 a b c d,passes16 a b c d,flat a b (c || d),(a && !b) || c || d]
def row1176 :=
  bs.flatMap fun target => bs.flatMap fun v => bs.flatMap fun r => bs.flatMap fun a =>
  bs.flatMap fun i => bs.map fun g =>
    code [target && risk v r a i g,target && narrow v r a i g,target && wide v r a i g]
def row64 := bs.flatMap fun a => bs.map fun b => code [ground64 a b,a]
def row90 := [Motion.walking,.haltedByCar,.waiting].flatMap fun m =>
  bs.map fun y => code [stopDuty ⟨m,y⟩,!(stopDuty ⟨m,y⟩)]
def os : List (Option Bool) := [none,some false,some true]
def routes := os.flatMap fun a => os.flatMap fun b => os.flatMap fun c =>
  os.flatMap fun d => os.flatMap fun e => os.map fun f =>
    let x := route189 ⟨a,b,c,d,e,f⟩
    let route := match x with
      | .outside => "1"
      | .missing => "2"
      | .breachOnly => "3"
      | .benefitEvidenceNeeded => "4"
      | .mayConsiderBenefit => "5"
    let same := NodeObservation.compareKnown (some x) (some x) == .sameHere
    let provenance := ("189",x) == ("90",x)
    route ++ code [same,provenance]
def tab (n : Nat) : Pair34.Table Bool Unit :=
  ⟨fun x _ => n.testBit (if x then 1 else 0),fun _ x => n.testBit (if x then 3 else 2)⟩
def q : Scope34.F Unit := .neg (.box (.atom ()))
def u : Scope34.F Unit := .box (.neg (.atom ()))
def modals := (List.range 16).flatMap fun i => (List.range 16).map fun j =>
  let v := Pair34.run bs (tab i) (tab j) q false
  let w := Pair34.run bs (tab i) (tab j) u false
  code [v.old,v.delta,w.old,w.delta]
def chainRows := (List.range 9).flatMap fun n => (List.range (2^n)).map fun d =>
  let l := (List.range n).map fun i => d.testBit i
  code [chain l false,chain l true]
def bundle (k : String) (rows : List String) := k ++ ":" ++ String.intercalate "," rows
#eval bundle "law" row53
#eval bundle "nested" row16
#eval bundle "risk" row1176
#eval bundle "sole" row64
#eval bundle "road" row90
#eval bundle "stream" routes
#eval bundle "modal" modals
#eval bundle "chain" chainRows
theorem twoScopes :
    Codec34.emit q ≠ Codec34.emit u ∧ Codec34.parse (Codec34.emit q) = some q ∧
      Codec34.parse (Codec34.emit u) = some u :=
  ⟨(fun h => by have k := (Codec34.injective q u).mp h; cases k),
    Codec34.roundtrip _,Codec34.roundtrip _⟩
end Rows34

#print axioms Rows34.twoScopes
