-- Append to FiniteGrounded.lean, executed as one Lean input.
namespace Probe
open Ground
def encode {n : Nat} (s : Marks n) : Nat :=
  (List.finRange n).foldl (fun k i => if has s i then k + 2^i.val else k) 0
def fromBits (n live edges : Nat) : Graph n :=
  ⟨fun i => live.testBit i.val, fun a b => edges.testBit (n*a.val+b.val)⟩
def report (n live edges : Nat) : IO Unit := do
  let g := fromBits n live edges
  let s := solve g
  let faster := early g
  if s != faster then throw (IO.userError "early stop mismatch")
  IO.println s!"G {n} {live} {edges} {encode s} {encode (attacked g s)}"

#eval show IO Unit from do
  for n in [:4] do
    for live in [:2^n] do
      for edges in [:2^(n*n)] do
        report n live edges
  for edges in [:65536] do
    report 4 15 edges
  for n in [0,1,2,3,4,5,6,9,16,31,32,63,64,127,128] do
    let g := chain n
    let s := solve g
    let k := (n+1)/2
    let prev := stage g (k-1)
    if s != early g || step g s != s then throw (IO.userError "long chain mismatch")
    IO.println s!"L {n} {encode s} {encode prev}"
open CnLaw.Semantics.ElectronicData
def bit (b : Bool) : String := if b then "1" else "0"
def values := [false,true]
def levels := [Counter.absentOrInsufficient,Counter.rebutsOnly,Counter.overturns]
def tag : Effect → String
  | .mustConfirm => "must"
  | .mayConfirm => "may"
  | .review => "review"
def atBit (x i : Nat) : Bool := x.testBit (10-i)
def raw (i : Nat) : Grounds :=
  ⟨atBit i 0,atBit i 1,atBit i 2,atBit i 3,atBit i 4,atBit i 5,atBit i 6,atBit i 7,
    atBit i 8,atBit i 9,atBit i 10⟩
#eval show IO Unit from do
  for i in [:2048] do
    for n in values do
      for k in levels do
        let actual := effect (raw i) n k
        let via := Adapt.dataGraph (raw i) n k
        if via != actual then throw (IO.userError "data mismatch")
        IO.println ("E " ++ tag via)

open CnLaw.Semantics.ElectronicService
def bcode : Option Basis → String
  | none => "-"
  | some .arrival => "a"
  | some .direct => "d"
  | some .presumed => "p"
#eval show IO Unit from do
  for ok in values do
    for a in [Address.supplied,.confirmed,.identifiedOnly,.unverified] do
      for day in [none, some 1] do
        for i in [:16] do
          for proof in [none,some Circumstance.systemError,some .notUsedByRecipient,
              some .readByAnother,some .other] do
            let c : Consent := {express := true, finding := .established, capableOfConfirmingReceipt := ok}
            let e : Evidence := ⟨i.testBit 3,i.testBit 2,i.testBit 1,i.testBit 0,proof⟩
            let via := Adapt.serviceGraph c a day e
            let date := via.bind (fun _ => day)
            if via != basis c a day e || date != serviceDay c a day e then
              throw (IO.userError "service mismatch")
            IO.println ("S " ++ bcode via ++ bit date.isSome)
  for n in values do
    for l in values do
      for p in values do
        let via := Adapt.receiptGraph n l p
        if via != Receipt.receiptPresumesApparentInspection n l p then
          throw (IO.userError "receipt mismatch")
        IO.println ("R " ++ bit via)
open CnLaw.Semantics.MarketDominance
#eval show IO Unit from do
  for s in [Scope.belowThreshold,.excluded,.mayPresume] do
    for a in values do
      for p in values do
        let via := Adapt.marketGraph s a p
        if via != mustNotFind s a p then throw (IO.userError "market mismatch")
        IO.println ("M " ++ bit via)
end Probe
