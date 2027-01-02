-- Run after Rebuttal.lean. Raw enumerations are test observations.
namespace Probe
open CnLaw.Semantics.ElectronicData Rebut
def bit (b : Bool) : String := if b then "1" else "0"
def vals := [false,true]
def levels := [Counter.absentOrInsufficient,Counter.rebutsOnly,Counter.overturns]
def policies := [Policy.objectionWins,Policy.unresolved,Policy.defenceWins]
def label : Effect → String
  | .mustConfirm => "must"
  | .mayConfirm => "may"
  | .review => "review"
def status (x : State) :=
  if !x.base then "off" else if grounded x .reason then "in"
  else if out x .reason then "out" else "open"
def atBit (x i : Nat) : Bool := x.testBit (10-i)
def raw (i : Nat) : Grounds :=
  ⟨atBit i 0,atBit i 1,atBit i 2,atBit i 3,atBit i 4,atBit i 5,atBit i 6,atBit i 7,
    atBit i 8,atBit i 9,atBit i 10⟩
#eval show IO Unit from do
  for i in [:2048] do
    for n in vals do
      for k in levels do
        let actual := effect (raw i) n k
        let a := if k == .rebutsOnly then Counter.overturns else k
        let b := if k == .rebutsOnly then Counter.absentOrInsufficient else k
        IO.println ("E" ++ label actual ++ bit (actual != effect (raw i) n a) ++
          bit (actual != effect (raw i) n b))
  for g in vals do
    for n in vals do
      for k in levels do
        for l in vals do
          for h in vals do
            for p in policies do
              let a := status ⟨g,r k,l,p⟩
              let b := status ⟨n,t k,h,p⟩
              let z := label (Bridge.result {keptAsArchives := g} n k l h p)
              let ok := !(Bridge.surviving (t k) h p) || Bridge.surviving (r k) l p
              let code := if p == .defenceWins then "2" else if p == .unresolved then "1" else "0"
              IO.println ("G" ++ bit g ++ bit n ++ bit (r k) ++ bit (t k) ++
                bit l ++ bit h ++ code ++ a ++ b ++ z ++ bit ok)

open CnLaw.Semantics.ElectronicService
def bcode : Option Basis → String
  | none => "-"
  | some .arrival => "a"
  | some .direct => "d"
  | some .presumed => "p"
#eval show IO Unit from do
  for ok in vals do
    for a in [Address.supplied,.confirmed,.identifiedOnly,.unverified] do
      for arrival in [none, some 1] do
        for i in [:16] do
          let c : Consent := {express := true, finding := .established, capableOfConfirmingReceipt := ok}
          let x : Evidence := ⟨i.testBit 3,i.testBit 2,i.testBit 1,i.testBit 0,none⟩
          let y := {x with provedNonreceipt := some .systemError}
          IO.println ("S" ++ bcode (basis c a arrival x) ++ bcode (basis c a arrival y) ++
               bit (serviceDay c a arrival x != serviceDay c a arrival y))
end Probe
