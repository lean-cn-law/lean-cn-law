-- Append to the fourth-round base and fifth-round Complete.lean, in that order.
namespace Experiment
open Ground Complete
def encode {n : Nat} (s : Marks n) : Nat :=
  (List.finRange n).foldl (fun k i => if has s i then k + 2^i.val else k) 0
def fromBits (n live edges : Nat) : Graph n :=
  ⟨fun i => live.testBit i.val, fun a b => edges.testBit (n*a.val+b.val)⟩
def report (n live edges : Nat) : IO Unit := do
  let g := fromBits n live edges
  let es := Cached.family g
  let encoded := es.map encode
  let u := Cached.width g
  let lo := encode (solve g)
  let union := encoded.foldl (fun a b => a ||| b) 0
  let sets := String.intercalate "," (encoded.map toString)
  IO.println s!"G {n} {live} {edges} {lo} {u} {union} {sets}"

#eval show IO Unit from do
  for n in [:4] do
    for live in [:2^n] do
      for edges in [:2^(n*n)] do
        report n live edges
  for edges in [:65536] do
    report 4 15 edges
  for n in [8,16,32,64,128] do
    let es := Cached.family (chain n)
    IO.println s!"L {n} {Cached.width (chain n)} {es.length} {encode (es.headD (bottom n))}"
  let g := Joint.splitDefence
  IO.println ("J " ++ String.intercalate "," ((Cached.family g).map (fun s => toString (encode s))))
  for xs in ([[0,1],[0,2],[1,2],[0,1,2]] : List (List (Fin 6))) do
    IO.println s!"P {Joint.supports g xs}"
  for x in List.finRange 6 do
    let code := match classify g x with
    | .always => "a"
    | .sometimes => "s"
    | .never => "n"
    | .inactive => "-"
    IO.println s!"W {x.val} {code} {(witness g x).map encode |>.getD 99}"

-- In each of four legacy models check all extensions against its original observable.
def checkUnique {n : Nat} (g : Graph n) : IO Unit := do
  if Cached.family g != [solve g] then throw (IO.userError "unexpected extension family")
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
        checkUnique (Adapt.routes (ordinary (raw i)) n (k != .absentOrInsufficient) (k == .overturns))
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
            if c.permits && a == .identifiedOnly then
              checkUnique (Adapt.routes (e.readFeedback || e.otherReceiptProof)
                (e.acknowledged || e.actedOnContent) (!e.provedNonreceipt.isNone) false)
            let via := Adapt.serviceGraph c a day e
            let date := via.bind (fun _ => day)
            if via != basis c a day e || date != serviceDay c a day e then
              throw (IO.userError "service mismatch")
            IO.println ("S " ++ bcode via ++ bit date.isSome)
  for n in values do
    for l in values do
      for p in values do
        checkUnique (Adapt.challenge (n && l) p)
        let via := Adapt.receiptGraph n l p
        if via != Receipt.receiptPresumesApparentInspection n l p then
          throw (IO.userError "receipt mismatch")
        IO.println ("R " ++ bit via)
open CnLaw.Semantics.MarketDominance
#eval show IO Unit from do
  for s in [Scope.belowThreshold,.excluded,.mayPresume] do
    for a in values do
      for p in values do
        checkUnique (Adapt.challenge (s == .mayPresume && a) p)
        let via := Adapt.marketGraph s a p
        if via != mustNotFind s a p then throw (IO.userError "market mismatch")
        IO.println ("M " ++ bit via)

open CnLaw.Semantics.Legislation LegislationExperiment
def sideCode : Option Side → String
  | none => "-"
  | some .left => "l"
  | some .right => "r"
#eval show IO Unit from do
  for a in [none,some Side.left,some .right] do
    for b in [none,some Side.left,some .right] do
      let p : Preference := ⟨a,b⟩
      let es := enumerate (conflict p)
      let masks := String.intercalate "," (es.map (fun v => toString (encode v)))
      IO.println s!"C {sideCode a}{sideCode b} {masks}"
      for issuer in values do
        let actual := LegislationExperiment.select issuer p
        if actual != art103Select issuer p then throw (IO.userError "103 mismatch")
        IO.println s!"A {sideCode actual}"
      for m in values do
        for i in values do
          for c in values do
            let actual := route m i c p
            if actual != art105Laws m i c p then throw (IO.userError "105 mismatch")
            IO.println ("T " ++ bit (actual == .refer .standingCommittee))
end Experiment
