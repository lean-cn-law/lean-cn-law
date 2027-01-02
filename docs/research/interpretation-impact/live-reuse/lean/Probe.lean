import Controls

/- Only the test driver uses compiled evaluation. No theorem depends on the
   results printed here. All correctness proofs are in the imported modules. -/
namespace Probe29
open Live29 Native29 Review29 Controls29
open CnLaw CnLaw.Organization CnLaw.Findings.NationalAudit

def alphabet : List FactStatus := [.negated,.undetermined,.established]
def actionCode : Action → String
  | .hold => "H"
  | .copy => "K"
  | .call => "C"

def options (f : Bool → Bool → Action) :=
  String.join <| both.flatMap fun i => both.map fun j => actionCode (f i j)
def pairCode (p : FactStatus × FactStatus) := 10 * code p.1 + code p.2
def bins (x : Bool → Bool) := (x false).toNat + 2 * (x true).toNat
def decode (n : Nat) (i : Bool) := n.testBit i.toNat
def deps (n : Nat) := (List.range 4).filterMap fun k =>
  if n.testBit k then some (both.filter (decode k)) else none
def rule (n : Nat) : Rules Bool := fun i =>
  if i then deps (n/16) else deps (n%16)
def verdict (h m : Nat) :=
  letI : Decidable (Social.inArt82DoubleWageWindow h m) := by
    unfold Social.inArt82DoubleWageWindow; infer_instance
  letI : Decidable (SocialTight.inArt82DoubleWageWindow h m) := by
    unfold SocialTight.inArt82DoubleWageWindow; infer_instance
  ((decide (Social.inArt82DoubleWageWindow h m)).toNat,
    (decide (SocialTight.inArt82DoubleWageWindow h m)).toNat)

def casesOut : IO Unit := do
  for d in alphabet do
    for n in [0,1,7] do
      for e in alphabet do
        let a := old30 d n e
        let b := new30 d n e
        let pred := options (assessor d e)
        let keepPair := decideFlags ids [.expense,.pair] (pairRules d e)
          (fun _ => true) (fun _ => 0) .pair
        IO.println s!"A|{code d}|{n}|{code e}|{pairCode a}|{pairCode b}|{pred}|{keepPair.toNat}"
    for x in alphabet do
      for y in alphabet do
        IO.println s!"N|{code d}|{code x}|{code y}|{pairCode (old29 d x y)}|{pairCode (new29 d x y)}"
  let h := 24000
  for i in [0:14] do
    let m := h+i
    let v := verdict h m
    IO.println s!"L|{h}|{m}|{v.1}|{v.2}|{options (month h m)}"

def graphOut : IO Unit := do
  for nr in [0:256] do
    let r := rule nr
    let base := recalc r 2
    for nh in [0:4] do
      let hot := decode nh
      let dirty := both.filter hot
      let lo := bins (recalc (change r hot false) 2)
      let hi := bins (recalc (change r hot true) 2)
      let stable := bins (fenceAt both r hot base)
      IO.println s!"R|{nr}|{nh}|{bins base}|{lo}|{hi}|{stable}"
      for nx in [0:4] do
        let old := decode nx
        let raw := bins (update dirty r old dirty.length)
        for k in [0:4] do
          let rank := fun j => (decode k j).toNat
          let a := check both dirty r old rank
          let got := bins (decideFlags both dirty r old rank)
          IO.println s!"G|{nr}|{nh}|{nx}|{k}|{a.toNat}|{raw}|{got}"

#eval casesOut
#eval graphOut
end Probe29
