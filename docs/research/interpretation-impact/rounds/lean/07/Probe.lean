namespace Seven
open Robust Property PropertyChange Expansion
def bit (x : Bool) : String := if x then "1" else "0"
def vals := [false,true]
def quantifiers : List Q := [.every,.some]
def patternCode {F I : Type} {n : Nat} (d : Problem F I n) : String := Id.run do
  let mut code := ""
  for a in quantifiers do
    for b in quantifiers do
      for c in quantifiers do
        code := code ++ (match check d a b c with
          | none => "-"
          | some v => bit v)
  return code

def allFacts : List Fact :=
  [Timing.early90,.early1,.exactly,.late].flatMap fun t =>
    [Term.statutory,.agreed1,.agreed0].flatMap fun p =>
      vals.flatMap fun w => vals.map fun r => ⟨t,p,w,r⟩
def matchesId (query actual : Nat) (width : Nat) :=
  query == width || query == actual
def fitsRow (t p w r : Nat) (f : Fact) : Bool :=
  matchesId t f.timing.ctorIdx 4 && matchesId p f.term.ctorIdx 3 &&
  matchesId w (if f.written then 1 else 0) 2 && matchesId r (if f.recipient then 1 else 0) 2


def render (s : Meeting.FactStatus) : String :=
  match s with
  | .undetermined => "?"
  | .established => "1"
  | .negated => "0"
def matrixRow (c : Meeting.RecallCase) : String :=
  String.join ((Meeting.outputs c).map render)
def empirical (i : Matrix.Id6) : Nat :=
  (List.finRange 3).foldl (fun k x =>
    if Matrix.bit (Matrix.compact x) i then k+2^x.val else k) 0

def minCert (rows : List Nat) (target : Nat) : String :=
  let keys := [0,1,2,4,3,5,6,7]
  match keys.find? (fun k => rows.all (fun r => (r &&& k) != (target &&& k))) with
  | none => "="
  | some k => toString k
def marginal (rows : List Nat) : String := String.join ((List.range 3).map fun x =>
  if rows.isEmpty then "-"
  else if rows.all (fun i => i.testBit x) then "1"
  else if rows.any (fun i => i.testBit x) then "?"
  else "0")

#eval show IO Unit from do
  for x in List.finRange 3 do
    let c := Matrix.compact x
    IO.println s!"C {x.val} {matrixRow c} {render (Matrix.mutant c)}"
  IO.println s!"D {matrixRow Meeting.charterWitness} {render (Matrix.mutant Meeting.charterWitness)}"
  IO.println s!"U {matrixRow Matrix.unknown} {matrixRow Matrix.negative}"
  for k in [:64] do
    let c := Matrix.switches k
    IO.println s!"S {k} {matrixRow c} {render (Matrix.mutant c)}"
  for m in [:64] do
    let old := ((List.finRange 6).filter (fun i => m.testBit i.val)).map empirical
    for target in [:8] do
      let aug := target::old
      IO.println s!"R {m} {target} {marginal old} {marginal aug} {minCert old target}"
  for t in [:5] do
    for p in [:4] do
      for w in [:3] do
        for r in [:3] do
          let fs := allFacts.filter (fitsRow t p w r)
          let d := strict fs
          let before := patternCode d
          let after := patternCode (add d more)
          let noop := patternCode (add d (fun _ => [false]))
          if before != noop then throw (IO.userError "duplicate reading")
          IO.println s!"P {t}{p}{w}{r} {fs.length} {before} {after} {bit (fs.any (fun f => f.timing == .exactly && f.term == .agreed0 && f.written && f.recipient))}"
end Seven
