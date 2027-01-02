namespace TestSix
open Ground Complete Robust Property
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

def sameReading (fs : List Fact) : Bool :=
  vals.any fun i => fs.all fun f =>
    (admitted f).contains i && (Cached.family (net (encode f) i)).all (fun s => has s 0)

def marks {n : Nat} (s : Marks n) : Nat :=
  (List.finRange n).foldl (fun k i => if has s i then k+2^i.val else k) 0
#eval show IO Unit from do
  for f in allFacts do
    for a in admitted f do
      let g := net (encode f) a
      let es := Cached.family g
      let val := legalAnswer (encode f) a
      if val == .unknown || es.length != 1 || es.any (fun s => has s 0 != (val == .yes)) then
        throw (IO.userError "property graph mismatch")
      IO.println s!"P {f.timing.ctorIdx}{f.term.ctorIdx}{bit f.written}{bit f.recipient}{bit a} {bit (val == .yes)} {marks (es.headD (bottom 2))}"
  for t in [:5] do
    for p in [:4] do
      for w in [:3] do
        for r in [:3] do
          let fs := allFacts.filter (fitsRow t p w r)
          IO.println s!"Q {t}{p}{w}{r} {fs.length} {patternCode (problem fs)} {bit (sameReading fs)}"
  IO.println s!"K {patternCode Robust.flip} {patternCode disputed} {patternCode (problem [])} {patternCode {Robust.flip with readings := fun f => if f then [] else [false]}}"

open GC Crossing
#eval show IO Unit from do
  for m in [Motion.walking,.haltedByCar,.waiting] do
    for b in vals do
      let e : Encounter := ⟨m,b⟩
      let es := Cached.family (graph e)
      if es.length != 1 || es.any (fun s => has s 0 != stopDuty e) then
        throw (IO.userError "encounter graph mismatch")
      IO.println s!"C {m.ctorIdx}{bit b} {bit (stopDuty e)} {bit (stopDuty (stoppedByApproach e))}"
  for i in [:4] do
    for j in [:3] do
      let fs := [Motion.walking,.haltedByCar,.waiting].flatMap fun m =>
        vals.map (fun b => Encounter.mk m b)
      let chosen := fs.filter fun e => matchesId i e.motion.ctorIdx 3 &&
        matchesId j (if e.signal then 1 else 0) 2
      IO.println s!"H {i}{j} {chosen.length} {patternCode (instance90 chosen)}"

open Money Freight
def options : List Input := [.missing,.unavailable,.conflict,.known 9000,.known 12000]
def showAmount : Input → String
  | .known n => toString n
  | .missing => "m"
  | .unavailable => "u"
  | .conflict => "x"
def showBasis : Selection → String
  | .missing => "m"
  | .conflict => "x"
  | .selected b v => s!"{b.ctorIdx}_{v}"
#eval show IO Unit from do
  for a in options do
    for b in options do
      for z in [Finding.unavailable,.known 10000] do
        for cap in options do
          let (obs,bound) := observe ⟨a,b,z,cap⟩
          IO.println s!"M {showAmount a} {showAmount b} {showAmount z} {showAmount cap} {showBasis obs.basis} {showAmount obs.specialLimit} {showAmount bound}"
end TestSix
