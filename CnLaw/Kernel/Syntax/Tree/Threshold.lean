import CnLaw.Kernel.Syntax.Tree.Static

namespace CnLaw.Syntax.Static
open CnLaw.VotingThreshold CnLaw.Organization
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- A compound ratio retains all four operands in source order. A lexical
threshold has a single source. No arithmetic is inferred from spelling. -/
structure Threshold (s : Selected db key) where
  phrase : Cursor s
  operands : List (Cursor s)
  value : RatioThreshold
  valid : value.valid = true

private def Cursor.directMeaning (c : Cursor s) : Option SourceAtomicMeaning := do
  let some [binding] := c.node.row.value | none
  binding.meaning

private def Cursor.fractionAt (c : Cursor s) : Except Failure (Threshold s) := do
  let some [holder,num,cmp] := c.children | throw .invalidTree
  let some [den,division] := holder.children | throw .invalidTree
  unless holder.node.row.grammar.dependency == some .nmod &&
      division.node.row.grammar.dependency == some .«case» &&
      den.node.row.grammar.category == .lex .NUM && num.node.row.grammar.category == .lex .NUM &&
      den.node.row.grammar.dependency.isNone && num.node.row.grammar.dependency.isNone &&
      cmp.node.row.grammar.dependency == some .advmod do throw .wrongSource
  let some (.quantityMagnitude d) := den.directMeaning | throw .missingEvidence
  let some (.ratioRole .division) := division.directMeaning | throw .missingEvidence
  let some (.quantityMagnitude n) := num.directMeaning | throw .missingEvidence
  let some (.ratioBoundary k) := cmp.directMeaning | throw .missingEvidence
  let ratio : RatioThreshold := ⟨n,d,k⟩
  if h : ratio.valid then return ⟨c,[den,division,num,cmp],ratio,h⟩
  throw .invalidTree

/-- Select exactly one threshold in a governing constituent. Different
proposal and adoption clauses cannot donate each other's numerals. -/
def Cursor.threshold (c : Cursor s) : Except Failure (Threshold s) := do
  let mut result := none
  let mut markers := []
  for i in [c.node.start:c.id+1] do
    let some node := Cursor.at? s i | throw .invalidTree
    match node.directMeaning with
    | some (.ratioThreshold value) =>
      if result.isSome then throw .conflict
      if h : value.valid then
        result := some (⟨node,[node],value,h⟩ : Threshold s)
      else throw .invalidTree
    | some (.ratioRole .division) => markers := i :: markers
    | some (.ratioBoundary _) =>
      if result.isSome then throw .conflict
      let some parent := Cursor.at? s (i+1) | throw .invalidTree
      unless i < c.id && parent.node.children.getLast? == some i do throw .wrongSource
      result := some (← parent.fractionAt)
    | _ => pure ()
  let some answer := result | throw .missingField
  unless markers.reverse == (answer.operands.filter
    (·.directMeaning == some (.ratioRole .division))).map (·.id) do throw .wrongSource
  return answer

/-- The caller supplies evidence of the relevant denominator population.
Missing counts are not a vote against the motion. -/
def Threshold.evaluate (t : Threshold s) (count base : Option Nat) : Except Failure FactStatus := do
  let some n := count | return .undetermined
  let some d := base | return .undetermined
  if d == 0 || n > d then throw .invalidTree
  return .ofBool (t.value.meets n d)

theorem Threshold.evaluate_known (t : Threshold s) (count base : Nat)
    (positive : base ≠ 0) (within : count ≤ base) :
    t.evaluate (some count) (some base) = .ok (.ofBool (t.value.meets count base)) := by
  simp [evaluate, positive, Nat.not_lt.mpr within]
  rfl

/-- A universal determiner binds the entire named population. It does
not silently subtract exclusions or substitute the attendees. -/
inductive Population where
  | whole
  | eligible (basis : DenominatorBase)
  deriving DecidableEq

structure Vote (s : Selected db key) where
  threshold : Threshold s
  base : Cursor s
  population : Population

def Cursor.vote (c : Cursor s) : Except Failure (Vote s) := do
  let threshold ← c.threshold
  let mut current := threshold.phrase
  for i in [current.id + 1:c.id + 1] do
    let some parent := Cursor.at? s i | throw .invalidTree
    unless parent.node.children.contains current.id do continue
    let some children := parent.children | throw .invalidTree
    let bases := children.filter (fun child =>
      child.id < current.node.start && child.node.row.grammar.dependency == some .nmod)
    if !bases.isEmpty then
      let [base] := bases | throw .conflict
      let mut population := none
      for j in [base.node.start:base.id + 1] do
        let some word := Cursor.at? s j | throw .invalidTree
        let some value := word.directMeaning | continue
        let p ← match value with
          | .denominatorBase k => pure (Population.eligible k)
          | .quantifier .universal =>
            unless word.node.row.grammar.dependency == some .det do throw .wrongSource
            pure Population.whole
          | _ => continue
        if population.isSome then throw .conflict
        population := some p
      let some p := population | throw .missingEvidence
      return ⟨threshold,base,p⟩
    current := parent
  throw .missingEvidence

def Vote.evaluate (v : Vote s) (tally : Tally) : Except Failure FactStatus := do
  unless tally.valid do throw .invalidTree
  let base := match v.population with
    | .whole => tally.total
    | .eligible basis => tally.denominator basis
  v.threshold.evaluate (some tally.yes) (some base)

/-- A tally alone supplies no authority to exclude voters. A legal basis
for a deduction must be established separately before using the adjusted
count. Invalid or incomplete evidence cannot establish rejection. -/
def Vote.approvalStatus (vote : Vote s) (tally : Tally) : FactStatus :=
  if tally.excluded != 0 then .undetermined
  else (vote.evaluate tally).toOption.getD .undetermined

end CnLaw.Syntax.Static
