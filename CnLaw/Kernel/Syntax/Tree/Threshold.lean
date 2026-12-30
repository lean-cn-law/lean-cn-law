import CnLaw.Kernel.Syntax.Tree.Nominal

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
  let some children := c.children | throw .invalidTree
  let [num] := children.filter (fun n => n.node.row.grammar.category == .lex .NUM &&
    n.node.row.grammar.dependency.isNone && n.node.children.isEmpty) | throw .wrongSource
  let [cmp] := children.filter (fun x =>
    match x.directMeaning with | some (.ratioBoundary _) => true | _ => false)
    | throw .wrongSource
  let [holder] := children.filter (fun child =>
    child.node.row.grammar.dependency == some .nmod &&
      (child.children.getD []).any (fun part => part.directMeaning == some (.ratioRole .division)))
    | throw .wrongSource
  let some parts := holder.children | throw .invalidTree
  let [den] := parts.filter (fun n =>
    n.node.row.grammar.category == .lex .NUM && n.node.row.grammar.dependency.isNone &&
      n.node.children.isEmpty) | throw .wrongSource
  let [division] := parts.filter (fun x => x.directMeaning == some (.ratioRole .division))
    | throw .wrongSource
  unless parts.length == 2 && division.node.row.grammar.dependency == some .«case» &&
      division.node.children.isEmpty && cmp.node.children.isEmpty &&
      cmp.node.row.grammar.dependency == some .advmod do throw .wrongSource
  -- A population may precede or follow the actual fraction, including a
  -- nominal/adpositional nmod sibling. It cannot donate numeric operands.
  let extra := children.filter (fun x => ![holder.id,num.id,cmp.id].contains x.id)
  unless extra.length ≤ 1 && extra.all (fun x =>
      x.node.row.grammar.dependency == some .nmod &&
        [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .ADP].contains x.node.row.grammar.category)
    do throw .wrongSource
  let some (.quantityMagnitude d) := den.directMeaning | throw .missingEvidence
  let some (.ratioRole .division) := division.directMeaning | throw .missingEvidence
  let some (.quantityMagnitude n) := num.directMeaning | throw .missingEvidence
  let some (.ratioBoundary k) := cmp.directMeaning | throw .missingEvidence
  let ratio : RatioThreshold := ⟨n,d,k⟩
  let operands := children.flatMap fun x => if x.id == holder.id then parts
    else if x.id == num.id || x.id == cmp.id then [x] else []
  if h : ratio.valid then return ⟨c,operands,ratio,h⟩
  throw .invalidTree

/-- Select exactly one threshold in a governing constituent. Different
proposal and adoption clauses cannot donate each other's numerals. -/
def Cursor.threshold (c : Cursor s) : Except Failure (Threshold s) := do
  let mut result := none
  let mut markers := []
  let mut pendingBoundary : Option Nat := none
  for i in [c.node.start:c.id+1] do
    let some node := Cursor.at? s i | throw .invalidTree
    match node.directMeaning with
    | some (.ratioThreshold value) =>
      if result.isSome || pendingBoundary.isSome then throw .conflict
      if h : value.valid then
        result := some (⟨node,[node],value,h⟩ : Threshold s)
      else throw .invalidTree
    | some (.ratioRole .division) => markers := i :: markers
    | some (.ratioBoundary _) =>
      if result.isSome || pendingBoundary.isSome then throw .conflict
      pendingBoundary := some i
    | _ => pure ()
    -- The real direct parent, not the next postorder row, owns the
    -- comparison. The pending boundary is consumed exactly once.
    if let some b := pendingBoundary then
      if node.node.children.contains b then
        result := some (← node.fractionAt)
        pendingBoundary := none
  unless pendingBoundary.isNone do throw .wrongSource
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

/-- One ratio and its locally attached population. A count does not
supply a voting denominator rule unless a real source marker says so. -/
structure RatioCriterion (s : Selected db key) where
  threshold : Threshold s
  base : Cursor s
  population : Option Population
  populationMarker : Option (Cursor s)
  domainHead : Option (Cursor s)

private def populationAt (base : Cursor s) :
    Except Failure (Option (Cursor s) × Option (Cursor s × Population)) := do
  let nominal ← if base.node.row.grammar.category == .lex .ADP then do
      let some (_, complement) := base.adposition .obl | throw .wrongSource
      pure complement
    else pure base
  let (head,modifiers) ← nominal.nominalScopeWithDependents (fun r => [.det,.amod].contains r) true true
  let mut population := none
  for word in head.toList ++ modifiers do
    let some value := word.directMeaning | continue
    let p ← match value with
      | .denominatorBase k => pure (Population.eligible k)
      | .quantifier .universal =>
        unless word.node.row.grammar.dependency == some .det do throw .wrongSource
        pure Population.whole
      | _ => continue
    if population.isSome then throw .conflict
    population := some (word,p)
  if head.isNone then
    let some (marker,.whole) := population | throw .missingEvidence
    unless modifiers.map (·.id) == [marker.id] do throw .wrongSource
  return (head,population)

private def populationCandidates (threshold : Threshold s)
    (children : List (Cursor s)) (focus : Cursor s) : List (Cursor s) :=
  children.filter fun child =>
    child.id != focus.id && child.node.row.grammar.dependency == some .nmod &&
      !(threshold.operands.any fun operand =>
        child.node.start ≤ operand.id && operand.id ≤ child.id)

def Cursor.ratioCriterion (c : Cursor s) : Except Failure (RatioCriterion s) := do
  let threshold ← c.threshold
  let mut current := threshold.phrase
  -- Numerator, denominator and the population can be siblings (e.g.
  -- numerator-before-denominator followed by the population).
  let some localChildren := current.children | throw .invalidTree
  let localBases := populationCandidates threshold localChildren current
  if !localBases.isEmpty then
    let [base] := localBases | throw .conflict
    let (head,p) ← populationAt base
    return ⟨threshold,base,p.map Prod.snd,p.map Prod.fst,head⟩
  -- Follow only actual enclosing nominal constituents, never an
  -- alternative branch or another event's population.
  for i in [current.id + 1:c.id + 1] do
    let some parent := Cursor.at? s i | throw .invalidTree
    unless parent.node.children.contains current.id do continue
    let rootRatio := parent.id == c.id && parent.node.row.grammar.category == .S
    unless (rootRatio || [.lex .NOUN,.lex .NUM,.lex .PROPN,.lex .PRON].contains
        parent.node.row.grammar.category) &&
        [none,some UD.DepRel.nummod].contains current.node.row.grammar.dependency do
      throw .wrongSource
    let some children := parent.children | throw .invalidTree
    let bases := populationCandidates threshold children current
    -- An elliptical ratio-only sentence can directly state the fraction and
    -- its population. At the selected sentence root only, reject all other
    -- content siblings, before they can donate another event's scope.
    if rootRatio then
      let [base] := bases | throw (if bases.isEmpty then .missingEvidence else .conflict)
      unless children.all (fun child => child.id == current.id || child.id == base.id ||
          (child.node.row.grammar.category == .lex .PUNCT && child.node.children.isEmpty &&
            child.node.row.grammar.dependency.isNone && !child.node.row.grammar.adjunction)) do
        throw .wrongSource
    if !bases.isEmpty then
      let [base] := bases | throw .conflict
      let (head,p) ← populationAt base
      return ⟨threshold,base,p.map Prod.snd,p.map Prod.fst,head⟩
    current := parent
  throw .missingEvidence

def Cursor.vote (c : Cursor s) : Except Failure (Vote s) := do
  let criterion ← c.ratioCriterion
  let some population := criterion.population | throw .missingEvidence
  return ⟨criterion.threshold,criterion.base,population⟩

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
