import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.Predication.ProofAssembly

/-! Proof-only quantity assembly. Coordinates are discovered by the
original measured and bounded readers, then authenticated against one
sparse source roster and the existing reader theorems. No legal model or
new author annotation is introduced. -/
namespace CnLaw.Syntax.Static
open CnLaw CnLaw.Quantitative CnLaw.Objects
open Lean Lean.Meta Lean.Elab Term

-- Proof-discovery hints only: source coordinates and the original
-- reader's candidate values. The Lean theorem checks all these values.
abbrev MeasuredProofHint := Nat × Nat × Nat × Nat × Nat × Nat × CnLaw.Quantitative.Unit × Comparison
abbrev BoundedProofHint := Nat × Nat × List Nat × List Nat × MeasuredProofHint × MeasuredProofHint × ObjectId

def MeasuredBound.proofHint {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (bound : MeasuredBound s) : Except Failure MeasuredProofHint := do
  let some measure := bound.limit.number.parent? | throw .wrongSource
  return (bound.phrase.id,bound.operator.id,measure.id,bound.limit.number.id,bound.limit.unit.id,
    bound.limit.amount,bound.limit.scale,bound.operation)

def Cursor.boundedProofHint {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (nominal : Cursor s) : Except Failure BoundedProofHint := do
  let band ← nominal.boundedQuantity
  let some children := nominal.children | throw .wrongSource
  let (_,retained) ← nominal.nominalWithDependents (· == .nummod) true
  return (nominal.id,band.target.occurrence,children.map (·.id),retained.map (·.id),
    ← band.lower.proofHint,← band.upper.proofHint,band.target.identity)

private theorem resolvedBound {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (cursor : Cursor s) (value : SourcePayloadBinding)
    (resolved : cursor.semanticPayloads = .ok [value]) : cursor.bound = .ok value := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.bound,resolved,pureOk,bind,Except.bind] <;> rfl

private theorem objectFromResolvedIdentity {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (cursor : Cursor s) (value : SourcePayloadBinding) (identity : ObjectId)
    (resolved : cursor.semanticPayloads = .ok [value])
    (terms : (cursor.node.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) = [])
    (direct : value.identity = some identity) (referent : value.referent = none) :
    cursor.objectId = .ok identity := by
  have bearing : (value.identity.isSome || value.referent.isSome) = true := by simp [direct]
  have actual := cursor.objectReference_fromPayload value terms resolved bearing
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.objectId,actual,payloadReference,direct,referent,pureOk,bind,Except.bind] <;> rfl

private theorem retainedSpine {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (nominal head : Cursor s) (actual retained : List (Cursor s))
    (read : nominal.nominalWithDependents (· == .nummod) true = .ok (head,actual))
    (order : actual = retained) :
    nominal.nominalWithDependents (· == .nummod) true = .ok (head,retained) := by
  rw [order] at read
  exact read

private theorem measuredPair {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (parts : List (Cursor s)) (lo hi : Cursor s) (lower upper : MeasuredBound s)
    (low : lo.measuredBound = .ok lower) (high : hi.measuredBound = .ok upper)
    (order : parts = [lo,hi] ∨ parts = [hi,lo]) :
    parts.mapM Cursor.measuredBound = .ok [lower,upper] ∨
      parts.mapM Cursor.measuredBound = .ok [upper,lower] := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  rcases order with order | order
  · left; simp [order,low,high,List.mapM_cons,pureOk,bind,Except.bind] <;> rfl
  · right; simp [order,low,high,List.mapM_cons,pureOk,bind,Except.bind] <;> rfl

private def point (rows : List (Nat × Occurrence Label Bindings × Expr)) (id : Nat) :
    TermElabM (Occurrence Label Bindings × Expr) := do
  let some (_,row,cursor) := rows.find? (fun (position,_,_) => position == id) |
    throwError "measured occurrence missing from checked source roster"
  return (row,cursor)

-- This fallback handles only the original reader's small literal
-- geometry/value premises. It cannot discharge a semantic reader
-- equality (those are furnished by the original checked theorem).
private def checkedGeometry (facts : Array Expr) (goal : Expr) : TermElabM Expr := do
  let saved ← Term.saveState
  try
    -- Rewrite only facts checked from the original source roster and
    -- constructor-level list/option operations. Never decide a cursor.
    let mut rules : SimpTheorems := {}
    for (proof,i) in facts.toList.zipIdx do
      let type ← instantiateMVars (← inferType proof)
      if type.isAppOfArity ``Eq 3 && !type.hasMVar then
        let rhs := type.getAppArgs[2]!
        if !rhs.hasFVar && !rhs.hasMVar then
          rules ← rules.add (.other (Name.num `checkedQuantityField i)) #[] proof
    for rule in [``List.map_cons,``List.map_nil,``List.filter_cons,``List.filter_nil,
        ``List.any_cons,``List.any_nil,``Option.any_some,``Option.any_none,
        ``Option.isNone_some,``Option.isNone_none,``if_pos,``if_neg] do
      rules ← rules.addConst rule
    let context ← Simp.mkContext
      (config := { zetaDelta := true, proj := false, iota := false })
      (simpTheorems := #[rules])
    let (result,_) ← Meta.simp goal context (discharge? := some fun proposition => do
      if proposition.hasFVar || proposition.hasMVar then return none
      try
        let proof ← mkDecideProof proposition
        Meta.check proof
        return some proof
      catch _ => return none)
    let normalized := result.expr
    let proof ← Term.withoutErrToSorry do
      if normalized.hasFVar || normalized.hasMVar then
        elabTermEnsuringType (← `(by first | rfl | (left; rfl) | (right; rfl))) (some normalized)
      else
        elabTermEnsuringType (← `(by first | rfl | decide +kernel)) (some normalized)
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasSorry then throwError "unproved normalized quantity geometry"
    result.mkEqMPR proof
  catch error =>
    saved.restore
    throwError "unproved quantity source geometry: {goal}
{error.toMessageData}"

private def appendBound (facts : Array Expr) (row : Occurrence Label Bindings) (cursor : Expr) :
    TermElabM (Array Expr) := do
  let some [value] := row.row.value | throwError "expected actual singleton quantity payload"
  let rule ← mkAppM ``resolvedBound #[cursor,toExpr value]
  return facts.push (← finishGeometryReceipt rule facts)

-- Authenticate coordinate comparisons without evaluating a dependent cursor.
private theorem distinctFromCoordinates {a b x y : Nat}
    (left : a = x) (right : b = y) (different : x ≠ y) : a ≠ b :=
  fun same => different (left.symm.trans (same.trans right))

private def cursorCoordinate (cursor : Expr) : Expr :=
  mkAppN (Lean.mkConst ``Index.CheckedSparseRows.cursorAt_id) cursor.getAppArgs

private def measuredFromHint (rows : List (Nat × Occurrence Label Bindings × Expr))
    (facts : Array Expr) (hint : MeasuredProofHint) : TermElabM Expr := do
  let (phraseId,opId,measureId,numberId,unitId,amount,unit,operation) := hint
  let (phraseRow,phrase) ← point rows phraseId
  let (_,operator) ← point rows opId
  let (_,measure) ← point rows measureId
  let (numberRow,number) ← point rows numberId
  let (unitRow,unitCursor) ← point rows unitId
  let (opRow,_) ← point rows opId
  let facts ← appendBound facts numberRow number
  let facts ← appendBound facts unitRow unitCursor
  let facts ← appendBound facts opRow operator
  let children ← phraseRow.children.mapM fun id => Prod.snd <$> point rows id
  let cursorType ← inferType phrase
  let parts ← mkListLit cursorType children
  let differentType ← mkAppM ``Ne #[toExpr measureId,toExpr opId]
  let different ← Term.withoutErrToSorry <| elabTermEnsuringType (← `(by decide +kernel)) (some differentType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let distinct ← mkAppM ``distinctFromCoordinates
    #[cursorCoordinate measure,cursorCoordinate operator,← instantiateMVars different]
  let facts := facts.push distinct
  let rule ← mkAppM ``Cursor.measuredBound_fromDirectParts
    #[phrase,operator,measure,number,unitCursor,parts,toExpr amount,toExpr unit,toExpr operation]
  finishGeometryReceipt rule facts (checkedGeometry facts)

-- The measured reader theorem returns the exact bound constructor
-- containing these typed literals. Form every independent band-data
-- premise over just those literals, never over a dependent cursor.
private def checkedBandData (lower upper : MeasuredProofHint) : TermElabM (Array Expr) := do
  let (_,_,_,_,_,loAmount,loUnit,loOp) := lower
  let (_,_,_,_,_,hiAmount,hiUnit,hiOp) := upper
  let loInclusive ← mkEq (toExpr loOp) (toExpr (.ge : Comparison))
  let hiInclusive ← mkEq (toExpr hiOp) (toExpr (.le : Comparison))
  let loStrict ← mkEq (toExpr loOp) (toExpr (.gt : Comparison))
  let hiStrict ← mkEq (toExpr hiOp) (toExpr (.lt : Comparison))
  let sameScale ← mkEq (toExpr loUnit) (toExpr hiUnit)
  let ordered ← mkAppM ``LE.le #[toExpr loAmount,toExpr hiAmount]
  let distinct ← mkAppM ``Ne #[toExpr loAmount,toExpr hiAmount]
  let statements := #[mkApp2 (mkConst ``Or) loInclusive loStrict,
    mkApp2 (mkConst ``Or) hiInclusive hiStrict,sameScale,ordered,
    mkApp2 (mkConst ``Or) distinct (mkApp2 (mkConst ``And) loInclusive hiInclusive)]
  statements.mapM fun proposition => do
    let proposition ← instantiateMVars proposition
    if proposition.hasFVar || proposition.hasMVar then
      throwError "quantity interval data must be closed"
    let proof ← Term.withoutErrToSorry <|
      elabTermEnsuringType (← `(by decide +kernel)) (some proposition)
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasSorry then throwError "unproved quantity interval data"
    return proof

private def boundResult (receipt : Expr) : TermElabM Expr := do
  let type ← inferType receipt
  let result := type.getAppArgs[2]!.headBeta
  unless result.isAppOf ``Except.ok do throwError "original measurement did not return a bound"
  return result.getAppArgs.back!

private def measuredIds (hint : MeasuredProofHint) : List Nat :=
  let (phrase,op,measure,number,unit,_,_,_) := hint
  [phrase,op,measure,number,unit]

-- One actual bounded reader discovery and one exact sparse source batch.
syntax (name := assembleQuantityBand) "assemble_quantity_band "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleQuantityBand] meta unsafe def elabQuantityBand : TermElab :=
  fun stx _expected => do
    match stx with
    | `(assemble_quantity_band $hint, $selected, $index, $same, $target, $coordinate) =>
      let hint ← elabTermEnsuringType hint (toTypeExpr (Option BoundedProofHint))
      let index ← elabTermEnsuringType index
        (mkApp2 (Lean.mkConst ``Index) (toTypeExpr Label) (toTypeExpr Bindings))
      let selected ← elabTerm selected none
      let same ← elabTerm same none
      let target ← elabTerm target none
      let targetExact ← elabTerm coordinate none
      Term.synthesizeSyntheticMVarsNoPostponing
      let hint ← instantiateMVars hint
      let index ← instantiateMVars index
      if hint.hasFVar || hint.hasMVar || index.hasFVar || index.hasMVar then
        throwError "quantity discovery requires a closed actual index and original reader hint"
      let some (nominalId,headId,children,retained,loHint,hiHint,identity) ←
          evalExpr (Option BoundedProofHint) (toTypeExpr (Option BoundedProofHint)) hint |
        throwError "original source bounded reader did not produce a band"
      let ids := (nominalId :: headId :: children ++ retained ++ measuredIds loHint ++ measuredIds hiHint).eraseDups
      let rows ← sourceCursorRoster index (toExpr ids) selected same
      let accept ← elabTerm (← `(fun _ : SourceAtomicMeaning => false)) none
      let facts ← sourceGeometryReceipts index same rows accept
      let low ← measuredFromHint rows facts loHint
      let high ← measuredFromHint rows facts hiHint
      let lower ← boundResult low
      let upper ← boundResult high
      let (nominalRow,nominal) ← point rows nominalId
      let (headRow,head) ← point rows headId
      let start ← sourceFieldReceipt nominal (toExpr nominalRow)
        (← `(fun row : Occurrence Label Bindings => row.start)) (toExpr nominalRow.start)
      let exported := headRow.row.grammar.references.filterMap fun link => match link with
        | .exported name => some name | _ => none
      let terms ← sourceFieldReceipt head (toExpr headRow)
        (← `(fun row : Occurrence Label Bindings => row.row.grammar.references.filterMap
          fun link => match link with | .exported name => some name | _ => none)) (toExpr exported)
      let facts := facts ++ #[cursorCoordinate nominal,start,terms]
      let cursorType ← inferType nominal
      let retainedCursors ← retained.mapM fun id => Prod.snd <$> point rows id
      let parts ← mkListLit cursorType retainedCursors
      let keep ← elabTerm (← `(fun relation : UD.DepRel => relation == .nummod)) none
      let fuel := nominalId - nominalRow.start - 1
      let spineRule ← mkAppM ``Cursor.nominalWithDependents_fromDirectHead
        #[nominal,head,keep,toExpr fuel]
      let spine ← finishGeometryReceipt spineRule facts (checkedGeometry facts)
      let actualSpineType ← inferType spine
      let actualSpine := actualSpineType.getAppArgs[2]!.headBeta.getAppArgs.back!
      let actualParts := actualSpine.getAppArgs.back!
      let spineRule ← mkAppM ``retainedSpine #[nominal,head,actualParts,parts,spine]
      let spine ← finishGeometryReceipt spineRule facts (checkedGeometry facts)
      let (_,loPhrase) ← point rows loHint.1
      let (_,hiPhrase) ← point rows hiHint.1
      let pairRule ← mkAppM ``measuredPair #[parts,loPhrase,hiPhrase,lower,upper,low,high]
      let paired ← finishGeometryReceipt pairRule facts (checkedGeometry facts)
      let some [headBinding] := headRow.row.value | throwError "source band target lacks direct payload"
      let objectRule ← mkAppM ``objectFromResolvedIdentity #[head,toExpr headBinding,toExpr identity]
      let object ← finishGeometryReceipt objectRule facts (checkedGeometry facts)
      let bandRule ← mkAppM ``Cursor.boundedQuantity_exactFromComponents
        #[nominal,head,parts,lower,upper,toExpr identity,spine,paired]
      -- The original two checked measurement results have their literal
      -- fields definitionally. Supply the five closed proofs directly;
      -- the ordinary theorem application checks those exact fields.
      let band := mkAppN bandRule ((← checkedBandData loHint hiHint).push object)
      -- Project the public band rather than returning a private generated
      -- result expression. Compare only the closed numeric anchor.
      let sourceExact := cursorCoordinate nominal
      let anchorType ← instantiateMVars (← inferType targetExact)
      let anchorId := anchorType.getAppArgs[2]!
      if anchorId.hasFVar || anchorId.hasMVar then throwError "quantity anchor must be a closed coordinate"
      let equality ← mkEq (toExpr nominalId) anchorId
      let sameId ← Term.withoutErrToSorry <| elabTermEnsuringType (← `(by decide +kernel)) (some equality)
      Term.synthesizeSyntheticMVarsNoPostponing
      let (_,loOperator,_,loNumber,loUnitNode,loAmount,loUnit,loOp) := loHint
      let (_,hiOperator,_,hiNumber,hiUnitNode,hiAmount,hiUnit,hiOp) := hiHint
      let bandType ← inferType band
      let bandArgs := bandType.getAppArgs[1]!.getAppArgs
      let common := bandArgs.extract 0 (bandArgs.size-1)
      let values := #[toExpr loOp,toExpr hiOp,toExpr loAmount,toExpr hiAmount,toExpr loUnit,toExpr hiUnit]
      let valueProofs ← values.mapM fun value => do
        let proof ← mkEqRefl value
        pure proof
      let geometry := #[toExpr loOperator,toExpr hiOperator,toExpr loNumber,toExpr hiNumber,
        toExpr loUnitNode,toExpr hiUnitNode]
      let geometryProofs ← #[loOperator,hiOperator,loNumber,hiNumber,loUnitNode,hiUnitNode].mapM fun id => do
        let (_,cursor) ← point rows id
        pure (cursorCoordinate cursor)
      return mkAppN (Lean.mkConst ``Cursor.boundedQuantity_projectedFromExact)
        (common ++ #[nominal,target,head,lower,upper,toExpr identity,toExpr nominalId,anchorId,
          sourceExact,targetExact,← instantiateMVars sameId,band] ++ values ++ valueProofs ++
          geometry ++ geometryProofs)

    | _ => throwUnsupportedSyntax

end CnLaw.Syntax.Static
