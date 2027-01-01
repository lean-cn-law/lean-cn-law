import CnLaw.Kernel.Syntax.Tree.Predication
import Lean

/-! Mechanical proof assembly for the original predicate walk. The
actual checked step equalities supply their private source states.
Only ordinary kernel-checked theorem applications are constructed. -/
namespace CnLaw.Syntax.Static
open Lean Lean.Meta Lean.Elab Term

private structure WalkStepProof where
  common : Array Expr
  state : Expr
  next : Expr
  finished : Bool
  proof : Expr

-- Obtain the private step reader from the checked public theorem's own
-- last premise. The assembler cannot accept an unrelated function with
-- the same outer Except/Sum shape (even for a one-step sequence).
private def originalWalkReader : TermElabM (Name × Nat) := do
  let rule ← getConstInfo ``predicateWalk_fromDone
  forallTelescope rule.type fun binders _ => do
    let some premise := binders.back? |
      throwError "predicate walk rule has no step premise"
    let equation ← inferType premise
    unless equation.isAppOfArity ``Eq 3 do
      throwError "predicate walk rule has no step equality"
    let some left := equation.getAppArgs[1]? |
      throwError "predicate walk rule has no step reader"
    let some reader := left.getAppFn.constName? |
      throwError "predicate walk rule has no constant step reader"
    return (reader,left.getAppArgs.size)

-- Read the state terms from their proof types, never reduce a concrete
-- source registry or manufacture a private predicate-walk constructor.
private def readWalkStep (expected : Name × Nat) (proof : Expr) : TermElabM WalkStepProof := do
  let type ← instantiateMVars (← inferType proof)
  unless type.isAppOfArity ``Eq 3 do
    throwError "expected a checked predicate-walk step equality"
  let sides := type.getAppArgs
  let left := sides[1]!
  let right := sides[2]!
  let some reader := left.getAppFn.constName? |
    throwError "expected the original predicate step reader"
  let args := left.getAppArgs
  if reader != expected.1 || args.size != expected.2 then
    throwError "expected the original predicate step reader"
  if args.isEmpty || !(right.isAppOf ``Except.ok) then
    throwError "expected a successful original predicate step"
  let transition := right.getAppArgs.back!
  unless transition.isAppOf ``Sum.inl || transition.isAppOf ``Sum.inr do
    throwError "expected a continuing or completed predicate step"
  return ⟨args.extract 0 (args.size-1),args.back!,
    transition.getAppArgs.back!,transition.isAppOf ``Sum.inr,proof⟩

-- Only the receipt's context and connecting state need comparing.
-- Most are identical expressions; do not normalize the concrete registry.
private def sameSourceTerm (a b : Expr) : TermElabM Bool := do
  if a == b then return true
  withReducible (isDefEq a b)

private def validatePrefix (steps : List WalkStepProof) (last : WalkStepProof) :
    TermElabM Unit := do
  let mut current := last
  for step in steps do
    if step.finished then
      throwError "predicate walk has an earlier completed step"
    unless step.common.size == current.common.size do
      throwError "predicate walk has a different source context"
    for (a,b) in step.common.zip current.common do
      unless ← sameSourceTerm a b do
        throwError "predicate walk has a different source context"
    unless ← sameSourceTerm step.next current.state do
      throwError "predicate walk has disconnected source states"
    current := step

-- Construct the continuing premise from the original terminal premise's
-- actual Eq, reader, Except and Sum types. The recipient state is an
-- abstract local variable, not an unfolded source-specific value.
private def continuingPremise (terminal : Expr) (common : Array Expr)
    (state next : Expr) : TermElabM Expr := do
  let sides := terminal.getAppArgs
  let some eqType := sides[0]? | throwError "missing step equality type"
  let some oldLeft := sides[1]? | throwError "missing step reader"
  let some oldRight := sides[2]? | throwError "missing step result"
  let some oldSum := oldRight.getAppArgs.back? | throwError "missing step transition"
  let .const _ levels := oldSum.getAppFn | throwError "missing transition constructor"
  let sumArgs := oldSum.getAppArgs
  let transition := mkAppN (mkConst ``Sum.inl levels)
    ((sumArgs.extract 0 (sumArgs.size-1)).push next)
  let rightArgs := oldRight.getAppArgs
  let right := mkAppN oldRight.getAppFn
    ((rightArgs.extract 0 (rightArgs.size-1)).push transition)
  let left := mkAppN oldLeft.getAppFn (common.push state)
  return mkAppN terminal.getAppFn #[eqType,left,right]

-- Assemble once in the original rule's abstract source context. This
-- validates every theorem application without checking a giant concrete
-- dependent state repeatedly. The returned lambda is applied to the
-- original, already checked receipts, and Lean checks that application.
private def abstractPrefix (common : Array Expr) (terminal stateType result : Expr) :
    List WalkStepProof → Expr → Expr → Expr → Array Expr → Array Expr → TermElabM Expr
  | [], _, _, proof, binders, actuals => do
    let abstracted ← mkLambdaFVars binders proof
    Meta.check abstracted
    return mkAppN abstracted actuals
  | step :: rest, next, remaining, proof, binders, actuals =>
    withLocalDeclD `walkState stateType fun state => do
      let equation ← continuingPremise terminal common state next
      withLocalDeclD `walkStep equation fun receipt => do
        let walkProof := mkAppN (mkConst ``predicateWalk_fromNext)
          (common ++ #[remaining,state,next,result,receipt,proof])
        abstractPrefix common terminal stateType result rest state
          (mkApp (mkConst ``Nat.succ) remaining) walkProof
          (binders ++ #[state,receipt]) (actuals ++ #[step.state,step.proof])

private def assembleChecked (spare : Expr) (last : WalkStepProof)
    (prior : List WalkStepProof) : TermElabM Expr := do
  validatePrefix prior last
  let rule ← getConstInfo ``predicateWalk_fromDone
  forallTelescope rule.type fun binders _ => do
    let n := last.common.size
    unless binders.size == n + 4 do throwError "unexpected predicate walk rule signature"
    let common := binders.extract 0 n
    let some fuel := binders[n]? | throwError "missing terminal fuel"
    let some state := binders[n+1]? | throwError "missing terminal state"
    let some result := binders[n+2]? | throwError "missing terminal result"
    let some receipt := binders[n+3]? | throwError "missing terminal receipt"
    let equation ← inferType receipt
    let stateType ← inferType state
    let proof := mkAppN (mkConst ``predicateWalk_fromDone) binders
    abstractPrefix common equation stateType result prior state
      (mkApp (mkConst ``Nat.succ) fuel) proof binders
      (last.common ++ #[spare,last.state,last.next,last.proof])

/-- Assemble an arbitrary nonempty sequence of actual successful step
proofs in source-walk order. The last must finish; every prior step must
continue. The result is checked by Lean using the original walk proof
rules. The term uses the supplied spare fuel after the final step. -/
elab "assemble_predicate_walk " fuel:term ", " "[" steps:term,* "]" : term => do
  let spare ← elabTerm fuel (some (mkConst ``Nat))
  let expected ← originalWalkReader
  let checked ← steps.getElems.mapM fun stx => do
    let proof ← elabTerm stx none
    readWalkStep expected proof
  if checked.isEmpty then throwError "predicate walk proof requires at least one step"
  let some last := checked.back? | throwError "predicate walk proof requires a final step"
  unless last.finished do throwError "the final predicate step has not completed"
  assembleChecked spare last (checked.toList.reverse.drop 1)

end CnLaw.Syntax.Static
