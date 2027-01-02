import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Proof.SourceEvidence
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
  let right := sides[2]!.headBeta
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


-- Generic proof premises are solved only from already checked local
-- source facts, propositional constructors, or reflexivity. The actual
-- compiled discovery can choose a theorem schema but cannot prove it.
private partial def expandGeometryFact (proof : Expr) : TermElabM (Array Expr) := do
  let type ← instantiateMVars (← inferType proof)
  if type.isAppOfArity ``And 2 then
    let left ← mkAppM ``And.left #[proof]
    let right ← mkAppM ``And.right #[proof]
    return #[proof] ++ (← expandGeometryFact left) ++ (← expandGeometryFact right)
  return #[proof]

private def similarPremise (a b : Expr) : Bool :=
  if a.isAppOfArity ``Eq 3 && b.isAppOfArity ``Eq 3 then
    match a.getAppArgs[1]!.getAppFn,b.getAppArgs[1]!.getAppFn with
    | .const x _,.const y _ => x == y
    | .proj x i _,.proj y j _ => x == y && i == j
    | _,_ => true
  else a.getAppFn == b.getAppFn


-- Normalize only structural list constructors and local aliases.
-- The proof carries the equality transport; no selected record, tree,
-- source model, or semantic reader is unfolded by a simp theorem.
private def structuralListReceipt (term : Expr) : TermElabM Simp.Result := do
  let rules ← ({} : SimpTheorems).addConst ``List.map_cons
  let rules ← rules.addConst ``List.map_nil
  let context ← Simp.mkContext
    (config := { zetaDelta := true, proj := false, iota := false })
    (simpTheorems := #[rules])
  return (← Meta.simp term context).1

private def matchStructuralReceipt (goal type proof : Expr) : TermElabM (Option Expr) := do
  let left ← structuralListReceipt type
  let right ← structuralListReceipt goal
  if left.expr == right.expr || (← withReducible (isDefEq left.expr right.expr)) then
    let checked ← left.mkEqMP proof
    return some (← right.mkEqMPR checked)
  return none

-- The same selected coordinate may be hydrated by a different checked
-- row proof. Transport the original singleton role-reader receipt
-- through Cursor.eq_of_id rather than reducing the selected index.
private def singletonRoleCursor (equation : Expr) : Option Expr := do
  unless equation.isAppOfArity ``Eq 3 do none
  let read := equation.getAppArgs[1]!
  unless read.isAppOf ``Cursor.roleMeaningsIn do none
  let args := read.getAppArgs
  let cursors ← args[args.size-3]?
  unless cursors.isAppOfArity ``List.cons 3 do none
  let parts := cursors.getAppArgs
  unless parts[2]!.isAppOfArity ``List.nil 1 do none
  return parts[1]!

private def transportSelectedReceipt (type proof actual identity : Expr) : TermElabM Expr := do
  let cursorType ← inferType actual
  let changed ← withLocalDeclD `selectedSourceCursor cursorType fun cursor => do
    let replaced := type.replace fun term => if term == actual then some cursor else none
    let motive ← mkLambdaFVars #[cursor] replaced
    mkAppM ``congrArg #[motive,identity]
  Meta.mkEqMP changed proof

private def matchSelectedRoleReceipt (goal type proof : Expr) : TermElabM (Option Expr) := do
  let some actual := singletonRoleCursor type | return none
  let some requested := singletonRoleCursor goal | return none
  let requestedId ← mkAppM ``Cursor.id #[requested]
  let identity ← mkAppM ``Cursor.eq_of_id #[actual,requested,← mkEqRefl requestedId]
  let checked ← transportSelectedReceipt type proof actual identity
  let inferred ← inferType checked
  matchStructuralReceipt goal inferred checked

private def exactGeometryFact (goal : Expr) (facts : Array Expr) : TermElabM (Option Expr) := do
  let goal ← instantiateMVars goal
  for proof in facts do
    let type ← instantiateMVars (← inferType proof)
    if type == goal then return some proof
  for proof in facts do
    let type ← instantiateMVars (← inferType proof)
    if similarPremise type goal then
      let saved ← Term.saveState
      let matched ← try withReducible (isDefEq type goal) catch _ => pure false
      if matched then return some proof
      saved.restore
      let saved ← Term.saveState
      let normalized ← try matchStructuralReceipt goal type proof catch _ => pure none
      if let some checked := normalized then return some checked
      saved.restore
      let saved ← Term.saveState
      let transported ← try matchSelectedRoleReceipt goal type proof catch _ => pure none
      if let some checked := transported then return some checked
      saved.restore
  return none

private theorem discoveryBoolImpossible (value : Bool)
    (absent : value = false) (present : value = true) : False := by
  rw [absent] at present
  cases present

private partial def solveGeometryPremise (goal : Expr) (facts : Array Expr) : TermElabM Expr := do
  let goal ← instantiateMVars goal
  if let some proof ← exactGeometryFact goal facts then return proof
  if goal.isAppOfArity ``Or 2 then
    let sides := goal.getAppArgs
    let saved ← Term.saveState
    try
      let left ← solveGeometryPremise sides[0]! facts
      return mkAppN (mkConst ``Or.inl) #[sides[0]!,sides[1]!,left]
    catch _ =>
      saved.restore
      let right ← solveGeometryPremise sides[1]! facts
      return mkAppN (mkConst ``Or.inr) #[sides[0]!,sides[1]!,right]
  if let .forallE name domain body info := goal then
    return ← withLocalDecl name info domain fun hypothesis => do
      let inner := body.instantiate1 hypothesis
      let saved ← Term.saveState
      let proof ← try solveGeometryPremise inner (facts.push hypothesis) catch _ => do
        saved.restore
        -- A checked absent local modality makes a fresh-modal premise
        -- vacuous. This uses only the exact same cursor's Bool equality.
        unless domain.isAppOfArity ``Eq 3 do throwError "unproved geometric implication"
        let sides := domain.getAppArgs
        unless sides[0]! == Lean.mkConst ``Bool && sides[2]! == Lean.mkConst ``Bool.true do
          throwError "unproved geometric implication"
        let absentGoal ← mkEq sides[1]! (mkConst ``Bool.false)
        let some absent ← exactGeometryFact absentGoal facts |
          throwError "unproved fresh-modal premise"
        let impossible ← mkAppM ``discoveryBoolImpossible #[sides[1]!,absent,hypothesis]
        pure (mkAppN (mkConst ``False.elim [Level.zero]) #[inner,impossible])
      mkLambdaFVars #[hypothesis] proof
  if goal.isAppOfArity ``Eq 3 then
    let sides := goal.getAppArgs
    if ← withReducible (isDefEq sides[1]! sides[2]!) then
      return ← mkEqRefl sides[1]!
  throwError "no original checked source fact proves {goal}"

-- All remaining proof premises of the original branch theorem are
-- discharged by its actual source facts. A non-Proposition parameter
-- (the original role-reader return values) is inferred from its exact
-- equality premise, never filled with a default.
partial def finishGeometryReceipt (term : Expr) (facts : Array Expr)
    (extra : Expr → TermElabM Expr := fun goal => throwError "unproved checked source premise {goal}") :
    TermElabM Expr := do
  let type ← instantiateMVars (← inferType term)
  if let .forallE _ domain _ _ := type then
    let arg ← if ← Meta.isProp domain then do
      let saved ← Term.saveState
      try solveGeometryPremise domain facts catch _ =>
        saved.restore
        extra domain
      else mkFreshExprMVar domain
    return ← finishGeometryReceipt (mkApp term arg) facts extra
  let complete ← instantiateMVars term
  if complete.hasMVar then throwError "predicate step has an unproved geometry/data premise"
  return complete

private theorem discoveredModalTrue {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (cursor : Cursor s) (previous : Option (Cursor s))
    (actual : cursor.annotatedModal = true) :
    (if cursor.annotatedModal then some cursor else previous) = some cursor := by simp [actual]

private theorem discoveredModalFalse {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (cursor : Cursor s) (previous : Option (Cursor s))
    (actual : cursor.annotatedModal = false) :
    (if cursor.annotatedModal then some cursor else previous) = previous := by simp [actual]

-- Normalize only the checked modal result field. The equality is
-- transported by congruence through the original private state and
-- success constructors, not by re-running or inventing the source state.
private def normalizeDiscoveredModal (expected : Name × Nat) (step : WalkStepProof)
    (current previous : Expr) (facts : Array Expr) : TermElabM WalkStepProof := do
  let annotation ← mkAppM ``Cursor.annotatedModal #[current]
  let presentType ← mkEq annotation (mkConst ``Bool.true)
  let absentType ← mkEq annotation (mkConst ``Bool.false)
  let update ← if let some present ← exactGeometryFact presentType facts then
      mkAppM ``discoveredModalTrue #[current,previous,present]
    else if let some absent ← exactGeometryFact absentType facts then
      mkAppM ``discoveredModalFalse #[current,previous,absent]
    else throwError "missing checked local modality"
  let equation ← inferType step.proof
  let rhs := equation.getAppArgs[2]!.headBeta
  let transition := rhs.getAppArgs.back!
  let state := transition.getAppArgs.back!
  let fields := state.getAppArgs
  unless fields.size ≥ 7 do throwError "unexpected predicate continuation constructor"
  let i := fields.size-4
  let some modal := fields[i]? | throwError "missing predicate continuation modality"
  let modalType ← inferType modal
  let congress ← withLocalDeclD `checkedModal modalType fun value => do
    let rebuiltState := mkAppN state.getAppFn (fields.set! i value)
    let transitionArgs := transition.getAppArgs
    let rebuiltTransition := mkAppN transition.getAppFn
      ((transitionArgs.extract 0 (transitionArgs.size-1)).push rebuiltState)
    let resultArgs := rhs.getAppArgs
    let rebuilt := mkAppN rhs.getAppFn
      ((resultArgs.extract 0 (resultArgs.size-1)).push rebuiltTransition)
    let motive ← mkLambdaFVars #[value] rebuilt
    mkAppM ``congrArg #[motive,update]
  let proof ← mkAppM ``Eq.trans #[step.proof,congress]
  readWalkStep expected proof

private def actualStateFields (previous : WalkStepProof) : TermElabM (Array Expr) := do
  let state := previous.next.headBeta
  let fields := state.getAppArgs
  unless fields.size ≥ 7 do throwError "unexpected private predicate walk state"
  return fields.extract (fields.size-7) fields.size

private def cursorForDiscovery (points : List (Nat × Expr)) (id : Nat) : TermElabM Expr := do
  let some found := points.find? (fun point => point.1 == id) |
    throwError "discovered occurrence {id} has no supplied checked source cursor"
  return found.2

-- This generator only selects original proved branch schemas. Every
-- cursor, state and branch premise comes from the real source and the
-- preceding checked receipt. Unsupported shapes fail explicitly.
private def generateWalkReceipts (verb : Expr) (route : List (Nat × Nat × List Nat × Bool))
    (points : List (Nat × Expr)) (facts : Array Expr) (strictCondition : Bool := false) :
    TermElabM (Array WalkStepProof) := do
  let expected ← originalWalkReader
  let cursorType ← inferType verb
  let emptyOption ← mkAppOptM ``Option.none #[some cursorType]
  let emptyList ← mkAppOptM ``List.nil #[some cursorType]
  let mut steps : Array WalkStepProof := #[]
  for (currentId,parentId,children,finished) in route do
    let current ← cursorForDiscovery points currentId
    let parent ← cursorForDiscovery points parentId
    let previous := steps.back?
    let fields ← match previous with
      | none => pure #[verb,emptyOption,emptyOption,emptyOption,emptyList,emptyList,emptyList]
      | some step => actualStateFields step
    unless ← sameSourceTerm current fields[0]! do
      throwError "discovered step is disconnected from the checked prior source state"
    let stateArgs := fields.extract 1 7
    let step ← if strictCondition then
      match children,finished with
      | [left,connector,right],false =>
        unless previous.isNone && (left == currentId || right == currentId) do
          throwError "unsupported strict condition coordination at source {currentId}"
        let l ← cursorForDiscovery points left
        let c ← cursorForDiscovery points connector
        let r ← cursorForDiscovery points right
        let rule ← mkAppM ``predicateWalkStep_conditionChoice #[verb,parent,l,c,r]
        readWalkStep expected (← finishGeometryReceipt rule facts)
      | [actor,head],true =>
        unless head == currentId do
          throwError "unsupported strict condition terminal at source {currentId}"
        let subject ← cursorForDiscovery points actor
        let rule ← mkAppM ``predicateWalkStep_conditionSubjectClause #[verb,current,parent,subject]
        readWalkStep expected (← finishGeometryReceipt rule facts)
      | _,_ => throwError "unsupported strict condition proof schema at source {currentId}"
    else match children,finished with
      | [marker,head,target],false =>
        if previous.isNone && head == currentId then do
          let marker ← cursorForDiscovery points marker
          let target ← cursorForDiscovery points target
          let rule ← mkAppM ``predicateWalkStep_initialObjectAndAdverb #[verb,parent,marker,target]
          readWalkStep expected (← finishGeometryReceipt rule facts)
        else if target == currentId then do
          let left ← cursorForDiscovery points marker
          let punctuation ← cursorForDiscovery points head
          let rule ← mkAppM ``predicateWalkStep_rightProjection
            (#[verb,left,punctuation,current,parent] ++ stateArgs)
          let step ← readWalkStep expected (← finishGeometryReceipt rule facts)
          normalizeDiscoveredModal expected step current fields[3]! facts
        else throwError "unsupported discovered three-part predicate projection"
      | [head,punct],true =>
        unless head == currentId do throwError "unsupported discovered terminal predicate projection"
        let punctuation ← cursorForDiscovery points punct
        let rule ← mkAppM ``predicateWalkStep_subjectlessSentence
          (#[verb,current,parent,punctuation] ++ stateArgs)
        readWalkStep expected (← finishGeometryReceipt rule facts)
      | _,_ => throwError "unsupported discovered predicate proof schema at source {currentId}"
    steps := steps.push step
  return steps

-- Proof-only entry. The trace and coordinate roster are closed hints
-- obtained from the actual reader. Every emitted receipt is still an
-- application of the original theorem with checked source facts.
syntax (name := assembleDiscoveredWalkTerm) "assemble_discovered_walk "
  term:max ", " term:max ", " term:max ", " term:max ", "
  "[" term,* "]" ", " term:max ", " "[" term,* "]" : term
@[term_elab assembleDiscoveredWalkTerm] meta unsafe def elabAssembleDiscoveredWalk : TermElab :=
  fun stx _expected => do
    match stx with
    | `(assemble_discovered_walk $route, $fuel, $verb, $ids, [$cursors,*], $coordinates, [$facts,*]) =>
      let routeExpr ← instantiateMVars (← elabTermEnsuringType route
        (toTypeExpr (Option (List (Nat × Nat × List Nat × Bool)))))
      let idsExpr ← elabTermEnsuringType ids (toTypeExpr (List Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let routeExpr ← instantiateMVars routeExpr
      let idsExpr ← instantiateMVars idsExpr
      if routeExpr.hasFVar || idsExpr.hasFVar || routeExpr.hasMVar || idsExpr.hasMVar then
        throwError "actual predicate discovery and coordinates must be closed hints"
      let some actual ← evalExpr (Option (List (Nat × Nat × List Nat × Bool)))
        (toTypeExpr (Option (List (Nat × Nat × List Nat × Bool)))) routeExpr |
          throwError "original predicate reader did not discover a successful walk"
      let actualIds ← evalExpr (List Nat) (toTypeExpr (List Nat)) idsExpr
      let selected ← cursors.getElems.mapM fun cursor => elabTerm cursor none
      unless actualIds.length == selected.size && decide actualIds.Nodup do
        throwError "invalid predicate discovery coordinate roster"
      let verbExpr ← elabTerm verb none
      let cursorType ← inferType verbExpr
      let roster ← mkListLit cursorType selected.toList
      let projection ← withLocalDeclD `sourceCursor cursorType fun cursor => do
        mkLambdaFVars #[cursor] (← mkAppM ``Cursor.id #[cursor])
      let projected ← mkAppM ``List.map #[projection,roster]
      let coordinateType ← mkEq projected idsExpr
      let coordinateProof ← elabTermEnsuringType coordinates (some coordinateType)
      let mut evidence : Array Expr := #[]
      for fact in facts.getElems do
        evidence := evidence ++ (← expandGeometryFact (← elabTerm fact none))
      let spare ← elabTerm fuel (some (mkConst ``Nat))
      let steps ← generateWalkReceipts verbExpr actual (actualIds.zip selected.toList) evidence
      let some last := steps.back? | throwError "original predicate discovery returned no steps"
      unless last.finished do throwError "original predicate discovery did not finish"
      let assembled ← assembleChecked spare last (steps.toList.reverse.drop 1)
      -- Retain the exact coordinate equality as an ordinary checked proof
      -- argument even though the final theorem needs only the source steps.
      -- A wrong coordinate/cursor association cannot pass by being unused.
      let guarded ← withLocalDeclD `coordinates coordinateType fun checked =>
        mkLambdaFVars #[checked] assembled (usedOnly := false)
      return mkApp guarded coordinateProof
    | _ => throwUnsupportedSyntax


-- Proof-only assembly from the actual selected source index. The
-- discovery coordinates themselves supply the sparse roster; authors
-- do not write a node list, branch list, or local field/role proofs.
syntax (name := assembleSourceWalkTerm) "assemble_source_walk "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleSourceWalkTerm] meta unsafe def elabAssembleSourceWalk : TermElab :=
  fun stx _expected => do
    match stx with
    | `(assemble_source_walk $route, $fuel, $selected, $index, $same) =>
      let routeExpr ← elabTermEnsuringType route
        (toTypeExpr (Option (List (Nat × Nat × List Nat × Bool))))
      let indexExpr ← elabTermEnsuringType index
        (mkApp2 (Lean.mkConst ``Index) (toTypeExpr Label) (toTypeExpr Bindings))
      let source ← elabTerm selected none
      let identity ← elabTerm same none
      Term.synthesizeSyntheticMVarsNoPostponing
      let routeExpr ← instantiateMVars routeExpr
      let indexExpr ← instantiateMVars indexExpr
      if routeExpr.hasFVar || routeExpr.hasMVar || indexExpr.hasFVar || indexExpr.hasMVar then
        throwError "source proof discovery requires a closed actual trace and index"
      let some actual ← evalExpr (Option (List (Nat × Nat × List Nat × Bool)))
        (toTypeExpr (Option (List (Nat × Nat × List Nat × Bool)))) routeExpr |
        throwError "original predicate reader did not discover a successful walk"
      let some first := actual.head? | throwError "original predicate reader discovered no step"
      let ids := (actual.flatMap fun (current,parent,children,_) =>
        current :: parent :: children).eraseDups
      let rows ← sourceCursorRoster indexExpr (toExpr ids) source identity
      let points := rows.map fun (id,_,cursor) => (id,cursor)
      let verb ← cursorForDiscovery points first.1
      let accept ← elabTerm (← `(fun meaning : SourceAtomicMeaning =>
        meaning.isPredicateMarker || meaning.isLinguisticModal)) none
      let mut facts ← sourceGeometryReceipts indexExpr identity rows accept
      -- Existing terminal scope theorem only gives an empty inherited
      -- scope when the selected root really has no parent. No default.
      for (_,_,cursor) in rows do
        let parent ← mkAppM ``Cursor.parent? #[cursor]
        let cursorType ← inferType cursor
        let noneCursor ← mkAppOptM ``Option.none #[some cursorType]
        let absent ← mkEq parent noneCursor
        if let some checked ← exactGeometryFact absent facts then
          let attachment ← mkAppM ``AttachmentChoice #[source]
          let noneAttachment ← mkAppOptM ``Option.none #[some attachment]
          let inherited ← mkAppM ``Cursor.inheritedDistributiveClauseScopes_noParent
            #[cursor,verb,noneAttachment,checked]
          facts := facts.push inherited
      let spare ← elabTerm fuel (some (Lean.mkConst ``Nat))
      let steps ← generateWalkReceipts verb actual points facts
      let some last := steps.back? | throwError "original predicate discovery returned no steps"
      unless last.finished do throwError "original predicate discovery did not finish"
      assembleChecked spare last (steps.toList.reverse.drop 1)
    | _ => throwUnsupportedSyntax


-- All source-fact clients use this one exact roster and reader receipt
-- inventory, whether their source cursor is locally hydrated or a
-- previously authenticated named hit.
private meta unsafe def sourceFactInventory (index ids selected same accept : Syntax) :
    TermElabM (List (Nat × Occurrence Label Bindings × Expr) × Array Expr) := do
  let indexExpr ← elabTermEnsuringType index
    (mkApp2 (Lean.mkConst ``Index) (toTypeExpr Label) (toTypeExpr Bindings))
  let idsExpr ← elabTermEnsuringType ids (toTypeExpr (List Nat))
  let source ← elabTerm selected none
  let identity ← elabTerm same none
  let roleFilter ← elabTermEnsuringType accept (some (← elabType (← `(SourceAtomicMeaning → Bool))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let indexExpr ← instantiateMVars indexExpr
  let idsExpr ← instantiateMVars idsExpr
  let rows ← sourceCursorRoster indexExpr idsExpr source identity
  let facts ← sourceGeometryReceipts indexExpr identity rows roleFilter
  return (rows,facts)

syntax (name := assembleSourceFactTerm) "assemble_source_fact "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleSourceFactTerm] meta unsafe def elabAssembleSourceFact : TermElab :=
  fun stx expected => do
    match stx with
    | `(assemble_source_fact $index, $ids, $selected, $same, $accept) =>
      let some goal := expected | throwError "source fact requires an explicit checked proposition"
      let (_,facts) ← sourceFactInventory index ids selected same accept
      solveGeometryPremise goal facts
    | _ => throwUnsupportedSyntax

-- Multiple strict condition walks reuse one actual sparse source roster.
-- The compiled parent hint only determines which additional exact rows
-- the original inherited-scope proof needs; it never supplies a proof.
private structure ConditionHostHint where
  clause : Nat
  host : Nat
  row : Occurrence Label Bindings

private meta unsafe def conditionHostHint (index : Expr) (clause : Nat) :
    TermElabM ConditionHostHint := do
  let column ← mkAppM ``Index.parents #[index]
  let query ← mkAppM ``ParentColumn.at? #[column,toExpr clause]
  let some host ← evalExpr (Option Nat) (toTypeExpr (Option Nat)) query |
    throwError "strict condition clause has no checked parent hint"
  let rowQuery ← mkAppM ``Index.sparseRowsAt #[index,toExpr [host]]
  let some [row] ← evalExpr (Option (List (Occurrence Label Bindings)))
      (toTypeExpr (Option (List (Occurrence Label Bindings)))) rowQuery |
    throwError "strict condition host has no actual source row"
  return ⟨clause,host,row⟩

private def strictInheritedReceipt (verb : Expr) (hint : ConditionHostHint)
    (points : List (Nat × Expr)) (facts : Array Expr) : TermElabM Expr := do
  let clause ← cursorForDiscovery points hint.clause
  let host ← cursorForDiscovery points hint.host
  if hint.row.row.grammar.category == .lex .VERB then
    finishGeometryReceipt (← mkAppM ``Cursor.inheritedDistributiveClauseScopes_verbalParent
      #[clause,verb,host]) facts
  else
    let [a,b,c] := hint.row.children |
      throwError "unsupported enclosing strict condition roster"
    let left ← cursorForDiscovery points a
    let middle ← cursorForDiscovery points b
    let right ← cursorForDiscovery points c
    finishGeometryReceipt (← mkAppM ``Cursor.inheritedDistributiveClauseScopes_threePlain
      #[clause,verb,host,left,middle,right]) facts

/-- Assemble exact strict condition actors using the same original checked
walk rules, existing source facts and one shared sparse row certificate.
Every unsupported path, missing subject or modal/controller fails closed. -/
syntax (name := assembleConditionActorsTerm) "assemble_condition_actors "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleConditionActorsTerm] meta unsafe def elabAssembleConditionActors : TermElab :=
  fun stx _expected => do
    match stx with
    | `(assemble_condition_actors $routes, $selected, $index, $same, $size, $sizeExact) =>
      let routeExpr ← elabTermEnsuringType routes
        (toTypeExpr (List (List (Nat × Nat × List Nat × Bool))))
      let indexExpr ← elabTermEnsuringType index
        (mkApp2 (Lean.mkConst ``Index) (toTypeExpr Label) (toTypeExpr Bindings))
      let source ← elabTerm selected none
      let identity ← elabTerm same none
      let sizeExpr ← elabTermEnsuringType size (toTypeExpr Nat)
      let checkedSize ← elabTerm sizeExact none
      Term.synthesizeSyntheticMVarsNoPostponing
      let routeExpr ← instantiateMVars routeExpr
      let indexExpr ← instantiateMVars indexExpr
      let sizeExpr ← instantiateMVars sizeExpr
      if routeExpr.hasFVar || routeExpr.hasMVar || indexExpr.hasFVar || indexExpr.hasMVar ||
          sizeExpr.hasFVar || sizeExpr.hasMVar then
        throwError "condition proof requires closed actual source hints"
      let actual ← evalExpr (List (List (Nat × Nat × List Nat × Bool)))
        (toTypeExpr (List (List (Nat × Nat × List Nat × Bool)))) routeExpr
      let nodeCount ← evalExpr Nat (toTypeExpr Nat) sizeExpr
      if actual.isEmpty then throwError "condition proof roster is empty"
      let mut hosts : Array ConditionHostHint := #[]
      for route in actual do
        let some last := route.getLast? | throwError "strict condition route is empty"
        unless last.2.2.2 do throwError "strict condition route does not finish"
        hosts := hosts.push (← conditionHostHint indexExpr last.2.1)
      let ids := (actual.flatMap fun route => route.flatMap fun (current,parent,children,_) =>
        current :: parent :: children) ++
        hosts.toList.flatMap (fun hint => hint.host :: hint.row.children)
      let rows ← sourceCursorRoster indexExpr (toExpr ids.eraseDups) source identity
      let points := rows.map fun (id,_,cursor) => (id,cursor)
      let accept ← elabTerm (← `(fun meaning : SourceAtomicMeaning =>
        meaning.isPredicateMarker || meaning.isLinguisticModal)) none
      let facts ← sourceGeometryReceipts indexExpr identity rows accept
      let mut receipts : Array Expr := #[]
      for (route,hint) in actual.zip hosts.toList do
        let some first := route.head? | throwError "strict condition route is empty"
        let verb ← cursorForDiscovery points first.1
        let inherited ← strictInheritedReceipt verb hint points facts
        let steps ← generateWalkReceipts verb route points (facts.push inherited) true
        let some last := steps.back? | throwError "strict condition walk has no result"
        unless last.finished do throwError "strict condition walk does not finish"
        let fuel := nodeCount - first.1
        if route.length > fuel then throwError "strict condition source walk exhausted fuel"
        let walked ← assembleChecked (toExpr (fuel - route.length)) last (steps.toList.reverse.drop 1)
        let equation ← inferType walked
        let left := equation.getAppArgs[1]!
        let result := equation.getAppArgs[2]!.headBeta.getAppArgs.back!.headBeta
        let fields := result.getAppArgs
        unless fields.size ≥ 7 do throwError "unexpected strict condition result"
        let fields := fields.extract (fields.size-7) fields.size
        unless fields[0]!.headBeta.isAppOf ``Option.some &&
            fields[2]!.headBeta.isAppOf ``Option.none &&
            fields[4]!.headBeta.isAppOf ``Option.none do
          throwError "strict condition lacks its own actor or retains a modal/controller"
        let actor := fields[0]!.headBeta.getAppArgs.back!
        let leaf ← finishGeometryReceipt (← mkAppM ``Cursor.predicativeLeaf_fromVerb #[verb]) facts
        let proof ← mkAppM ``Cursor.checkedConditionActorFromWalk
          #[verb,result,actor,left.getAppArgs[left.getAppArgs.size-2]!,sizeExpr,checkedSize,
            ← mkEqRefl (toExpr fuel),leaf,walked,← mkEqRefl fields[2]!,
            ← mkEqRefl fields[4]!,← mkEqRefl fields[0]!]
        receipts := receipts.push proof
      let some first := receipts[0]? | throwError "strict condition proof roster is empty"
      mkListLit (← inferType first) receipts.toList
    | _ => throwUnsupportedSyntax

private theorem closedCoordinateTransport (source raw anchor target : Nat)
    (located : source = raw) (actual : raw = anchor) (requested : target = anchor) :
    source = target := located.trans (actual.trans requested.symm)

private def sourceLiteralCoordinate (source : Expr) : TermElabM Expr := do
  let source := source.headBeta
  unless source.isAppOf ``Index.CheckedSparseRows.cursorAt do
    throwError "expected an actual checked sparse-roster cursor"
  let args := source.getAppArgs
  unless args.size ≥ 5 do throwError "unexpected sparse cursor hydration"
  return args[args.size-4]!


-- One ordinary theorem transports a proposition between source cursors
-- at the same checked coordinate. Its proof is checked abstractly.
private theorem transportCheckedCursorFact {E Value : Type}
    {db : Archive E Label Value} {key : ProvisionId} {s : Selected db key}
    (source target : Cursor s) (coordinate : source.id = target.id)
    (predicate : Cursor s → Prop) (checked : predicate source) : predicate target :=
  (source.eq_of_id target coordinate) ▸ checked

-- A plain, directly resolved verb supplies the same ordinary predicate
-- occurrence proof. The model payload, no-export condition and original
-- source leaf proof are all independently required.
private theorem directPredicateReceipt {E : Type} [DecidableEq E] {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (cursor : Cursor s)
    (value : SourcePayloadBinding) (id : CnLaw.Objects.ObjectId)
    (references : List Link) (referencesExact : cursor.node.row.grammar.references = references)
    (noTerms : (references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) = [])
    (plain : value.meaning = none) (identity : value.identity = some id)
    (referent : value.referent = none)
    (category : cursor.node.row.grammar.category = .lex .VERB)
    (terminal : cursor.node.children = [])
    (resolved : cursor.semanticPayloads = .ok [value]) :
    cursor.predicateOccurrence = .ok ⟨cursor.id,some id⟩ := by
  have terms : (cursor.node.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) = [] := by
    rw [referencesExact]
    exact noTerms
  have leaf : cursor.predicativeLeaf = true := by simp [Cursor.predicativeLeaf,category,terminal]
  have bearing : (value.identity.isSome || value.referent.isSome) = true := by simp [identity]
  have reference : payloadReference value = .ok (.object id) := by
    simp [payloadReference,identity,referent] <;> rfl
  exact cursor.predicateOccurrence_fromAction id leaf
    (cursor.actionIdentity_fromPayload value id terms resolved plain bearing reference)

private def directPredicateFact (row : Occurrence Label Bindings) (source : Expr)
    (facts : Array Expr) : TermElabM Expr := do
  let some [value] := row.row.value | throwError "no direct predicate source payload"
  let some identity := value.identity | throwError "no direct predicate source identity"
  unless value.meaning.isNone && value.referent.isNone do
    throwError "direct predicate is not a plain identity-only source payload"
  let exported := row.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  unless exported.isEmpty do throwError "direct predicate has an exported source reference"
  let references := toExpr row.row.grammar.references
  let exactReferences ← sourceFieldReceipt source (toExpr row)
    (← `(fun r : Occurrence Label Bindings => r.row.grammar.references)) references
  let noTerms ← mkEqRefl (toExpr ([] : List Lean.Name))
  let rule ← mkAppM ``directPredicateReceipt
    #[source,toExpr value,toExpr identity,references,exactReferences,noTerms]
  -- Reified compiler bindings can be semireducible compact constructors.
  -- Supply their exact closed field equalities directly to the original
  -- theorem; the ordinary kernel checks each projection. No matching on
  -- reducible syntax of a generated constructor is required.
  let plain ← mkEqRefl (toExpr value.meaning)
  let exactIdentity ← mkEqRefl (toExpr value.identity)
  let noReferent ← mkEqRefl (toExpr value.referent)
  finishGeometryReceipt (mkAppN rule #[plain,exactIdentity,noReferent]) facts

-- Transport a checked source fact to an already authenticated cursor at
-- the same exact selected coordinate. Compare just the independent
-- coordinate proof, not the target's possibly abstract source payload.
syntax (name := assembleSourceFactAtTerm) "assemble_source_fact_at "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleSourceFactAtTerm] meta unsafe def elabAssembleSourceFactAt : TermElab :=
  fun stx expected => do
    match stx with
    | `(assemble_source_fact_at $index, $ids, $selected, $same, $accept, $target, $coordinate) =>
      let some goal := expected | throwError "source fact requires an explicit checked proposition"
      let (rows,facts) ← sourceFactInventory index ids selected same accept
      let target ← elabTerm target none
      let anchor ← elabTerm coordinate none
      let anchorType ← instantiateMVars (← inferType anchor)
      unless anchorType.isAppOfArity ``Eq 3 do throwError "expected exact target coordinate"
      let targetId := anchorType.getAppArgs[1]!
      let anchorId := anchorType.getAppArgs[2]!
      let requestedId := Expr.proj ``Cursor 0 target
      -- Validate the caller's equality against the actual target, not
      -- merely another cursor at the same source.
      unless targetId == requestedId || (← withReducible (isDefEq targetId requestedId)) do
        throwError "coordinate witness does not belong to the requested cursor"
      if anchorId.hasFVar || anchorId.hasMVar then throwError "expected closed source coordinate"
      let id ← evalExpr Nat (toTypeExpr Nat) anchorId
      let some (_,row,source) := rows.find? (fun (candidate,_,_) => candidate == id) |
        throwError "target coordinate is not in the checked source roster"
      let sourceId ← sourceLiteralCoordinate source
      let sourceExact := mkAppN (Lean.mkConst ``Index.CheckedSparseRows.cursorAt_id) source.getAppArgs
      let actualType ← mkEq sourceId anchorId
      let actual ← Term.withoutErrToSorry <|
        elabTermEnsuringType (← `(by decide +kernel)) (some actualType)
      Term.synthesizeSyntheticMVarsNoPostponing
      let sameId := mkAppN (Lean.mkConst ``closedCoordinateTransport)
        #[Expr.proj ``Cursor 0 source,sourceId,anchorId,targetId,sourceExact,← instantiateMVars actual,anchor]
      let cursorType ← inferType target
      unless cursorType.isAppOf ``Cursor do throwError "expected selected source cursor"
      -- Solve the requested property directly on the generated source
      -- cursor. Do not infer, cast or simplify every transferred proof.
      let predicate ← withLocalDeclD `checkedSourceCursor cursorType fun cursor => do
        let replaced := goal.replace fun term => if term == target then some cursor else none
        unless replaced != goal do throwError "requested source fact does not use the target"
        mkLambdaFVars #[cursor] replaced
      let goal := (mkApp predicate source).headBeta
      let saved ← Term.saveState
      let checked ← try solveGeometryPremise goal facts catch error =>
        saved.restore
        -- The target expression can retain elaborator metadata or a
        -- type annotation. Authenticate the actual direct source row,
        -- then compare the complete generated theorem type, not its syntax.
        unless row.row.grammar.category == .lex .VERB && row.children.isEmpty do throw error
        let proof ← directPredicateFact row source facts
        unless ← isDefEq (← inferType proof) goal do
          throw error
        pure proof
      return mkAppN (Lean.mkConst ``transportCheckedCursorFact)
        (cursorType.getAppArgs ++ #[source,target,sameId,predicate,checked])
    | _ => throwUnsupportedSyntax

-- Only the checked constructor coordinates are projected, not the
-- private result or any selected record. This is a proof hint; every
-- projected result is checked by the original projected theorem.
private def optionSourceCoordinates (value : Expr) : TermElabM (Option Nat) := do
  let value := value.headBeta
  if value.isAppOf ``Option.none then return none
  unless value.isAppOf ``Option.some do throwError "unexpected original optional participant"
  let coordinate ← sourceLiteralCoordinate value.getAppArgs.back!
  let some id ← getNatValue? coordinate | throwError "nonliteral checked coordinate: {coordinate}"
  return some id

private partial def listSourceCoordinates (value : Expr) : TermElabM (List Nat) := do
  let value := value.headBeta
  if value.isAppOf ``List.reverse then
    return (← listSourceCoordinates value.getAppArgs.back!).reverse
  if value.isAppOf ``List.nil then return []
  unless value.isAppOfArity ``List.cons 3 do throwError "unexpected original proof participant roster head: {value.getAppFn}"
  let args := value.getAppArgs
  let coordinate ← sourceLiteralCoordinate args[1]!
  let some id ← getNatValue? coordinate | throwError "nonliteral checked coordinate: {coordinate}"
  return id :: (← listSourceCoordinates args[2]!)

-- Do not elaborate a local hypothesis whose type exposes the concrete
-- private walk state. Emit just the public reader equality and compact
-- exact source-coordinate result in one theorem application.
syntax (name := assembleSourceContentTerm) "assemble_source_content "
  term:max ", " term:max ", " term:max ", " term:max ", " term:max ", "
  term:max ", " term:max ", " term:max ", " term:max : term
@[term_elab assembleSourceContentTerm] meta unsafe def elabAssembleSourceContent : TermElab :=
  fun stx _expected => do
    match stx with
    | `(assemble_source_content $route, $spare, $selected, $index, $same,
        $target, $coordinate, $room, $leaf) =>
      let receipt ← elabTerm (← `(assemble_source_walk $route, $spare, $selected, $index, $same)) none
      let target ← elabTerm target none
      let anchor ← elabTerm coordinate none
      let room ← elabTerm room none
      let leaf ← elabTerm leaf none
      Term.synthesizeSyntheticMVarsNoPostponing
      let receipt ← instantiateMVars receipt
      let receiptType ← instantiateMVars (← inferType receipt)
      unless receiptType.isAppOfArity ``Eq 3 do throwError "expected actual checked walk"
      let left := receiptType.getAppArgs[1]!
      let right := receiptType.getAppArgs[2]!.headBeta
      unless right.isAppOf ``Except.ok do throwError "original walk did not finish"
      let args := left.getAppArgs
      unless args.size ≥ 7 do throwError "unexpected original walk signature"
      let common := args.extract 0 (args.size-7)
      let source := args[args.size-7]!.headBeta
      let fuel := args[args.size-2]!
      let result := right.getAppArgs.back!.headBeta
      let rule ← getConstInfo ``Cursor.predicateContentFor_none_projected
      let valid ← forallTelescope rule.type fun binders _ => do
        let premise ← inferType binders[binders.size-18]!
        return left.getAppFn == premise.getAppArgs[1]!.getAppFn &&
          binders.size == common.size + 21
      unless valid do throwError "expected original completed predicate reader"
      let sourceId ← sourceLiteralCoordinate source
      let actualId := mkAppN (Lean.mkConst ``Index.CheckedSparseRows.cursorAt_id) source.getAppArgs
      let anchorType ← instantiateMVars (← inferType anchor)
      unless anchorType.isAppOfArity ``Eq 3 do throwError "expected exact target coordinate"
      let targetId := anchorType.getAppArgs[1]!
      let anchorId := anchorType.getAppArgs[2]!
      if sourceId.hasFVar || sourceId.hasMVar || anchorId.hasFVar || anchorId.hasMVar then
        throwError "expected closed source coordinates"
      let coordinateType ← mkEq sourceId anchorId
      let sameId ← elabTermEnsuringType (← `(by decide +kernel)) (some coordinateType)
      Term.synthesizeSyntheticMVarsNoPostponing
      let identity := mkAppN (Lean.mkConst ``closedCoordinateTransport)
        #[Expr.proj ``Cursor 0 source,sourceId,anchorId,targetId,actualId,← instantiateMVars sameId,anchor]
      let fields := result.getAppArgs
      unless fields.size ≥ 7 do throwError "unexpected original completed result"
      let fields := fields.extract (fields.size-7) fields.size
      unless fields[4]!.headBeta.isAppOf ``Option.none do
        throwError "selected result retains a controlled complement"
      let noneController ← mkEqRefl fields[4]!
      let subject := toExpr (← optionSourceCoordinates fields[0]!)
      let object := toExpr (← optionSourceCoordinates fields[1]!)
      let modal := toExpr (← optionSourceCoordinates fields[2]!)
      let distributed := toExpr (← listSourceCoordinates fields[3]!)
      let obliques := toExpr (← listSourceCoordinates fields[5]!)
      let roles := toExpr (← listSourceCoordinates fields[6]!)
      let coordinates := #[subject,object,modal,distributed,obliques,roles]
      let checked ← coordinates.mapM fun value => do
        let proof ← mkEqRefl value
        pure proof
      -- All arguments are the exact original theorem parameters. The
      -- ordinary kernel checks the transport and coordinate equalities.
      return mkAppN (Lean.mkConst ``Cursor.predicateContentFor_none_projected)
        (common ++ #[source,result,fuel,receipt,target,identity,room,leaf,noneController] ++
          coordinates ++ checked)
    | _ => throwUnsupportedSyntax

end CnLaw.Syntax.Static
