import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.SourceCertificate
import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.SourceQuantities
import CnLaw.Kernel.Syntax.Static
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping

/-! Mathematical structural formula projection of the actual local printed
record. SourceCertificate independently proves this is the authenticated
registered point; no formula supplies a concrete case observation. -/
namespace CnLaw.Semantics.FixedFine.WaterOutlet.SourceFormula
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static
open SourceCertificate

def expected (operation : ConditionGrouping) : ConditionFormula :=
  let p := ConditionFormula.atom `outletPenalty.protectedArea
  let i := ConditionFormula.atom `outletPenalty.installedOutlet
  let order := ConditionFormula.atom `outletPenalty.order
  let late := ConditionFormula.atom `outletPenalty.overdue
  let a := ConditionFormula.negation (.atom `outletPenalty.removed)
  let b := ConditionFormula.negation (.atom `outletPenalty.restored)
  .conjunction (.conjunction (.conjunction p i) order)
    (.conjunction late (ConditionFormula.group operation a [b]))

-- One original index read per structural alternative. Its first-order
-- formula and actual owner coordinates are checked together.
private def rawLocated (operation : ConditionGrouping) :=
  compileGroupingFormulaIndex record.tree.index `outletPenalty `outletPenalty.omissionGroup operation



private theorem readPresent : (rawLocated .all).toOption.isSome = true := by
  decide +kernel

def locations : List (Lean.Name × Nat) :=
  ((rawLocated .all).toOption.get readPresent).2

private theorem rawBoth : rawLocated .all = .ok (expected .all,locations) :=
  exceptOkOfToOption _ _ (by decide +kernel)
private theorem rawAny : rawLocated .any = .ok (expected .any,locations) :=
  exceptOkOfToOption _ _ (by decide +kernel)

theorem locationNames : locations.map Prod.fst =
    [`outletPenalty.protectedArea,`outletPenalty.installedOutlet,`outletPenalty.order,
      `outletPenalty.overdue,`outletPenalty.removed,`outletPenalty.restored] := by
  decide +kernel

-- The ordinary governing fold and the hypothetical alternatives must
-- expose exactly the same names and owner coordinates; the ordinary
-- evaluation function itself is not reduced or compared here.
private def rawBaselineCoordinates :
    Except ConditionError (List Lean.Name × List (Lean.Name × Nat)) :=
  (compileConditionIndex record.tree.index `outletPenalty).map fun (plan,owners) =>
    (plan.inputs,owners)

private theorem rawBaselineCoordinatesExact :
    rawBaselineCoordinates = .ok (locations.map Prod.fst,locations) :=
  exceptOkOfToOption _ _ (by decide +kernel)

theorem selectedBaselineCoordinates {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (root : Hit s `outletPenalty) :
    (interpretLocated root).map (fun (plan,owners) => (plan.inputs,owners)) =
      .ok (locations.map Prod.fst,locations) := by
  rw [interpretLocated_index,same]
  exact rawBaselineCoordinatesExact

/-- The exact real selected structural formula includes its actual owner
coordinates in both hypotheticals. This proves no case observation or
adoption; the subsequent real grouping preparation still must bind
each input to its source owner and semantic payload. -/
theorem selectedLocatedFormula {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record)
    (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup)
    (operation : ConditionGrouping) (supported : operation = .all ∨ operation = .any) :
    interpretGroupReadingFormulaLocated root anchor operation =
      .ok (expected operation,locations) := by
  rw [interpretGroupReadingFormulaLocated_index, same]
  change rawLocated operation = .ok (expected operation,locations)
  rcases supported with rfl | rfl
  · exact rawBoth
  · exact rawAny

-- Both source points are projections of the same checked named roster.
private abbrev rootPoint := SourceQuantities.governingPoint
private abbrev anchorPoint := SourceQuantities.rosterPoint

private def rawInputPoints :=
  record.tree.index.conditionInputPoints rootPoint.id (locations.map Prod.fst) locations

private theorem rawInputPointsReady : rawInputPoints.toOption.isSome = true := by
  decide +kernel

-- Eliminate the result and pair constructors on abstract values. The
-- actual source coordinate list must never be unfolded to infer a
-- projection's argument type or prove a constructor injection.
private theorem exceptPairParts {A B F : Type}
    (a a' : A) (b b' : B)
    (equal : (.ok (a,b) : Except F (A × B)) = .ok (a',b')) :
    a = a' ∧ b = b' :=
  Prod.mk.inj (Except.ok.inj equal)

/-- The one actual baseline input roster is prepared from the identical
selected source record, authenticating every original name, owner and
named binding. The two formula readings can reuse this roster without
another semantic or observation decoder. -/
theorem selectedBaselineInputs {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (root : Hit s `outletPenalty) :
    ∃ (plan : CompiledCondition Facts)
      (points : List (ConditionInputPoint s.record.tree.index))
      (inputs : List (ConditionInput s)),
      interpretLocated root = .ok (plan,locations) ∧
      plan.inputs = locations.map Prod.fst ∧
      s.record.tree.index.conditionInputPoints root.id plan.inputs locations = .ok points ∧
      root.conditionInputs = .ok (plan,inputs) ∧
      inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) =
        points.map (fun point => (point.name,point.ownerId,point.bindingId)) := by
  have projected := selectedBaselineCoordinates same root
  cases found : interpretLocated root with
  | error issue =>
    rw [found] at projected
    change Except.error issue = Except.ok (locations.map Prod.fst,locations) at projected
    cases projected
  | ok actual =>
    obtain ⟨plan,owners⟩ := actual
    rw [found] at projected
    change Except.ok (plan.inputs,owners) =
      Except.ok (locations.map Prod.fst,locations) at projected
    have parts : plan.inputs = locations.map Prod.fst ∧ owners = locations :=
      exceptPairParts (A := List Lean.Name) (B := List (Lean.Name × Nat)) (F := ConditionError)
        plan.inputs (locations.map Prod.fst) owners locations projected
    have names : plan.inputs = locations.map Prod.fst := parts.1
    have positions : owners = locations := parts.2
    -- Substitute the first-order coordinate list before constructing
    -- any dependent point witness. Do not later transport its type
    -- through large source expressions or compare whole records.
    subst owners
    have actualRoot : root.id = rootPoint.id := (rootPoint.hitExact same root).1
    let checkedPoints := s.record.tree.index.conditionInputPoints root.id plan.inputs locations
    have present : checkedPoints.toOption.isSome = true := by
      unfold checkedPoints
      rw [same,actualRoot,names]
      exact rawInputPointsReady
    let points := checkedPoints.toOption.get present
    have checked : checkedPoints = .ok points :=
      exceptOkOfToOption _ _ ((Option.some_get present).symm)
    change s.record.tree.index.conditionInputPoints root.id plan.inputs locations =
      .ok points at checked
    obtain ⟨inputs,prepared,coordinates⟩ :=
      root.conditionInputs_fromIndex plan locations points found checked
    -- The cases split has already rewritten interpretLocated in the
    -- existential goal to the successful result, so its equality is rfl.
    exact ⟨plan,points,inputs,rfl,names,checked,prepared,coordinates⟩

-- Read the actual local declaration of the already checked anchor.
private theorem rawDeclaration :
    record.tree.index.readingDeclarationAt anchorPoint.id =
      .ok (anchorPoint.id,.conditionGrouping SourceQuantities.roster) :=
  exceptOkOfToOption _ _ (by decide +kernel)

theorem selectedGroupingDeclaration {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (anchor : Hit s `outletPenalty.omissionGroup) :
    anchor.cursor.selectedReadingDeclaration =
      .ok (anchor.cursor,.conditionGrouping SourceQuantities.roster) := by
  have actualAnchor : anchor.id = anchorPoint.id := (anchorPoint.hitExact same anchor).1
  have checked : s.record.tree.index.readingDeclarationAt anchor.id =
      .ok (anchor.id,.conditionGrouping SourceQuantities.roster) := by
    rw [same,actualAnchor]
    exact rawDeclaration
  exact anchor.cursor.selectedReadingDeclaration_fromIndex _ checked

theorem selectedGroupingAuthentication {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (anchor : Hit s `outletPenalty.omissionGroup)
    (pinned : db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site) :
    anchor.cursor.authenticateReadingDeclaration (.conditionGrouping SourceQuantities.roster) =
      .ok () :=
  anchor.cursor.authenticateReadingDeclaration_fromSelected _
    (selectedGroupingDeclaration same anchor) pinned

/-- The exact published historical source and its two actual named hits.
The stronger located formula theorem below checks both readings once. -/
theorem actualSelectedHits :
    ∃ db, Corpus.registryFor archive editionFamily.reference? [article67] = .ok db ∧
      ∃ s : Selected db sourceKey, db.atEdition sourceKey .amended2016 = .ok s ∧
        s.record = record ∧
        db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site ∧
        ∃ (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup),
          query s `outletPenalty = .ok root ∧
          query s `outletPenalty.omissionGroup = .ok anchor := by
  obtain ⟨db,built,s,selected,same,_,_,pinned⟩ := selectedPoint
  let root := rootPoint.attach s same
  let anchor := anchorPoint.attach s same
  exact ⟨db,built,s,selected,same,pinned,root,anchor,root.query_exact,anchor.query_exact⟩

/-- Exact scope containment in the same independently authenticated record.
Only the two actual local occurrence coordinates are reduced. -/
private theorem selectedWithin {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record)
    (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup) :
    root.node.start ≤ anchor.node.start ∧ anchor.id ≤ root.id := by
  have rootExact := rootPoint.hitExact same root
  have anchorExact := anchorPoint.hitExact same anchor
  have rawContainment : rootPoint.node.start ≤ anchorPoint.node.start ∧ anchorPoint.id ≤ rootPoint.id := by
    decide +kernel
  rw [rootExact.2,anchorExact.2,anchorExact.1,rootExact.1]
  exact rawContainment

-- Membership is projected through the existing actual roster specification.
-- No enumeration of concrete source bindings or another reader is needed.
private theorem rosterAlternative
    (row : ReadingAlternative (SupportedReadingProgram GroupingReadingSpec))
    (member : row ∈ SourceQuantities.roster.alternatives) :
    row.program.program.target = `outletPenalty.omissionGroup ∧
      (row.program.program.operation = .all ∨ row.program.program.operation = .any) := by
  have projected : (row.key,row.program.program.target,row.program.program.operation) ∈
      SourceQuantities.roster.alternatives.map
        (fun row => (row.key,row.program.program.target,row.program.program.operation)) :=
    List.mem_map.mpr ⟨row,member,rfl⟩
  rw [SourceQuantities.rosterSpecifications] at projected
  simp only [List.mem_cons,List.mem_singleton,Prod.mk.injEq] at projected
  rcases projected with left | right
  · exact ⟨left.2.1,.inl left.2.2⟩
  · rcases right with right | impossible
    · exact ⟨right.2.1,.inr right.2.2⟩
    · cases impossible

/-- The actual selected grouping preparation succeeds using the original
common runtime reader and the independently source-bound components. -/
theorem selectedGroupingPlans {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record)
    (pinned : db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site)
    (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup) :
    ∃ group, root.declaredGroupingPlans anchor = .ok group ∧
      group.roster = SourceQuantities.roster ∧ group.anchor = anchor.id ∧
      group.governingScope = root.id ∧
      (∃ (plan : CompiledCondition Facts)
        (points : List (ConditionInputPoint s.record.tree.index)),
        interpretLocated root = .ok (plan,locations) ∧
        plan.inputs = locations.map Prod.fst ∧
        s.record.tree.index.conditionInputPoints root.id plan.inputs locations = .ok points ∧
        root.conditionInputs = .ok (plan,group.inputs) ∧
        group.inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) =
          points.map (fun point => (point.name,point.ownerId,point.bindingId))) ∧
      group.alternatives.map (fun row => (row.key,row.formula)) =
        SourceQuantities.roster.alternatives.map
          (fun row => (row.key,expected row.program.program.operation)) := by
  obtain ⟨plan,points,inputs,compiled,names,checked,bound,coordinates⟩ :=
    selectedBaselineInputs same root
  obtain ⟨group,built,roster,anchorId,scope,shared,formulas⟩ :=
    root.declaredGroupingPlans_fromComponents anchor SourceQuantities.roster
      (selectedGroupingDeclaration same anchor)
      (selectedGroupingAuthentication same anchor pinned)
      (selectedWithin same root anchor) plan locations inputs compiled bound names.symm
      (fun row => expected row.program.program.operation) (by
        intro row member
        obtain ⟨targetName,supported⟩ := rosterAlternative row member
        rw [targetName]
        exact ⟨anchor,anchor.query_exact,rfl,
          selectedLocatedFormula same root anchor _ supported⟩)
  refine ⟨group,built,roster,anchorId,scope,?_,formulas⟩
  rw [shared]
  exact ⟨plan,points,compiled,names,checked,bound,coordinates⟩

/-- The actual selected mathematical program is materialized by the
original common source certificate, with the exact six checked owner
coordinates and original two hypothetical formulas. No case status is
inferred or hypothetical reading adopted. -/
theorem selectedMathematicalProgram {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record)
    (pinned : db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site)
    (root : Hit s `outletPenalty) (anchor : Hit s `outletPenalty.omissionGroup) :
    ∃ group, root.declaredGroupingPlans anchor = .ok group ∧
      group.roster = SourceQuantities.roster ∧ group.anchor = anchor.id ∧
      group.governingScope = root.id ∧
      ∃ (program : PreparedGroupingProgram) (verb : Cursor s)
          (conclusion : GroupingQuantityConclusion group),
        group.mathematicalProgram = .ok program ∧
        program.anchors = locations ∧
        program.formulas = [(`bothMissing,expected .all),(`anyMissing,expected .any)] ∧
        (query s `outletPenalty.imposeFine).toOption.map Hit.cursor = some verb ∧
        group.quantityConclusion verb = .ok conclusion ∧
        conclusion.predicate.occurrence = verb.id ∧ conclusion.predicate.identity = some ⟨"cn.action.impose"⟩ ∧
        conclusion.modality = .duty ∧ conclusion.band.lower.operation = .ge ∧
        conclusion.band.upper.operation = .le ∧ conclusion.band.lower.limit.amount = 50000 ∧
        conclusion.band.upper.limit.amount = 100000 ∧ conclusion.band.lower.limit.scale = .yuan ∧
        conclusion.band.upper.limit.scale = .yuan := by
  obtain ⟨group,built,roster,anchorScope,governingScope,source,formulas⟩ :=
    selectedGroupingPlans same pinned root anchor
  obtain ⟨plan,points,_,names,checked,_,coordinates⟩ := source
  obtain ⟨owners,distinct⟩ := s.record.tree.index.conditionInputPoints_coordinates
    root.id plan.inputs locations points checked
  have shared : group.inputs.map (fun input => (input.name,input.owner.id)) = locations := by
    have projected := congrArg
      (List.map (fun row : Lean.Name × Nat × Nat => (row.1,row.2.1))) coordinates
    have projectedOwners : group.inputs.map (fun input => (input.name,input.owner.id)) =
        points.map (fun point => (point.name,point.ownerId)) := by
      simpa only [List.map_map,Function.comp_def] using projected
    exact projectedOwners.trans owners
  have distinctOwners : (group.inputs.map fun input => input.owner.id).Nodup := by
    have projected := congrArg (List.map (fun row : Lean.Name × Nat => row.2)) shared
    have sameOwners : group.inputs.map (fun input => input.owner.id) =
        locations.map Prod.snd := by
      simpa only [List.map_map,Function.comp_def] using projected
    rw [sameOwners]
    exact distinct
  have keys : group.alternatives.map (·.key) = group.roster.keys := by
    have projected := congrArg (List.map (fun row : Lean.Name × ConditionFormula => row.1)) formulas
    rw [roster]
    simpa only [Readings.keys,List.map_map,Function.comp_def] using projected
  have nonempty : group.alternatives ≠ [] := by
    intro empty
    rw [empty,roster,SourceQuantities.rosterKeys] at keys
    cases keys
  have exactFormulas : group.alternatives.map (fun row => (row.key,row.formula)) =
      [(`bothMissing,expected .all),(`anyMissing,expected .any)] := by
    have projected := congrArg
      (List.map (fun row : Lean.Name × Lean.Name × ConditionGrouping => (row.1,expected row.2.2)))
      SourceQuantities.rosterSpecifications
    refine formulas.trans ?_
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using projected
  obtain ⟨program,materialized,programCoordinates,programFormulas⟩ :=
    group.mathematicalProgram_fromOwners nonempty distinctOwners keys
  have checkedNames := checked
  rw [names] at checkedNames
  obtain ⟨verb,conclusion,queryVerb,quantitative,occurrence,identity,kind,lk,uk,la,ua,lu,uu⟩ :=
    SourceQuantities.selectedFineQuantityConclusion same root anchor group anchorScope governingScope
      (locations.map Prod.fst) locations points checkedNames coordinates (by decide +kernel)
  exact ⟨group,built,roster,anchorScope,governingScope,
    program,verb,conclusion,materialized,programCoordinates.trans shared,programFormulas.trans exactFormulas,
    queryVerb,quantitative,occurrence,identity,kind,lk,uk,la,ua,lu,uu⟩

end CnLaw.Semantics.FixedFine.WaterOutlet.SourceFormula
