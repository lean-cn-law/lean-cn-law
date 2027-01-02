import CnLaw.Kernel.Syntax.Tree.Proof.SourceEvidence
import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.SourceCertificate
import CnLaw.Kernel.Syntax.Tree.Quantity.ProofAssembly
import CnLaw.Kernel.Syntax.Tree.Predication.ProofAssembly
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping

/-! The proof reads actual direct payloads of the same independently pinned
local record. These facts do not supply an alternative quantity evaluator:
the selected conditional result must still bind the actual bound cursors. -/
namespace CnLaw.Semantics.FixedFine.WaterOutlet.SourceQuantities
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Quantitative
open SourceCertificate

private def namedNode (name : Lean.Name) : Option (Occurrence Label Bindings) := do
  let id ← record.tree.index.named[name]?
  record.tree.index.nodes[id]?

/-- Direct payload of a named occurrence of this already certified local
record, not a legal case judgment or a bound-selection operation. -/
private def directMeaningAtNode (name : Lean.Name) (node : Occurrence Label Bindings) :
    Option SourceAtomicMeaning := do
  guard (node.row.names.contains name)
  let [value] := node.row.value.getD [] | none
  guard (!node.row.grammar.references.any fun link => match link with
    | .alias .. | .exported .. => true
    | _ => false)
  value.meaning

def directMeaning (name : Lean.Name) : Option SourceAtomicMeaning :=
  (namedNode name).bind (directMeaningAtNode name)

private def rosterAtNode (node : Occurrence Label Bindings) : Option GroupingReadings := do
  let declarations : List ReadingDeclaration := node.row.grammar.references.filterMap fun link =>
    match link with | .alternatives choices => some choices | _ => none
  let [.conditionGrouping roster] := declarations | none
  guard (GroupingReadings.valid roster)
  return roster

private def directRoster : Option GroupingReadings :=
  (namedNode `outletPenalty.omissionGroup).bind rosterAtNode

-- Exact local occurrence witnesses for the original selected cursor.
-- They retain the actual raw index lookup, not a second syntax analysis.
private structure LocalPoint where
  id : Nat
  node : Occurrence Label Bindings
  located : record.tree.index.nodes[id]? = some node

-- Check every actual named coordinate in one source-index receipt.
-- Coordinate numbers are generated from the original lookup, not authored.
private def namedKeys : List Lean.Name :=
  [`outletPenalty,`outletPenalty.minimumFine,`outletPenalty.maximumFine,
   `outletPenalty.minimumUnit,`outletPenalty.maximumUnit,
   `outletPenalty.minimumComparison,`outletPenalty.maximumComparison,
   `outletPenalty.fine,`outletPenalty.imposeFine,`outletPenalty.additiveFine,
   `outletPenalty.fineDuty,`outletPenalty.omissionGroup]

private def namedCoordinates :
    CheckedCoordinates (namedKeys.mapM (fun name => record.tree.index.named[name]?)) :=
  checked_coordinates% (namedKeys.mapM (fun name => record.tree.index.named[name]?))

private def namedAt (i : Nat) (present : (namedCoordinates.val[i]?).isSome = true) : Nat :=
  (namedCoordinates.val[i]?).get present

private theorem namedAt_exact (i : Nat) (name : Lean.Name)
    (position : namedKeys[i]? = some name) (present : (namedCoordinates.val[i]?).isSome = true) :
    record.tree.index.named[name]? = some (namedAt i present) := by
  have actual := CheckedCoordinates.lookupAt namedKeys
    (fun name => record.tree.index.named[name]?) namedCoordinates i
  rw [position] at actual
  exact actual.trans ((Option.some_get present).symm)

private def namedRows : record.tree.index.CheckedSparseRows namedCoordinates.val :=
  checked_sparse_rows% record.tree.index at namedCoordinates.val

private def namedPoint (i : Nat) (name : Lean.Name) (position : namedKeys[i]? = some name)
    (present : (namedCoordinates.val[i]?).isSome = true)
    (ready : (namedRows.val[i]?).isSome = true) :=
  RawNamedPoint.fromReceipts record namedKeys namedCoordinates namedRows i name position present ready

private theorem namedNode_fromPoint {name : Lean.Name} (point : RawNamedPoint record name) :
    namedNode name = some point.node := by
  have fromRecord (r : Record Label Bindings) (p : RawNamedPoint r name) :
      (do
        let id ← r.tree.index.named[name]?
        r.tree.index.nodes[id]?) = some p.node := by
    change (r.tree.index.named[name]?).bind (fun id => r.tree.index.nodes[id]?) = _
    rw [p.bound,Option.bind_some,p.located]
  exact fromRecord record point

private theorem directMeaning_at {name : Lean.Name} (point : RawNamedPoint record name)
    (expected : Option SourceAtomicMeaning) (actual : directMeaningAtNode name point.node = expected) :
    directMeaning name = expected := by
  unfold directMeaning
  rw [namedNode_fromPoint point]
  exact actual

theorem lowerAmount :
    directMeaning `outletPenalty.minimumFine = some (.quantityMagnitude 50000) := by
  exact directMeaning_at (namedPoint 1 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

theorem upperAmount :
    directMeaning `outletPenalty.maximumFine = some (.quantityMagnitude 100000) := by
  exact directMeaning_at (namedPoint 2 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

theorem lowerUnit :
    directMeaning `outletPenalty.minimumUnit = some (.quantityUnit .yuan) := by
  exact directMeaning_at (namedPoint 3 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

theorem upperUnit :
    directMeaning `outletPenalty.maximumUnit = some (.quantityUnit .yuan) := by
  exact directMeaning_at (namedPoint 4 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

theorem lowerComparison :
    directMeaning `outletPenalty.minimumComparison = some (.numericComparison .ge) := by
  exact directMeaning_at (namedPoint 5 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

theorem upperComparison :
    directMeaning `outletPenalty.maximumComparison = some (.numericComparison .le) := by
  exact directMeaning_at (namedPoint 6 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

/-- Both later source certificates consume these already checked named points. -/
def governingPoint := namedPoint 0 `outletPenalty rfl (by decide +kernel) (by decide +kernel)
def rosterPoint := namedPoint 11 `outletPenalty.omissionGroup rfl (by decide +kernel) (by decide +kernel)
private def rawRoster := rosterAtNode rosterPoint.node
private theorem rawRosterReady : rawRoster.isSome = true := by
  decide +kernel

def roster : GroupingReadings := rawRoster.get rawRosterReady

private theorem rosterExact : directRoster = some roster := by
  unfold directRoster
  rw [namedNode_fromPoint rosterPoint]
  exact (Option.some_get rawRosterReady).symm

theorem rosterKeys : roster.keys = [`bothMissing,`anyMissing] := by
  decide +kernel

theorem rosterUnadopted : roster.preferred.isNone = true ∧
    roster.alternatives.all (fun row => row.program.status == .unverified) = true := by
  decide +kernel

/-- The actual local declaration supplies both hypothetical operators at
the same exact anchor. Keys alone cannot establish this agreement. -/
theorem rosterSpecifications :
    (roster.alternatives.map fun row =>
      (row.key,row.program.program.target,row.program.program.operation)) =
      [(`bothMissing,`outletPenalty.omissionGroup,.all),
       (`anyMissing,`outletPenalty.omissionGroup,.any)] := by
  decide +kernel

theorem rosterMethods :
    (roster.alternatives.map fun row => row.program.methods) =
      [[.literal],[.systematic,.purposive]] := by
  decide +kernel

private def amountId (upper : Bool) : Nat :=
  if upper then namedAt 2 (by decide +kernel) else namedAt 1 (by decide +kernel)
private def unitId (upper : Bool) : Nat :=
  if upper then namedAt 4 (by decide +kernel) else namedAt 3 (by decide +kernel)
private def comparisonId (upper : Bool) : Nat :=
  if upper then namedAt 6 (by decide +kernel) else namedAt 5 (by decide +kernel)

private def rawChildId (parent position : Nat) : Option Nat := do
  let row ← record.tree.index.nodes[parent]?
  row.children[position]?

-- One actual geometric discovery, with no fallback for missing parents,
-- child rows or names. The checked list is materialized once.
private def geometryDiscovery : Option (List Nat) := do
  let root := namedAt 0 (by decide +kernel)
  let fineObject := namedAt 7 (by decide +kernel)
  let body ← rawChildId root 0
  let rootPunctuation ← rawChildId root 1
  let condition ← rawChildId body 0
  let bodyPunctuation ← rawChildId body 1
  let result ← rawChildId body 2
  let fineNominal ← ParentColumn.at? record.tree.index.parents fineObject
  let fineFrame ← rawChildId result 2
  let additive ← rawChildId fineFrame 0
  let impose ← rawChildId fineFrame 1
  let enforcement ← rawChildId result 0
  let resultPunctuation ← rawChildId result 1
  return [root,body,rootPunctuation,condition,bodyPunctuation,result,
    fineNominal,fineFrame,additive,impose,enforcement,resultPunctuation]

private def geometryCoordinates : CheckedCoordinates geometryDiscovery :=
  checked_coordinates% geometryDiscovery

private def pointRoster : List Nat := geometryCoordinates.val
private def pointAt (i : Nat) (present : (pointRoster[i]?).isSome = true) : Nat :=
  (pointRoster[i]?).get present

private def localRootId := pointAt 0 (by decide +kernel)
private def fineNominalId := pointAt 6 (by decide +kernel)
private def fineFrameId := pointAt 7 (by decide +kernel)

private def pointRows : record.tree.index.CheckedSparseRows pointRoster :=
  checked_sparse_rows% record.tree.index at pointRoster

private def localPoint (id ordinal : Nat) (position : pointRoster[ordinal]? = some id)
    (ready : (pointRows.val[ordinal]?).isSome = true) : LocalPoint :=
  let node := (pointRows.val[ordinal]?).get ready
  have located : record.tree.index.nodes[id]? = some node := by
    have actual := pointRows.lookupAt ordinal
    rw [position] at actual
    exact actual.trans ((Option.some_get ready).symm)
  ⟨id,node,located⟩

private def localRoot : LocalPoint := localPoint localRootId 0 rfl (by decide +kernel)
private def localBody : LocalPoint := localPoint (pointAt 1 (by decide +kernel)) 1 rfl (by decide +kernel)
private def localRootPunctuation : LocalPoint := localPoint (pointAt 2 (by decide +kernel)) 2 rfl (by decide +kernel)
private def localCondition : LocalPoint := localPoint (pointAt 3 (by decide +kernel)) 3 rfl (by decide +kernel)
private def localBodyPunctuation : LocalPoint := localPoint (pointAt 4 (by decide +kernel)) 4 rfl (by decide +kernel)
private def localResult : LocalPoint := localPoint (pointAt 5 (by decide +kernel)) 5 rfl (by decide +kernel)
private def fineNominalPoint : LocalPoint := localPoint fineNominalId 6 rfl (by decide +kernel)
private def fineFramePoint : LocalPoint := localPoint fineFrameId 7 rfl (by decide +kernel)
private def additivePoint : LocalPoint := localPoint (pointAt 8 (by decide +kernel)) 8 rfl (by decide +kernel)
private def imposePoint : LocalPoint := localPoint (pointAt 9 (by decide +kernel)) 9 rfl (by decide +kernel)
private def enforcementPoint : LocalPoint := localPoint (pointAt 10 (by decide +kernel)) 10 rfl (by decide +kernel)
private def resultPunctuation : LocalPoint := localPoint (pointAt 11 (by decide +kernel)) 11 rfl (by decide +kernel)

private def LocalPoint.selected {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record) : Cursor s :=
  Cursor.fromIndex s record.tree.index
    (congrArg (fun r : Record Label Bindings => r.tree.index) same) point.id point.node point.located

-- Prove these projections with an abstract point, never ask defeq to
-- reduce a concrete occurrence payload while applying its source proof.
private theorem LocalPoint.selected_id {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record) :
    (point.selected same).id = point.id := rfl

private theorem LocalPoint.selected_start {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record) :
    (point.selected same).node.start = point.node.start := rfl

private theorem LocalPoint.selected_children {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (parent : LocalPoint) (children : List LocalPoint)
    (coordinates : parent.node.children = children.map (·.id)) :
    (parent.selected same).children = some (children.map (fun point => point.selected same)) := by
  apply (parent.selected same).children_fromExact
  have nodeExact : (parent.selected same).node = parent.node := rfl
  rw [nodeExact]
  simpa only [List.map_map,Function.comp_def,LocalPoint.selected_id] using coordinates

private theorem rootCoordinate : namedAt 0 (by decide +kernel) = localRootId := by
  decide +kernel
private theorem localRootBound :
    record.tree.index.named[`outletPenalty]? = some localRootId := by
  have named : record.tree.index.named[`outletPenalty]? =
      some (namedAt 0 (by decide +kernel)) :=
    namedAt_exact 0 _ rfl (by decide +kernel)
  exact named.trans (congrArg some rootCoordinate)
private theorem localPoint_id (id ordinal : Nat) (position : pointRoster[ordinal]? = some id)
    (ready : (pointRows.val[ordinal]?).isSome = true) :
    (localPoint id ordinal position ready).id = id := rfl

private theorem localRoot_id : localRoot.id = localRootId :=
  localPoint_id localRootId 0 rfl (by decide +kernel)
private theorem fineFrame_id : fineFramePoint.id = fineFrameId :=
  localPoint_id fineFrameId 7 rfl (by decide +kernel)

private theorem rootChildren :
    localRoot.node.children = [localBody.id,localRootPunctuation.id] := by
  decide +kernel
private theorem bodyChildren :
    localBody.node.children = [localCondition.id,localBodyPunctuation.id,localResult.id] := by
  decide +kernel

private def LocalPoint.pathShape (point : LocalPoint) (category : PhraseStructure.Cat)
    (dependency : Option UD.DepRel) : Prop :=
  point.node.row.grammar.category = category ∧
  point.node.row.grammar.dependency = dependency ∧
  point.node.row.grammar.adjunction = false ∧
  point.node.row.grammar.details.controlledSubjectFrom = none

-- Each point is already a literal row of the independently checked sparse
-- roster; prove its exact geometry without a second parallel field table.
private theorem imposeShape : imposePoint.pathShape (.lex .VERB) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem additiveShape : additivePoint.pathShape (.lex .ADV) (some .advmod) := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem fineNominalShape : fineNominalPoint.pathShape (.lex .NOUN) (some .obj) := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem fineFrameShape : fineFramePoint.pathShape (.lex .VERB) (some .conj) := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem enforcementShape : enforcementPoint.pathShape (.lex .VERB) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem resultPunctuationShape : resultPunctuation.pathShape (.lex .PUNCT) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem pathResultShape : localResult.pathShape (.lex .VERB) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem pathBodyPunctuationShape : localBodyPunctuation.pathShape (.lex .PUNCT) none := by
  unfold LocalPoint.pathShape
  decide +kernel
-- The conditional-body proof uses the same checked path roster.
private theorem rootShape : localRoot.pathShape .S none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem bodyShape : localBody.pathShape (.lex .VERB) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem rootPunctuationShape : localRootPunctuation.pathShape (.lex .PUNCT) none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem conditionShape : localCondition.pathShape .S none := by
  unfold LocalPoint.pathShape
  decide +kernel
private theorem conditionLink : localCondition.node.row.grammar.link = some .conditional := by
  decide +kernel

-- Fully abstract cursors keep elaboration of the original filter, bind
-- and constructor proof independent of any concrete source payload.
private theorem conditionalBody_fromChildren {db : Registry Edition}
    {s : Selected db sourceKey}
    (root actualRoot body rootPunct condition punct result : Cursor s)
    (rootExact : root = actualRoot)
    (rootParts : actualRoot.children = some [body,rootPunct])
    (bodyParts : body.children = some [condition,punct,result])
    (rc : actualRoot.node.row.grammar.category = .S)
    (bc : body.node.row.grammar.category = .lex .VERB)
    (bd : body.node.row.grammar.dependency = none)
    (ba : body.node.row.grammar.adjunction = false)
    (rp : rootPunct.node.row.grammar.category = .lex .PUNCT)
    (cc : condition.node.row.grammar.category = .S)
    (cl : condition.node.row.grammar.link = some .conditional)
    (pc : punct.node.row.grammar.category = .lex .PUNCT)
    (xc : result.node.row.grammar.category = .lex .VERB) :
    ∃ scope, root.conditionalBody = some scope ∧
      scope.body.children = some [scope.condition,punct,result] ∧
      scope.condition.id = condition.id ∧
      scope.condition.node.start = condition.node.start := by
  have projected : (root.conditionalBody.map (fun scope =>
      (scope.body,scope.condition))) = some (body,condition) := by
    simp [rootExact,Cursor.conditionalBody,rootParts,bodyParts,
      rc,bc,bd,ba,rp,cc,cl,pc,xc,guard,bind,Option.bind] <;> rfl
  cases found : root.conditionalBody with
  | none =>
    rw [found] at projected
    cases projected
  | some scope =>
    rw [found] at projected
    change some (scope.body,scope.condition) = some (body,condition) at projected
    have parts := Prod.mk.inj (Option.some.inj projected)
    refine ⟨scope,rfl,?_,?_,?_⟩
    · rw [parts.1,parts.2]
      exact bodyParts
    · rw [parts.2]
    · rw [parts.2]

/-- Prove the original selected conditional-body reader by the actual
source children's geometry and their typed grammatical fields; no closed
computation of conditionalResult or of the registry is needed. -/
theorem selectedFineConditionalBody {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (root : Hit s `outletPenalty) :
    ∃ (scope : ConditionalBody s) (result punct : Cursor s),
      root.cursor.conditionalBody = some scope ∧
      scope.body.children = some [scope.condition,punct,result] ∧
      scope.condition.id = localCondition.id ∧
      scope.condition.node.start = localCondition.node.start ∧
      result.id = localResult.id ∧ punct.id = localBodyPunctuation.id := by
  let actualRoot := localRoot.selected (s := s) same
  let body := localBody.selected (s := s) same
  let rootPunct := localRootPunctuation.selected (s := s) same
  let condition := localCondition.selected (s := s) same
  let punct := localBodyPunctuation.selected (s := s) same
  let result := localResult.selected (s := s) same
  have rootId : root.id = actualRoot.id := by
    have bound := root.bound
    rw [same,localRootBound] at bound
    have identity : localRootId = root.id := Option.some.inj bound
    calc
      root.id = localRootId := identity.symm
      _ = localRoot.id := localRoot_id.symm
      _ = actualRoot.id := (LocalPoint.selected_id localRoot same).symm
  have rootExact : root.cursor = actualRoot := root.cursor.eq_of_id actualRoot rootId
  have rootParts := LocalPoint.selected_children (s := s) same localRoot
    [localBody,localRootPunctuation] rootChildren
  have bodyParts := LocalPoint.selected_children (s := s) same localBody
    [localCondition,localBodyPunctuation,localResult] bodyChildren
  have rc : actualRoot.node.row.grammar.category = (.S) := rootShape.1
  have bc : body.node.row.grammar.category = (.lex .VERB) := bodyShape.1
  have bd : body.node.row.grammar.dependency = (none) := bodyShape.2.1
  have ba : body.node.row.grammar.adjunction = (false) := bodyShape.2.2.1
  have rp : rootPunct.node.row.grammar.category = (.lex .PUNCT) := rootPunctuationShape.1
  have cc : condition.node.row.grammar.category = (.S) := conditionShape.1
  have cl : condition.node.row.grammar.link = (some .conditional) := conditionLink
  have pc : punct.node.row.grammar.category = (.lex .PUNCT) := pathBodyPunctuationShape.1
  have xc : result.node.row.grammar.category = (.lex .VERB) := pathResultShape.1
  obtain ⟨scope,found,parts,conditionId,conditionStart⟩ :=
    conditionalBody_fromChildren root.cursor actualRoot body rootPunct condition punct result
      rootExact rootParts bodyParts rc bc bd ba rp cc cl pc xc
  exact ⟨scope,result,punct,found,parts,
    conditionId.trans (LocalPoint.selected_id (s := s) localCondition same),
    conditionStart.trans (LocalPoint.selected_start (s := s) localCondition same),
    LocalPoint.selected_id (s := s) localResult same,
    LocalPoint.selected_id (s := s) localBodyPunctuation same⟩

-- The original bounded reader supplies the actual typed source
-- discovery; its proof uses one shared checked roster and generic
-- direct measurement and bounded reader theorems.
private def actualBoundedDiscovery : Option BoundedProofHint := do
  let db ← (Corpus.registryFor archive editionFamily.reference? [article67]).toOption
  let selected ← (db.atEdition sourceKey .amended2016).toOption
  let nominal ← Cursor.at? selected fineNominalId
  nominal.boundedProofHint.toOption

/-- Preserve the independent original amount/unit/comparison positions
and exact object identity. Both actual measured reads are composed by
the generic proof-only quantity assembler, not duplicate author models. -/
theorem selectedFineBoundedQuantity {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) :
    ∃ band, (fineNominalPoint.selected same).boundedQuantity = .ok band ∧
      band.nominal.id = fineNominalPoint.id ∧
      band.target.identity = ⟨"cn.administration.fine"⟩ ∧
      band.lower.operation = .ge ∧ band.upper.operation = .le ∧
      band.lower.limit.amount = 50000 ∧ band.upper.limit.amount = 100000 ∧
      band.lower.limit.scale = .yuan ∧ band.upper.limit.scale = .yuan ∧
      band.lower.operator.id = comparisonId false ∧ band.upper.operator.id = comparisonId true ∧
      band.lower.limit.number.id = amountId false ∧ band.upper.limit.number.id = amountId true ∧
      band.lower.limit.unit.id = unitId false ∧ band.upper.limit.unit.id = unitId true := by
  let nominal := fineNominalPoint.selected (s := s) same
  have sameIndex : s.record.tree.index = record.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) same
  obtain ⟨band,built,subject,identity,lk,uk,la,ua,lu,uu,lo,uo,ln,un,ls,us⟩ :=
    assemble_quantity_band actualBoundedDiscovery, s, record.tree.index, sameIndex,
      nominal, (LocalPoint.selected_id (s := s) fineNominalPoint same)
  refine ⟨band,built,subject,identity,lk,uk,la,ua,lu,uu,?_,?_,?_,?_,?_,?_⟩
  · rw [lo]; decide +kernel
  · rw [uo]; decide +kernel
  · rw [ln]; decide +kernel
  · rw [un]; decide +kernel
  · rw [ls]; decide +kernel
  · rw [us]; decide +kernel

-- Actual original predicate path points, obtained from the previously
-- proved conditional clause and the already checked bounded nominal.
private theorem fineFrameChildren :
    fineFramePoint.node.children = [additivePoint.id,imposePoint.id,fineNominalPoint.id] := by
  decide +kernel
private theorem imposeParent :
    ParentColumn.at? record.tree.index.parents imposePoint.id = some fineFramePoint.id := by
  decide +kernel
private theorem imposeNamed :
    record.tree.index.named[`outletPenalty.imposeFine]? = some imposePoint.id :=
  namedAt_exact 8 _ rfl (by decide +kernel)
private theorem additiveNamed :
    record.tree.index.named[`outletPenalty.additiveFine]? = some additivePoint.id :=
  namedAt_exact 9 _ rfl (by decide +kernel)

-- Proof-only geometric predicates on actual raw nodes. Their selected
-- cursor counterparts are obtained by abstract transport, not by
-- evaluating the concrete selected record again.
private theorem LocalPoint.selected_shape {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record) (category : PhraseStructure.Cat)
    (dependency : Option UD.DepRel) (actual : point.pathShape category dependency) :
    (point.selected same).node.row.grammar.category = category ∧
      (point.selected same).node.row.grammar.dependency = dependency ∧
      (point.selected same).node.row.grammar.adjunction = false ∧
      (point.selected same).node.row.grammar.details.controlledSubjectFrom = none := actual

private theorem imposeTerminal : imposePoint.node.children = [] := by
  decide +kernel

private theorem LocalPoint.selected_query {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record) (name : Lean.Name)
    (named : record.tree.index.named[name]? = some point.id) :
    (query s name).toOption.map Hit.cursor = some (point.selected same) := by
  let hit : Hit s name := ⟨point.id,point.node,by rw [same]; exact named,
    by rw [same]; exact point.located⟩
  rw [hit.query_exact]
  rfl

private theorem additiveMeaning :
    directMeaning `outletPenalty.additiveFine = some (.lexicalModifier .additiveFocus) := by
  exact directMeaning_at (namedPoint 9 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

private theorem resultChildren :
    localResult.node.children = [enforcementPoint.id,resultPunctuation.id,fineFramePoint.id] := by
  decide +kernel
private theorem fineDutyNamed :
    record.tree.index.named[`outletPenalty.fineDuty]? = some fineFramePoint.id :=
  namedAt_exact 10 _ rfl (by decide +kernel)
-- Preserve the original independent named direct-payload assertion,
-- including .modality rather than .simpleEffect. The checked literal
-- occurrence is the existing batch point, not a duplicate fine model.
theorem mandatoryFine :
    directMeaning `outletPenalty.fineDuty = some (.modality .duty) := by
  exact directMeaning_at (namedPoint 10 _ rfl (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

/-- The anchored generic source proof uses the actual Hit coordinate and
original local typed modality reader, with no manual singleton payload. -/
theorem mandatoryFineSelected {db : Registry Edition}
    {s : Selected db sourceKey} (same : s.record = record)
    (hit : Hit s `outletPenalty.fineDuty) : hit.cursor.modality = some .duty := by
  have rawNamed : record.tree.index.named[`outletPenalty.fineDuty]? = some fineFrameId :=
    fineDutyNamed.trans (congrArg some fineFrame_id)
  have named := hit.bound
  rw [same,rawNamed] at named
  have coordinate : hit.cursor.id = fineFrameId := (Option.some.inj named).symm
  have sameIndex : s.record.tree.index = record.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) same
  -- Abstract the actual target cursor before constructing the receipt.
  -- Only its already authenticated raw coordinate is compared.
  have selected (target : Cursor s) (exactId : target.id = fineFrameId) :
      target.modality = some .duty := by
    exact assemble_source_fact_at record.tree.index, [fineFrameId], s, sameIndex,
      (fun _ => false), target, exactId
  exact selected hit.cursor coordinate

private theorem frameDeclared : fineFramePoint.node.row.value.isSome = true := by
  decide +kernel

private theorem LocalPoint.selected_fineDuty {db : Registry Edition} {s : Selected db sourceKey}
    (point : LocalPoint) (same : s.record = record)
    (named : record.tree.index.named[`outletPenalty.fineDuty]? = some point.id)
    (declared : point.node.row.value.isSome = true) :
    (point.selected same).modality = some .duty ∧
      (point.selected same).annotatedModal = true ∧ (point.selected same).normativeOperator = true := by
  let hit : Hit s `outletPenalty.fineDuty := ⟨point.id,point.node,by rw [same]; exact named,
    by rw [same]; exact point.located⟩
  have modality := mandatoryFineSelected same hit
  have present : (point.selected same).node.row.value.isSome = true := declared
  have exactModal : (point.selected same).modality = some .duty := modality
  have marked : (point.selected same).annotatedModal = true := by
    simp [Cursor.annotatedModal,present,exactModal]
  exact ⟨exactModal,marked,by simp [Cursor.normativeOperator,marked,exactModal]⟩
private theorem directVerbLeaf {db : Registry Edition} {s : Selected db sourceKey}
    (cursor : Cursor s) (category : cursor.node.row.grammar.category = .lex .VERB)
    (terminal : cursor.node.children = []) : cursor.predicativeLeaf = true := by
  simp [Cursor.predicativeLeaf,category,terminal]
private def pathFuel : Nat := record.tree.index.nodes.size - imposePoint.id - 4
private theorem pathRoom : record.tree.index.nodes.size - imposePoint.id = pathFuel + 4 := by
  decide +kernel
-- Only a closed discovery hint from the actual independently supplied
-- historical registry. The generated proofs below still use arbitrary
-- selected cursors with the exact same proved source record.
private def actualPredicateDiscovery : Option (List (Nat × Nat × List Nat × Bool)) := do
  let db ← (Corpus.registryFor archive editionFamily.reference? [article67]).toOption
  let selected ← (db.atEdition sourceKey .amended2016).toOption
  let verb ← (query selected `outletPenalty.imposeFine).toOption
  verb.cursor.predicateWalkDiscovery.toOption

/-- The original walk is assembled from its actual discovered source
geometry and checked facts. The real argument, operator and retained
role occurrences still come from original step rules, not a new evaluator. -/
theorem selectedFinePredicateContent {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) :
    ∃ (verb : Cursor s) (frame : PredicateContent s),
      (query s `outletPenalty.imposeFine).toOption.map Hit.cursor = some verb ∧
      verb.predicateContentFor none = .ok frame ∧
      frame.predicate = verb ∧ frame.subject = none ∧
      frame.object = some (fineNominalPoint.selected same) ∧
      frame.modal = some (fineFramePoint.selected same) ∧
      frame.distributed = [] ∧ frame.obliques = [] ∧
      frame.roleNodes = [additivePoint.selected same] := by
  let verb := imposePoint.selected (s := s) same
  have queryExact := LocalPoint.selected_query (s := s) imposePoint same
    `outletPenalty.imposeFine imposeNamed
  have sameIndex : s.record.tree.index = record.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) same
  -- The shared proof tool discovers the actual route and coordinates,
  -- hydrates the one checked source roster and proves original reader
  -- geometry/payload/role receipts. No private branch facts are supplied.
  have vg := LocalPoint.selected_shape (s := s) imposePoint same (.lex .VERB) none imposeShape
  have fuel : s.record.tree.index.nodes.size - verb.id = pathFuel+4 := by
    rw [same]
    exact pathRoom
  have terminal : verb.node.children = [] := imposeTerminal
  have leaf := directVerbLeaf verb vg.1 terminal
  obtain ⟨frame,content,pred,subject,object,modal,distributed,obliques,roles⟩ :=
    assemble_source_content actualPredicateDiscovery, pathFuel, s, record.tree.index, sameIndex,
      verb, (LocalPoint.selected_id (s := s) imposePoint same), fuel, leaf
  have objectExact : frame.object = some (fineNominalPoint.selected same) := by
    apply Cursor.options_eq_of_ids
    simp only [object,Option.map_some,LocalPoint.selected_id]
    decide +kernel
  have modalExact : frame.modal = some (fineFramePoint.selected same) := by
    apply Cursor.options_eq_of_ids
    simp only [modal,Option.map_some,LocalPoint.selected_id]
    decide +kernel
  have roleExact : frame.roleNodes = [additivePoint.selected same] := by
    apply Cursor.lists_eq_of_ids
    simp only [roles,List.map_cons,List.map_nil,LocalPoint.selected_id]
    decide +kernel
  exact ⟨verb,frame,queryExact,content,pred,Cursor.options_eq_of_ids subject,
    objectExact,modalExact,Cursor.lists_eq_of_ids distributed,Cursor.lists_eq_of_ids obliques,roleExact⟩

private theorem resultPunctuationToken :
    resultPunctuation.node.row.shape = .token "，" := by
  decide +kernel
private theorem resultConditionDistinct : localResult.id ≠ localCondition.id := by
  decide +kernel
private theorem resultNonterminal : localResult.node.children ≠ [] := by
  rw [resultChildren]
  simp
private theorem fineFrameNonterminal : fineFramePoint.node.children ≠ [] := by
  rw [fineFrameChildren]
  simp
private theorem resultMemberRange :
    ¬ (enforcementPoint.node.start ≤ imposePoint.id ∧ imposePoint.id ≤ enforcementPoint.id) ∧
      fineFramePoint.node.start ≤ imposePoint.id ∧ imposePoint.id ≤ fineFramePoint.id := by
  decide +kernel
private def selectedLeafFuel : Nat := localResult.id - localResult.node.start - 2
private theorem selectedLeafRoom :
    localResult.id - localResult.node.start + 1 = selectedLeafFuel+1+1+1 := by
  decide +kernel

/-- The actual selected conditional result uses the original unique
conditional body, native coordinated result group, original selected
governing-leaf walk, and the already proved exact predicate content.
The conditional constituent and its sibling enforcement predicate
cannot donate the penalizing action, object or modal operator. -/
theorem selectedFineConditionalResult {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (root : Hit s `outletPenalty) :
    ∃ (verb : Cursor s) (result : ConditionalResult s),
      (query s `outletPenalty.imposeFine).toOption.map Hit.cursor = some verb ∧
      root.cursor.conditionalResult verb = .ok result ∧
      result.scope.condition.id = localCondition.id ∧
      result.scope.condition.node.start = localCondition.node.start ∧
      result.content.predicate = verb ∧ result.content.subject = none ∧
      result.content.object = some (fineNominalPoint.selected same) ∧
      result.content.modal = some (fineFramePoint.selected same) ∧
      result.content.distributed = [] ∧ result.content.obliques = [] ∧
      result.content.roleNodes = [additivePoint.selected same] := by
  obtain ⟨scope,actualResult,actualPunct,conditional,bodyParts,conditionId,conditionStart,resultId,punctId⟩ :=
    selectedFineConditionalBody same root
  obtain ⟨actualVerb,content,actualQuery,predication,predicate,subject,object,modal,
    distributed,obliques,roles⟩ := selectedFinePredicateContent same
  let result := localResult.selected (s := s) same
  let punctuation := localBodyPunctuation.selected (s := s) same
  let enforcement := enforcementPoint.selected (s := s) same
  let resultPunct := resultPunctuation.selected (s := s) same
  let fineFrame := fineFramePoint.selected (s := s) same
  let additive := additivePoint.selected (s := s) same
  let leaf := imposePoint.selected (s := s) same
  let target := fineNominalPoint.selected (s := s) same
  have resultExact := actualResult.eq_of_id result
    (resultId.trans (LocalPoint.selected_id (s := s) localResult same).symm)
  have punctExact := actualPunct.eq_of_id punctuation
    (punctId.trans (LocalPoint.selected_id (s := s) localBodyPunctuation same).symm)
  rw [resultExact,punctExact] at bodyParts
  have queryExact := LocalPoint.selected_query (s := s) imposePoint same `outletPenalty.imposeFine imposeNamed
  have leafExact := Option.some.inj (actualQuery.symm.trans queryExact)
  rw [leafExact] at predication predicate
  have rg := LocalPoint.selected_shape (s := s) localResult same
    (.lex .VERB) none pathResultShape
  have pg := LocalPoint.selected_shape (s := s) localBodyPunctuation same
    (.lex .PUNCT) none pathBodyPunctuationShape
  have eg := LocalPoint.selected_shape (s := s) enforcementPoint same
    (.lex .VERB) none enforcementShape
  have rgp := LocalPoint.selected_shape (s := s) resultPunctuation same
    (.lex .PUNCT) none resultPunctuationShape
  have fg := LocalPoint.selected_shape (s := s) fineFramePoint same
    (.lex .VERB) (some .conj) fineFrameShape
  have ag := LocalPoint.selected_shape (s := s) additivePoint same
    (.lex .ADV) (some .advmod) additiveShape
  have lg := LocalPoint.selected_shape (s := s) imposePoint same (.lex .VERB) none imposeShape
  have tg := LocalPoint.selected_shape (s := s) fineNominalPoint same
    (.lex .NOUN) (some .obj) fineNominalShape
  have resultParts := LocalPoint.selected_children (s := s) same localResult
    [enforcementPoint,resultPunctuation,fineFramePoint] resultChildren
  have frameParts := LocalPoint.selected_children (s := s) same fineFramePoint
    [additivePoint,imposePoint,fineNominalPoint] fineFrameChildren
  have token : resultPunct.node.row.shape = (.token "，") := resultPunctuationToken
  let group : Group s := ⟨[enforcement,fineFrame],[]⟩
  have direct := result.coordination_twoVerbalMembers enforcement resultPunct fineFrame
    resultParts rg.1 eg.1 eg.2.1 eg.2.2.1 fg.1 fg.2.1 fg.2.2.1 rgp.1 "，" token
  have grouped := result.projectedGroup_fromCoordination group direct
  have noGroup := fineFrame.projectedGroup_adverbObject additive leaf target frameParts
    fg.1 ag.1 ag.2.1 ag.2.2.1 lg.1 lg.2.1 lg.2.2.1 tg.1 tg.2.1 tg.2.2.1
  have nonterminalResult : result.node.children ≠ [] := resultNonterminal
  have nonterminalFrame : fineFrame.node.children ≠ [] := fineFrameNonterminal
  have outside : ¬ (enforcement.node.start ≤ leaf.id ∧ leaf.id ≤ enforcement.id) := resultMemberRange.1
  have inside : fineFrame.node.start ≤ leaf.id ∧ leaf.id ≤ fineFrame.id := resultMemberRange.2
  have member : [enforcement,fineFrame].filter (fun member =>
      member.node.start ≤ leaf.id && leaf.id ≤ member.id) = [fineFrame] := by
    simp [outside,inside.1,inside.2]
  have terminal : leaf.node.children = [] := imposeTerminal
  have predicateLeaf := directVerbLeaf leaf lg.1 terminal
  have terminalRead := leaf.governingLeaves_terminal selectedLeafFuel terminal predicateLeaf
  have frameRead := fineFrame.governingLeaves_adverbObject additive leaf target leaf
    (selectedLeafFuel+1) nonterminalFrame noGroup frameParts ag.1 lg.1 lg.2.1 lg.2.2.1 tg.1 terminalRead
  have groupRead := result.governingLeaves_selectedGroup fineFrame leaf (selectedLeafFuel+1+1)
    group nonterminalResult grouped rfl member frameRead
  have fuel : result.id - result.node.start + 1 = selectedLeafFuel+1+1+1 := selectedLeafRoom
  rw [← fuel] at groupRead
  have different : result.id ≠ scope.condition.id :=
    fun equal => resultConditionDistinct
      ((LocalPoint.selected_id (s := s) localResult same).symm.trans (equal.trans conditionId))
  obtain ⟨conclusion,built,exactScope,exactContent⟩ :=
    root.cursor.conditionalResult_fromBodyResult leaf result punctuation scope content
      conditional bodyParts pg.1 rg.1 rg.2.1 rg.2.2.1 different groupRead predication
  refine ⟨leaf,conclusion,queryExact,built,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [exactScope]; exact conditionId
  · rw [exactScope]; exact conditionStart
  · rw [exactContent]; exact predicate
  · rw [exactContent]; exact subject
  · rw [exactContent]; exact object
  · rw [exactContent]; exact modal
  · rw [exactContent]; exact distributed
  · rw [exactContent]; exact obliques
  · rw [exactContent]; exact roles

private theorem LocalPoint.selected_plainPredicate {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (cursor : Cursor s)
    (identity : cursor = imposePoint.selected same) :
    cursor.predicateOccurrence = .ok ⟨cursor.id,some ⟨"cn.action.impose"⟩⟩ := by
  have exactId : cursor.id = imposePoint.id := by
    rw [identity,LocalPoint.selected_id]
  have sameIndex : s.record.tree.index = record.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) same
  exact assemble_source_fact_at record.tree.index, [imposePoint.id], s, sameIndex,
    (fun _ => false), cursor, exactId

private def localOmissionId : Nat := namedAt 11 (by decide +kernel)
private theorem localOmissionNamed :
    record.tree.index.named[`outletPenalty.omissionGroup]? = some localOmissionId :=
  namedAt_exact 11 _ rfl (by decide +kernel)
private theorem localOmissionWithin :
    localCondition.node.start ≤ localOmissionId ∧ localOmissionId ≤ localCondition.id := by
  decide +kernel

-- Transport only the checked raw point predicate, not a whole selected
-- registry reduction. The same exact points authenticate all the operands.
private theorem selectedPointsWithin {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (rootId : Nat) (names : List Lean.Name)
    (locations : List (Lean.Name × Nat)) (points : List (ConditionInputPoint s.record.tree.index))
    (lower upper : Nat)
    (checked : s.record.tree.index.conditionInputPoints rootId names locations = .ok points)
    (rawWithin : (record.tree.index.conditionInputPoints rootId names locations).toOption.any
      (fun points => points.all (fun point => lower ≤ point.ownerNode.start && point.ownerId ≤ upper)) = true) :
    points.all (fun point => lower ≤ point.ownerNode.start && point.ownerId ≤ upper) = true := by
  have transported : (s.record.tree.index.conditionInputPoints rootId names locations).toOption.any
      (fun points => points.all (fun point => lower ≤ point.ownerNode.start && point.ownerId ≤ upper)) = true := by
    rw [same]
    exact rawWithin
  simpa only [checked,Except.toOption,Option.any] using transported

/-- The actual quantitative conclusion uses the same authenticated
shared operand roster, actual source containment, actual unique
conditional result, exact original action and bounded nominal. -/
theorem selectedFineQuantityConclusion {db : Registry Edition} {s : Selected db sourceKey}
    (same : s.record = record) (root : Hit s `outletPenalty)
    (anchor : Hit s `outletPenalty.omissionGroup) (group : PreparedGroupingReadings s)
    (anchorScope : group.anchor = anchor.id) (governingScope : group.governingScope = root.id)
    (names : List Lean.Name) (locations : List (Lean.Name × Nat))
    (points : List (ConditionInputPoint s.record.tree.index))
    (checked : s.record.tree.index.conditionInputPoints root.id names locations = .ok points)
    (coordinates : group.inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) =
      points.map (fun point => (point.name,point.ownerId,point.bindingId)))
    (rawWithin : (record.tree.index.conditionInputPoints localRootId names locations).toOption.any
      (fun points => points.all (fun point =>
        localCondition.node.start ≤ point.ownerNode.start && point.ownerId ≤ localCondition.id)) = true) :
    ∃ (verb : Cursor s) (conclusion : GroupingQuantityConclusion group),
      (query s `outletPenalty.imposeFine).toOption.map Hit.cursor = some verb ∧
      group.quantityConclusion verb = .ok conclusion ∧
      conclusion.predicate.occurrence = verb.id ∧ conclusion.predicate.identity = some ⟨"cn.action.impose"⟩ ∧
      conclusion.modality = .duty ∧ conclusion.band.lower.operation = .ge ∧
      conclusion.band.upper.operation = .le ∧ conclusion.band.lower.limit.amount = 50000 ∧
      conclusion.band.upper.limit.amount = 100000 ∧ conclusion.band.lower.limit.scale = .yuan ∧
      conclusion.band.upper.limit.scale = .yuan := by
  obtain ⟨verb,result,queryVerb,conditional,conditionId,conditionStart,predicate,_,obj,modal,_,_,_⟩ :=
    selectedFineConditionalResult same root
  let operator := fineFramePoint.selected (s := s) same
  let target := fineNominalPoint.selected (s := s) same
  have duty := fineFramePoint.selected_fineDuty same fineDutyNamed frameDeclared
  have rootId : root.id = localRootId := by
    have named := root.bound
    rw [same,localRootBound] at named
    exact (Option.some.inj named).symm
  have anchorId : anchor.id = localOmissionId := by
    have named := anchor.bound
    rw [same,localOmissionNamed] at named
    exact (Option.some.inj named).symm
  have rootExact : Cursor.at? s group.governingScope = some root.cursor := by
    rw [governingScope]
    exact root.cursor.at_exact
  have lower : result.scope.condition.node.start ≤ group.anchor := by
    rw [conditionStart,anchorScope,anchorId]
    exact localOmissionWithin.1
  have upper : group.anchor ≤ result.scope.condition.id := by
    rw [conditionId,anchorScope,anchorId]
    exact localOmissionWithin.2
  have rawChecked := checked
  rw [rootId] at rawChecked
  have rawOwners := selectedPointsWithin same localRootId names locations points
    localCondition.node.start localCondition.id rawChecked rawWithin
  have operands := group.plans_withinPoints localCondition.node.start localCondition.id points coordinates rawOwners
  have selectedOperands : group.plans.all (fun (_,plan) => plan.inputs.all (fun operand =>
      result.scope.condition.node.start ≤ operand.owner.node.start &&
        operand.owner.id ≤ result.scope.condition.id)) = true := by
    rw [conditionStart,conditionId]
    exact operands
  have queryExact := LocalPoint.selected_query (s := s) imposePoint same `outletPenalty.imposeFine imposeNamed
  have verbExact := Option.some.inj (queryVerb.symm.trans queryExact)
  have actualPredicate := LocalPoint.selected_plainPredicate same verb verbExact
  have actualRead : result.content.predicate.predicateOccurrence =
      .ok ⟨verb.id,some ⟨"cn.action.impose"⟩⟩ := by
    rw [predicate]
    exact actualPredicate
  obtain ⟨band,actualBand,_,_,lk,uk,la,ua,lu,uu,_,_,_,_,_,_⟩ := selectedFineBoundedQuantity same
  obtain ⟨conclusion,built,exactPredicate,_,kind,exactBand⟩ :=
    group.quantityConclusion_fromComponents root.cursor verb result rootExact conditional lower upper
      selectedOperands operator .duty target _ band modal duty.2.2 duty.1 obj actualRead actualBand
  refine ⟨verb,conclusion,queryVerb,built,?_,?_,kind,?_,?_,?_,?_,?_,?_⟩
  · rw [exactPredicate] <;> rfl
  · rw [exactPredicate] <;> rfl
  · rw [exactBand]; exact lk
  · rw [exactBand]; exact uk
  · rw [exactBand]; exact la
  · rw [exactBand]; exact ua
  · rw [exactBand]; exact lu
  · rw [exactBand]; exact uu

end CnLaw.Semantics.FixedFine.WaterOutlet.SourceQuantities
