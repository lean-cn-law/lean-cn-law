import CnLaw.Kernel.Quantitative.VotingEvidence
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases

/-! Native quantified arguments and quantity evidence, projected from existing source geometry. -/
namespace CnLaw.Syntax
open CnLaw.LegalModel CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions (QuantityCriterion QuantitySample QuantityFinding)
/-- The binder comes from the actual typed determiner governed by this member.
The source identifies the occurrence even when two domain objects coincide. -/
structure SourceQuantifiedArgument where
  role : UD.DepRel
  domain : SourceBinding (Option ObjectId)
  quantifier : SourceBinding ScopeQuantifier
  deriving BEq

/-- Project already collected argument geometry, without traversing the tree.
A determiner on an independent apposition or another member is not a binder.
Two typed quantifiers on one member are not silently ordered. -/
def SourcePredicateFrame.quantifiedArguments? (frame : SourcePredicateFrame) :
    Option (List SourceQuantifiedArgument) := do
  let mut result := []
  for arg in frame.arguments do
    for member in arg.nominalStructure do
      let bindings := member.attachments.filterMap fun edge => do
        guard (edge.role == .det && edge.appositionScope.isNone &&
          edge.governedSource == member.headSource && edge.governed == member.headBinding)
        let .bound modifier ← edge.facet | none
        modifier.projectMeaning? SourceAtomicMeaning.quantifier?
      if !bindings.isEmpty then
        let [quantifier] := bindings | none
        let domain ← member.headBinding
        guard (member.resolution == .complete && domain.source == member.headSource)
        result := result ++ [⟨arg.role, domain, quantifier⟩]
  return result

/-- A count or qualitative requirement is attached to its own measured
nominal occurrence. Nested qualifications do not become qualifications of
the outer argument head. -/
structure SourceQuantityBinding where
  role : UD.DepRel
  owner : SourceBinding (Option ObjectId)
  criterion : SourceBinding QuantityCriterion
  deriving BEq

def SourcePredicateFrame.quantityBindings? (frame : SourcePredicateFrame) :
    Option (List SourceQuantityBinding) := do
  let mut result := []
  for arg in frame.arguments do
    for member in arg.nominalStructure do
      guard (member.resolution != .unresolved)
      for edge in member.attachments do
        if edge.appositionScope.isSome then continue
        let some (.bound modifier) := edge.facet | continue
        let some criterion := modifier.projectMeaning? (fun meaning => match meaning with
          | .quantity value => some value
          | _ => none) | continue
        guard (member.resolution == .complete && [.amod, .nummod].contains edge.role)
        let owner ← edge.governed
        guard (owner.source == edge.governedSource && (owner.value.isSome || owner.referent.isSome))
        result := result ++ [⟨arg.role, owner, criterion⟩]
  return result.eraseDups

/-- A written exact measure preserves the two distinct source occurrences.
The unit and magnitude are separately supplied lexical meanings, not an
authored tuple or an externally supplied truth value. -/
structure SourceExactMeasure where
  magnitude : SourceBinding Nat
  unit : SourceBinding CnLaw.Semantics.ComparisonConditions.Unit
  deriving BEq

/-- Read a typed numeric dependent of its exact typed unit from the same
resolved nominal edges used for all other argument views. A second number,
a missing unit, or an unsupported attachment cannot be silently dropped. -/
private def SourceNominalMember.exactMeasure? (member : SourceNominalMember)
    (unitBinding : SourceBinding (Option ObjectId)) : Option SourceExactMeasure := do
  guard (member.resolution == .complete)
  let unit ← unitBinding.projectMeaning? fun m => match m with
    | .quantityUnit u => some u
    | _ => none
  let [edge] := member.attachments.filter (fun e =>
    e.appositionScope.isNone && e.governedSource == unitBinding.source &&
      e.governed == some unitBinding) | none
  guard (edge.role == .nummod)
  let some (.bound binding) := edge.facet | none
  let magnitude ← binding.projectMeaning? fun m => match m with
    | .quantityMagnitude n => some n
    | _ => none
  return ⟨magnitude, unit⟩

/-- Collect actual measure units, including a nested measurement of a
legal quantity. Every typed unit must have a resolved numerical dependent;
a different member or an apposition cannot supply it. -/
def SourceNominalMember.exactMeasures? (member : SourceNominalMember) :
    Option (List SourceExactMeasure) := do
  guard (member.resolution != .unresolved)
  let candidates := member.headBinding.toList ++ member.attachments.filterMap (fun e => do
    guard e.appositionScope.isNone
    let some (.bound b) := e.facet | none
    return b)
  let units := candidates.eraseDups.filter (fun b => match b.meaning with
    | some (.quantityUnit _) => true
    | _ => false)
  let measures ← units.mapM member.exactMeasure?
  let magnitudes := candidates.eraseDups.filter (fun b => match b.meaning with
    | some (.quantityMagnitude _) => true
    | _ => false)
  guard (magnitudes.all fun b => measures.any (fun m =>
    m.magnitude.source == b.source && m.magnitude.declaration == b.declaration))
  return measures

/-- A measured nominal retains its actual binding and every exact stated
measure. It is a projection of the same shared nominal geometry. -/
structure SourceMeasuredNominal where
  head : SourceBinding (Option ObjectId)
  measures : List SourceExactMeasure
  deriving BEq

instance : NominalProjection SourceMeasuredNominal where
  project members := do
    let [member] := members | none
    let head ← member.headBinding
    guard (head.value.isSome || head.referent.isSome)
    let measures ← member.exactMeasures?
    guard (!measures.isEmpty)
    return ⟨head,measures⟩

/-- A report for a specific member; the finding is not a substitute for
membership or for the applicable authorized interpretation. -/
structure QuantityObservation where
  sample : QuantitySample
  finding : Option QuantityFinding

/-- A single interpreted quantified domain and a single actual quantity
criterion. Multi-binder ambiguity is not resolved by source order. -/
structure QuantifiedQuantityCase where
  candidates : List String
  complete : Bool
  membership : SourceQuantifiedArgument → String → FactStatus
  observe : SourceQuantityBinding → String → Option QuantityObservation

instance : SourceQueryEvaluation SourcePredicateFrame QuantifiedQuantityCase
    (Except ConditionError FactStatus) where
  localOccurrence := true
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
    unless frame == query.value do throw .invalidScope
    let some [binder] := frame.quantifiedArguments? | throw .invalidScope
    let some [criterion] := frame.quantityBindings? | throw .invalidScope
    return binder.quantifier.value.observe facts.candidates facts.complete
      (facts.membership binder) (fun member =>
        match facts.observe criterion member with
        | none => .undetermined
        | some observation => criterion.criterion.value.assessFor member observation.sample observation.finding)

/-- The report concerns the stated scope of an actual measured predicate.
The selected case's observed subject and qualification facts are separate
from the number and unit stated by the law. -/
structure QualifiedMeasureCase where
  scope : FactStatus
  subject : SourceBinding (Option ObjectId) → FactStatus
  qualifierRole : Option UD.DepRel := none
  qualification : QualifiedNominalSelectionCase

structure QualifiedMeasureReport where
  subject : SourceBinding (Option ObjectId)
  quantifier : SourceBinding ScopeQuantifier
  measurement : SourceMeasuredNominal
  applicability : FactStatus
  deriving BEq

private def QualifiedMeasureCase.assess (facts : QualifiedMeasureCase)
    (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Except ConditionError QualifiedMeasureReport := do
  let some subject := frame.argumentAt? .nsubj | throw .invalidScope
  let [owner] := subject.bindings | throw .invalidScope
  let [geometry] := subject.nominalStructure | throw .invalidScope
  let some [binder] := frame.quantifiedArguments? | throw .invalidScope
  unless binder.role == .nsubj && binder.domain == owner do throw .invalidScope
  let some member := frame.nominalHead | throw .invalidScope
  let some measurement := NominalProjection.project (Value := SourceMeasuredNominal) [member] | throw .invalidScope
  let status ← match facts.qualifierRole with
    | none => do
      -- No stated qualification may silently disappear in this view.
      unless geometry.attachments.all (fun edge =>
        edge.appositionScope.isSome ||
        (edge.role == .det && edge.governed == some owner &&
          (match edge.facet with
          | some (.bound b) => b.source == binder.quantifier.source
          | _ => false))) do throw .invalidScope
      pure FactStatus.established
    | some role => do
      let paths := geometry.dependentAddresses role
      if paths.isEmpty then
        -- The selected edition can state an unrestricted subject. Only
        -- an actual absence of other restrictive source edges permits this.
        unless geometry.resolution == .complete && geometry.attachments.all (fun edge =>
          edge.appositionScope.isSome ||
          (edge.role == .det && edge.governed == some owner &&
            (match edge.facet with
            | some (.bound b) => b.source == binder.quantifier.source
            | _ => false))) do throw .invalidScope
        pure FactStatus.established
      else
        let some alternatives := tree.qualifiedAlternatives? subject owner role | throw .invalidScope
        let cases ← alternatives.mapM (facts.qualification.assess tree)
        pure (FactStatus.any (cases.map QualifiedNominalSelectionReport.status))
  return ⟨owner,binder.quantifier,measurement,(facts.scope.and (facts.subject owner)).and status⟩

/-- Read an actual selected clause without a redundant author function,
using the same case evaluator as an independently named source query. -/
def ClauseTree.qualifiedMeasureAt (tree : ClauseTree Component) (path : GornAddress)
    (facts : QualifiedMeasureCase) : Except ConditionError QualifiedMeasureReport := do
  let some frame := tree.predicateFrameAt? path | throw .invalidScope
  facts.assess tree frame

/-- Select one actual applicable statement among the caller's already
selected edition trees. A missing edition contributes no sentence, but a
failed or unknown observation must not be erased to manufacture uniqueness. -/
def QualifiedMeasureCase.select (facts : QualifiedMeasureCase)
    (selected : List (Option (ClauseTree Component))) : Option QualifiedMeasureReport := do
  let reports ← (selected.filterMap id).mapM (fun tree =>
    (tree.qualifiedMeasureAt ⟨[]⟩ facts).toOption)
  guard (reports.all (fun report => report.applicability != .undetermined))
  let [actual] := reports.filter (·.applicability == .established) | none
  return actual

/-- A law article supplies its actual selected source occurrences. Do not
reconstruct a list of historical sentence queries at a citing author. -/
def QualifiedMeasureCase.selectNative (facts : QualifiedMeasureCase)
    (sources : List NativeSentenceSource) : Option QualifiedMeasureReport := do
  guard (sources.all (fun source => source.hasSelectedProvision && source.tree.matchesReading source.reading))
  facts.select (sources.map (fun source => some source.tree))

/-- For a selected article, inspect only root nominal predications that can
state a quantity. A definitely verbal sentence is unrelated; a candidate
nominal root with an unresolved actual measurement never silently supplies
another legal source. The selected quantity identity comes from the actual
comparison endpoint, not an authored list of sentence names. -/
private def SourceQuery.quantityReport (source : NativeSentenceSource)
    (quantity : ObjectId) (facts : QualifiedMeasureCase) :
    Option (Option QualifiedMeasureReport) := do
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading)
  let roots := source.tree.children.filter (fun child =>
    child.value.cat.dependency.isNone && child.value.cat.isNominalConstituent &&
      (match child.value with | .phrase _ .adjunction => false | _ => true))
  if roots.isEmpty || source.tree.children.any (fun child =>
      child.value.cat.dependency.isNone && [some (.lex .VERB),some (.lex .ADP)].contains child.value.cat.linguistic &&
        (match child.value with | .phrase _ .adjunction => false | _ => true)) then
    return none
  -- A native nominal candidate is checked before reading its head identity.
  let frame ← source.tree.predicateFrameAt? ⟨[]⟩
  let member ← frame.nominalHead
  let head ← member.headBinding
  if head.value != some quantity then return none
  return some (← (facts.assess source.tree frame).toOption)

def QualifiedMeasureCase.selectNativeQuantity (facts : QualifiedMeasureCase)
    (sources : List NativeSentenceSource) (quantity : ObjectId) : Option QualifiedMeasureReport := do
  let reports ← sources.mapM (fun source => source.quantityReport quantity facts)
  let candidates := reports.filterMap id
  guard (candidates.all (fun report => report.applicability != .undetermined))
  let [actual] := candidates.filter (·.applicability == .established) | none
  return actual

/-- A case whose evidence concerns one concrete predicate and argument
may use the declared status only on that actual role. Other qualifications
remain unresolved rather than being implicitly established. -/
def QualifiedMeasureCase.forObservedPredicate (subject : ObjectRef) (kind action operand : ObjectId)
    (qualifierRole argumentRole : UD.DepRel) (observation : FactStatus) : QualifiedMeasureCase where
  scope := .established
  subject binding := FactStatus.ofBool (binding.reference? == some subject)
  qualifierRole := some qualifierRole
  qualification := QualifiedNominalSelectionCase.forObservedPredicate kind action operand argumentRole observation

instance : SourceQueryEvaluation SourcePredicateFrame QualifiedMeasureCase
    (Except ConditionError QualifiedMeasureReport) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

/-- The one construed comparison operator appears at the actual predicate
head. The same projection serves exact boundaries and measured endpoints. -/
def SourcePredicateFrame.numericOperation? (frame : SourcePredicateFrame) :
    Option (SourceBinding (NumericComparison true true)) :=
  frame.headBinding.bind fun binding => binding.projectMeaning? fun meaning => match meaning with
    | .numericComparison op => some op
    | _ => none

/-- An exact bound stated in the native quantity argument and its actual
counting context. A unit-only nominal need not invent a legal object. -/
structure SourceNumericBoundary where
  operation : SourceBinding (NumericComparison true true)
  measure : SourceExactMeasure
  contexts : List SourcePredicateFrame
  modality : SourceBinding NKind
  deriving BEq

/-- Construct the existing exact quantity criterion from the actual source
number, unit and comparator, with the independently verified counting basis. -/
def SourceNumericBoundary.criterion (boundary : SourceNumericBoundary)
    (basis : CnLaw.Semantics.ComparisonConditions.Basis) : QuantityCriterion :=
  .exact ⟨boundary.operation.value,boundary.measure.magnitude.value,boundary.measure.unit.value,basis⟩

/-- A valid sample in the same case, unit and basis computes exactly the
typed source comparison; no second numerical rule is introduced. -/
theorem SourceNumericBoundary.assessExact (boundary : SourceNumericBoundary)
    (basis : CnLaw.Semantics.ComparisonConditions.Basis) (amount : Nat)
    (caseKey : String) (nonempty : caseKey.isEmpty = false) :
    (boundary.criterion basis).assessFor caseKey
      ⟨amount,boundary.measure.unit.value,basis,caseKey⟩ none =
        FactStatus.ofBool (boundary.operation.value.test amount boundary.measure.magnitude.value) := by
  simp [criterion,QuantityCriterion.assessFor,nonempty,
    CnLaw.Semantics.ComparisonConditions.assessQuantity,
    QuantityCriterion.unit, QuantityCriterion.basis,
    CnLaw.Semantics.ComparisonConditions.Bound.holds]

/-- A sample owned by a different case cannot satisfy the native boundary. -/
theorem SourceNumericBoundary.otherCase (boundary : SourceNumericBoundary)
    (basis : CnLaw.Semantics.ComparisonConditions.Basis) (caseKey : String)
    (sample : QuantitySample) (other : sample.caseKey ≠ caseKey) :
    (boundary.criterion basis).assessFor caseKey sample none = .undetermined :=
  QuantityCriterion.assessFor_other_case _ _ _ _ other

def ClauseTree.numericBoundaryFor? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (quantityRole : UD.DepRel) :
    Option SourceNumericBoundary := do
  tree.unconditionedNativeFrame? frame
  let operation ← frame.numericOperation?
  let modality ← frame.modalityBinding?
  let quantity ← frame.argumentAt? quantityRole
  let [member] := quantity.nominalStructure | none
  let [measure] ← member.exactMeasures? | none
  let contexts ← (frame.arguments.filter (·.role == .advcl)).mapM fun arg =>
    tree.predicateExtentFrames? arg.source false
  return ⟨operation,measure,contexts.flatten,modality⟩

/-- The actual member, legal comparator and stated unit/count are native
source values. The observation supplies only this case's own sample and the
verified counting convention of its actual context. -/
structure NumericMemberBoundCase where
  participant : ObjectRef
  participantRole : UD.DepRel := .nsubj
  quantityRole : UD.DepRel := .obj
  caseKey : String
  sample : QuantitySample
  observeParticipant : SourceNominalMember → FactStatus
  observeBasis : SourceNominalMember → List SourcePredicateFrame →
    Option CnLaw.Semantics.ComparisonConditions.Basis

structure NumericMemberBoundReport where
  participant : SourceBinding (Option ObjectId)
  boundary : SourceNumericBoundary
  criterion : Option QuantityCriterion
  status : FactStatus

def NumericMemberBoundCase.assess (facts : NumericMemberBoundCase)
    (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Except ConditionError (Option NumericMemberBoundReport) := do
  let some argument := frame.argumentAt? facts.participantRole | throw .invalidScope
  let members := argument.nominalStructure.filter (fun member =>
    member.headBinding.bind SourceBinding.reference? == some facts.participant)
  let member ← match members with
    | [] => return none
    | [member] => pure member
    | _ => throw .invalidScope
  let some participant := member.headBinding | throw .invalidScope
  let some boundary := tree.numericBoundaryFor? frame facts.quantityRole | throw .invalidScope
  let criterion := (facts.observeBasis member boundary.contexts).map boundary.criterion
  let status := facts.observeParticipant member |>.and
    ((criterion.map (fun c => c.assessFor facts.caseKey facts.sample none)).getD .undetermined)
  return some ⟨participant,boundary,criterion,status⟩

instance : SourceQueryEvaluation SourcePredicateFrame NumericMemberBoundCase
    (Except ConditionError (Option NumericMemberBoundReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

/-- Compare two actual quantified quantities; each endpoint retains its
nominal head, owner and determiner. No author-provided positional list. -/
structure SourceMeasureEndpoint where
  quantity : SourceBinding (Option ObjectId)
  owner : SourceBinding (Option ObjectId)
  quantifier : SourceBinding ScopeQuantifier
  deriving BEq

structure SourceMeasureComparison where
  first : SourceMeasureEndpoint
  second : SourceMeasureEndpoint
  operation : SourceBinding (NumericComparison true true)
  qualification : Option (SourceBinding (Option ObjectId))
  deriving BEq

private def SourcePredicateFrame.measureEndpoints? (frame : SourcePredicateFrame)
    (role : UD.DepRel) : Option (List SourceMeasureEndpoint) := do
  let argument ← frame.argumentAt? role
  let [geometry] := argument.nominalStructure | none
  let some quantity := geometry.headBinding | none
  let owners ← (geometry.ownersAtChecked quantity .nmod).toOption
  guard (!owners.isEmpty)
  let binders ← frame.quantifiedArguments?
  let [binder] := binders.filter (fun b => b.role == role && b.domain == quantity) | none
  return owners.map fun owner => ⟨quantity,owner,binder.quantifier⟩

/-- One comparison source has independent endpoints and a single operator.
An explicitly selected owner from a coordinated source group must be unique;
the other endpoint and qualification remain independently source-checked. -/
def SourcePredicateFrame.measureComparisonFor? (frame : SourcePredicateFrame)
    (selected : Option ObjectRef := none) : Option SourceMeasureComparison := do
  guard (frame.arguments.length == 2)
  let left ← frame.measureEndpoints? .nsubj
  let [first] := left.filter (fun e => selected.all (fun ref => e.owner.reference? == some ref)) | none
  let [second] ← frame.measureEndpoints? .obl | none
  let operation ← frame.numericOperation?
  let right ← frame.argumentAt? .obl
  let [geometry] := right.nominalStructure | none
  let qualification ← (geometry.ownerAlongChecked [.nmod,.amod]).toOption
  return ⟨first,second,operation,qualification⟩

/-- Unselected comparison is still required to have unique endpoints. -/
def SourcePredicateFrame.measureComparison? (frame : SourcePredicateFrame) :
    Option SourceMeasureComparison :=
  frame.measureComparisonFor?

structure QualifiedMeasureComparisonCase where
  firstOwner : ObjectRef
  sources : List NativeSentenceSource
  qualifierRole : Option UD.DepRel := some .nmod
  qualification : QualifiedNominalSelectionCase
  magnitude : Nat
  unit : CnLaw.Semantics.ComparisonConditions.Unit

def QualifiedMeasureComparisonCase.assess (facts : QualifiedMeasureComparisonCase)
    (comparison : SourceMeasureComparison) : Option Bool := do
  guard (comparison.first.owner.reference? == some facts.firstOwner)
  let other ← comparison.second.owner.reference?
  let quantity ← comparison.second.quantity.value
  let case : QualifiedMeasureCase :=
    ⟨.established, fun bound => FactStatus.ofBool (bound.reference? == some other),
      facts.qualifierRole, facts.qualification⟩
  let actual ← case.selectNativeQuantity facts.sources quantity
  guard (comparison.first.quantifier.value == actual.quantifier.value &&
    comparison.second.quantifier.value == actual.quantifier.value &&
    comparison.first.quantity.value.isSome &&
    comparison.first.quantity.value == actual.measurement.head.value &&
    comparison.second.quantity.value == actual.measurement.head.value)
  let [measure] := actual.measurement.measures | none
  guard (measure.unit.value == facts.unit)
  return comparison.operation.value.test facts.magnitude measure.magnitude.value

/-- A same-instrument comparison uses the requested actual edition, not an
author-maintained list of history. Dated foreign-source evidence must be
supplied under its separately verified operative window. -/
def QualifiedMeasureComparisonCase.evaluate (facts : QualifiedMeasureComparisonCase)
    (query : SourceQuery Component SourcePredicateFrame) : Option Bool := do
  let frame ← query.validatedPredicateFrame.toOption
  let comparison ← frame.measureComparisonFor? (some facts.firstOwner)
  guard (facts.sources.all fun source =>
    source.reading.source.provision.law == query.reading.source.provision.law &&
    source.reading.source.provision.edition == query.reading.source.provision.edition)
  facts.assess comparison

/-- Case-side roles are named observation roles. The legal relationship,
both legal kinds and both quantified measurements come from the source. -/
structure DatedMeasureComparisonCase (Instant : Type) where
  comparison : QualifiedMeasureComparisonCase
  evidence : RelationClaims.EvidenceAt Instant
  first : ObjectId
  second : ObjectId
  place : ObjectId
  placeKind : ObjectRef
  firstRole : ObjectId
  secondRole : ObjectId
  placeRole : ObjectId

def DatedMeasureComparisonCase.evaluate [LT Instant]
    [DecidableRel ((· < ·) : Instant → Instant → Prop)]
    [DecidableEq Edition] [Hashable Edition]
    (facts : DatedMeasureComparisonCase Instant)
    (lookup : CnLaw.Edition.PreparedWindowLookup Edition Instant)
    (query : SourceQuery Component SourcePredicateFrame) : Option Bool := do
  let .registered instrument := query.reading.source.provision.law | none
  let ref : CnLaw.Edition.Reference := ⟨instrument,query.reading.source.provision.edition⟩
  let window ← lookup.windowForReference? ref
  guard (window.validInterval && decide (window.statusAt facts.evidence.instant = TemporalValidity.ValidityStatus.inForce))
  let frame ← query.validatedPredicateFrame.toOption
  let comparison ← frame.measureComparison?
  let first ← comparison.first.owner.reference?
  let second ← comparison.second.owner.reference?
  let qualification ← comparison.qualification.bind (·.value)
  guard (facts.evidence.classificationAt facts.first first == some true)
  guard (facts.evidence.classificationAt facts.second second == some true)
  guard (facts.evidence.classificationAt facts.place facts.placeKind == some true)
  guard ([facts.firstRole,facts.secondRole,facts.placeRole].eraseDups.length == 3)
  guard (facts.evidence.answer qualification [(facts.firstRole,facts.first),
    (facts.secondRole,facts.second),(facts.placeRole,facts.place)] == some true)
  facts.comparison.evaluate query

/-! A ratio uses actual source occurrences and the existing exact voting
    arithmetic. Neither a text pattern nor a count from a different
    population can supply the fraction or denominator. -/
open CnLaw.VotingThreshold

structure SourceRatioOperand where
  source : SourceBinding (Option ObjectId)
  threshold : RatioThreshold
  fraction : Option (SourceBinding RatioFraction)
  boundary : Option (SourceBinding ThresholdKind)
  numerator : Option (SourceBinding Nat) := none
  denominator : Option (SourceBinding Nat) := none
  relation : Option (SourceBinding RatioTokenRole) := none
  deriving BEq

private def SourceBinding.isRatioOperand (binding : SourceBinding (Option ObjectId)) : Bool :=
  match binding.meaning with
  | some (.ratioThreshold _) | some (.ratioFraction _) => true
  | _ => false

private def SourceBinding.magnitude? (binding : SourceBinding (Option ObjectId)) :
    Option (SourceBinding Nat) :=
  binding.projectMeaning? fun meaning => match meaning with
    | .quantityMagnitude value => some value
    | _ => none

private def SourceBinding.isDivisionMarker (binding : SourceBinding (Option ObjectId)) : Bool :=
  match binding.meaning with
  | some (.ratioRole .division) => true
  | _ => false

private def SourceNominalMember.hasDivisionMarker (geometry : SourceNominalMember) : Bool :=
  geometry.attachments.any fun edge => match edge.facet with
    | some (.bound binding) => binding.isDivisionMarker
    | _ => false

/-- The two real numbers of a compositional fraction are independently
bound to its actual numeric head and denominator. Its own typed case
marker identifies the fractional relationship; a generic number or
uninterpreted preposition cannot construct a legal ratio. -/
private def SourceNominalMember.decomposedFraction? (geometry : SourceNominalMember)
    (head : SourceBinding (Option ObjectId)) :
    Option (SourceBinding Nat × SourceBinding Nat × SourceBinding RatioTokenRole) := do
  let numerator ← head.magnitude?
  let owners ← (geometry.ownersAtChecked head .nmod).toOption
  let [denominator] := owners.filterMap SourceBinding.magnitude? | none
  let [source] := owners.filter (fun owner => owner.source == denominator.source) | none
  let markers ← (geometry.ownersAtChecked source .case).toOption
  let [marker] := markers | none
  let relation ← marker.projectMeaning? fun meaning => match meaning with
    | .ratioRole .division => some RatioTokenRole.division
    | _ => none
  return (numerator,denominator,relation)

/-- A ratio may be fused, a single interpreted fraction with a boundary,
or decomposed from its actual numerator, denominator and fractional
relation. All three use the same already resolved nominal geometry. -/
def SourceNominalMember.ratioOperand? (geometry : SourceNominalMember) :
    Option SourceRatioOperand := do
  guard (geometry.resolution == .complete)
  let root ← geometry.headBinding
  let modifiers ← (geometry.ownersAtChecked root .nummod).toOption
  let candidates := root :: modifiers
  let [actual] := candidates.filter (fun candidate => candidate.isRatioOperand ||
    geometry.hasDivisionMarker && candidate.magnitude?.isSome) | none
  let operators ← (geometry.ownersAtChecked actual .advmod).toOption
  guard (geometry.attachments.all fun edge => match edge.facet with
    | some (.bound binding) =>
      match binding.meaning with
      | some (.ratioBoundary _) => edge.governed == some actual && edge.role == .advmod
      | _ => true
    | _ => true)
  if let some (.ratioThreshold threshold) := actual.meaning then
    guard (threshold.valid && operators.isEmpty && !geometry.hasDivisionMarker)
    return { source := actual, threshold := threshold, fraction := none, boundary := none }
  let [operator] := operators | none
  let boundary ← operator.projectMeaning? fun meaning => match meaning with
    | .ratioBoundary value => some value
    | _ => none
  if let some fraction := actual.projectMeaning? (fun meaning => match meaning with
      | .ratioFraction value => some value
      | _ => none) then
    guard (!geometry.hasDivisionMarker)
    let threshold := fraction.value.withBoundary boundary.value
    guard threshold.valid
    return { source := actual, threshold := threshold, fraction := some fraction, boundary := some boundary }
  let (numerator,denominator,relation) ← geometry.decomposedFraction? actual
  -- Every typed fractional marker belongs to the selected denominator,
  -- not an arbitrary neighboring quantity or another conjunct.
  guard (geometry.attachments.all fun edge => match edge.facet with
    | some (.bound binding) =>
      !binding.isDivisionMarker || (edge.role == .case && edge.governedSource == denominator.source &&
        binding.source == relation.source)
    | _ => true)
  let fraction : RatioFraction := { numerator := numerator.value, denominator := denominator.value }
  let threshold := fraction.withBoundary boundary.value
  guard threshold.valid
  return {
    source := actual
    threshold := threshold
    fraction := none
    boundary := some boundary
    numerator := some numerator
    denominator := some denominator
    relation := some relation }

structure SourceRatioCriterion where
  operand : SourceRatioOperand
  domain : SourceBinding (Option ObjectId)
  base : Option (SourceBinding DenominatorBase)
  deriving BEq

/-- A grammatical ratio modifier may restrict its own population or a
separately stated denominator nominal. The latter is read through the same
checked owner edges. An expressed total/present scope has exact provenance. -/
def SourceNominalMember.ratioCriterion? (geometry : SourceNominalMember)
    (domainRole : Option UD.DepRel) : Option SourceRatioCriterion := do
  let root ← geometry.headBinding
  let operand ← geometry.ratioOperand?
  let domain : SourceBinding (Option ObjectId) ← match domainRole with
    | none => some root
    | some role => do
        let owners ← (geometry.ownersAtChecked root role).toOption
        let [domain] := owners.filter (fun owner =>
          operand.denominator.all (fun denominator => denominator.source != owner.source)) | none
        pure domain
  guard domain.reference?.isSome
  let markers ← (geometry.ownersAtChecked domain .det).toOption
  guard (geometry.attachments.all fun edge => match edge.facet with
    | some (.bound binding) =>
      match binding.meaning with
      | some (.denominatorBase _) => edge.governed == some domain && edge.role == .det
      | _ => true
    | _ => true)
  let bases := markers.filterMap fun marker =>
    marker.projectMeaning? fun meaning => match meaning with
      | .denominatorBase base => some base
      | .quantifier .universal => some .totalEligible
      | _ => none
  let base ← match markers,bases with
    | [],[] => some none
    | [_],[base] => some (some base)
    | _,_ => none
  return ⟨operand,domain,base⟩

structure RatioCountSample where
  caseKey : String
  count : Nat
  total : Nat

/-- Counting/proposal thresholds do not manufacture a vote or its quorum.
The supplied population must describe the actual domain. An independently
stated denominator policy is checked, never guessed from the number. -/
structure NativeRatioCountCase where
  predicate : Option ObjectId := none
  role : UD.DepRel
  domainRole : Option UD.DepRel := none
  domain : ObjectRef
  caseKey : String
  base : Option DenominatorBase := none
  observe : SourcePredicateFrame → SourceRatioCriterion → Option RatioCountSample

/-- Each actual member declares its own ratio intent. A malformed ratio
is not the same as an independently unquantified institution. -/
private def SourceNominalMember.ratioSelection? (member : SourceNominalMember)
    (domainRole : Option UD.DepRel) : Option (Option SourceRatioCriterion) := do
  let candidates := member.headBinding.toList ++ member.attachments.filterMap (fun edge => do
    guard edge.appositionScope.isNone
    let some (.bound binding) := edge.facet | none
    return binding)
  let intended := candidates.any (fun binding => binding.isRatioOperand ||
    (match binding.meaning with | some (.ratioBoundary _) | some (.ratioRole _) => true | _ => false))
  if intended then return some (← member.ratioCriterion? domainRole)
  return none

/-- A coordinated argument may have a ratio on only one member (e.g.
an institutional route OR a membership threshold). Every actual ratio
candidate must resolve, while independently unquantified members do not
inherit that ratio. -/
def SourcePredicateFrame.ratioCriteria? (frame : SourcePredicateFrame)
    (role : UD.DepRel) (domainRole : Option UD.DepRel) : Option (List SourceRatioCriterion) := do
  let argument ← frame.argumentAt? role
  return (← argument.nominalStructure.mapM (·.ratioSelection? domainRole)).filterMap id

def SourcePredicateFrame.ratioCriterionFor? (frame : SourcePredicateFrame)
    (role : UD.DepRel) (domainRole : Option UD.DepRel) : Option SourceRatioCriterion := do
  let [criterion] ← frame.ratioCriteria? role domainRole | none
  return criterion

def SourcePredicateFrame.ratioForDomain? (frame : SourcePredicateFrame)
    (role : UD.DepRel) (domainRole : Option UD.DepRel) (domain : ObjectRef) :
    Option SourceRatioCriterion := do
  let criteria ← frame.ratioCriteria? role domainRole
  let [criterion] := criteria.filter (fun criterion => criterion.domain.reference? == some domain) | none
  return criterion

private def NativeRatioCountCase.criterionStatus (facts : NativeRatioCountCase)
    (frame : SourcePredicateFrame) (criterion : SourceRatioCriterion) : FactStatus :=
  if criterion.domain.reference? != some facts.domain || criterion.base.map (·.value) != facts.base then
    .undetermined
  else match facts.observe frame criterion with
    | none => .undetermined
    | some sample =>
      if facts.caseKey.isEmpty || sample.caseKey != facts.caseKey then .undetermined
      else criterion.operand.threshold.status (some (sample.count,sample.total))

def NativeRatioCountCase.assess (facts : NativeRatioCountCase)
    (frame : SourcePredicateFrame) : Option FactStatus := do
  guard (facts.predicate.all (fun action => frame.predicate == some action))
  let criterion ← frame.ratioForDomain? facts.role facts.domainRole facts.domain
  guard (criterion.base.map (·.value) == facts.base)
  return facts.criterionStatus frame criterion

/-- Resolve the actual ratio and unquantified members once, then apply their
independently observed statuses to the shared native choice geometry.  A
malformed ratio is still an error, not an unquantified alternative. -/
def SourcePredicateFrame.ratioChoice? (frame : SourcePredicateFrame)
    (role : UD.DepRel) (domainRole : Option UD.DepRel)
    (observeRatio : SourceRatioCriterion → FactStatus)
    (observeAlternative : SourceNominalMember → FactStatus) : Option FactStatus := do
  let argument ← frame.argumentAt? role
  SourceNominalMember.evaluateChoice? argument.nominalStructure fun member => do
    let criterion ← member.ratioSelection? domainRole
    if let some actual := criterion then return observeRatio actual
    return observeAlternative member

/-- Evaluate an explicitly marked actual nominal choice, using the same
criterion/evidence evaluator for its quantified branches. Other actual
members require their own same-case observations, never a guessed count. -/
def NativeRatioCountCase.assessChoice (facts : NativeRatioCountCase)
    (frame : SourcePredicateFrame)
    (observeAlternative : SourcePredicateFrame → SourceNominalMember → Option SourceCaseFactSample) :
    Option FactStatus := do
  guard (facts.predicate.all (fun action => frame.predicate == some action))
  frame.ratioChoice? facts.role facts.domainRole (facts.criterionStatus frame) fun member =>
    match observeAlternative frame member with
    | none => .undetermined
    | some observation =>
      if facts.caseKey.isEmpty || observation.caseKey != facts.caseKey ||
          observation.source != member.headSource then .undetermined
      else observation.status

/-- Case evaluation is anchored to the actual edition and immutable source
frame; a substituted frame or wrong interpretation is rejected. -/
def NativeRatioCountCase.evaluateChoice (facts : NativeRatioCountCase)
    (query : SourceQuery Component SourcePredicateFrame)
    (observeAlternative : SourcePredicateFrame → SourceNominalMember → Option SourceCaseFactSample) :
    Option FactStatus := do
  let frame ← query.validatedPredicateFrame.toOption
  facts.assessChoice frame observeAlternative

instance : SourceQueryEvaluation SourcePredicateFrame NativeRatioCountCase (Option FactStatus) where
  localOccurrence := true
  evaluate query facts := do
    let frame ← query.validatedPredicateFrame.toOption
    facts.assess frame

instance : SourceQueryEvaluation (List SourcePredicateFrame) NativeRatioCountCase (Option FactStatus) where
  localOccurrence := true
  evaluate query facts := do
    let frames ← query.validatedPredicateFrames.toOption
    let [frame] := frames.filter (fun frame =>
      facts.predicate.all (fun action => frame.predicate == some action)) | none
    facts.assess frame

/-- Approval threshold only. Other independent quorum or authority
conditions still require their own source and case evidence. -/
def SourceRatioCriterion.approvalStatus (criterion : SourceRatioCriterion)
    (tally : Tally) : FactStatus :=
  if tally.excluded != 0 then .undetermined else
  match criterion.base with
  | none => .undetermined
  | some base =>
    let rule : VoteRule := {
      quorum := none
      approval := criterion.operand.threshold
      approvalBase := base.value }
    match evaluateVote rule tally with
    | some .approved => .established
    | some .rejected => .negated
    | _ => .undetermined

/-- An observed tally belongs to one motion. Unknown excluded voters are
not filled by the numerical evaluator's default zero. -/
structure RatioTallySample where
  caseKey : String
  total : Nat
  excluded : Option Nat
  present : Nat
  yes : Nat

def RatioTallySample.tally? (sample : RatioTallySample) : Option Tally := do
  let excluded ← sample.excluded
  return { total := sample.total, excluded := excluded, present := sample.present, yes := sample.yes }

/-- The same native ratio selection is used for a voting tally, rather
than a second grammatical parser. The observation callback can verify the
actual governing act, institution, denominator and motion. -/
structure NativeRatioApprovalCase where
  predicate : Option ObjectId := none
  role : UD.DepRel
  domainRole : Option UD.DepRel := none
  domain : ObjectRef
  base : DenominatorBase
  caseKey : String
  observe : SourcePredicateFrame → SourceRatioCriterion → Option RatioTallySample

def NativeRatioApprovalCase.assess (facts : NativeRatioApprovalCase)
    (frame : SourcePredicateFrame) : Option FactStatus := do
  guard (facts.predicate.all (fun action => frame.predicate == some action))
  let criterion ← frame.ratioForDomain? facts.role facts.domainRole facts.domain
  guard (criterion.base.map (·.value) == some facts.base)
  let some sample := facts.observe frame criterion | return .undetermined
  if facts.caseKey.isEmpty || sample.caseKey != facts.caseKey then return .undetermined
  let some tally := sample.tally? | return .undetermined
  return criterion.approvalStatus tally

instance : SourceQueryEvaluation SourcePredicateFrame NativeRatioApprovalCase (Option FactStatus) where
  localOccurrence := true
  evaluate query facts := do
    let frame ← query.validatedPredicateFrame.toOption
    facts.assess frame

instance : SourceQueryEvaluation (List SourcePredicateFrame) NativeRatioApprovalCase (Option FactStatus) where
  localOccurrence := true
  evaluate query facts := do
    let frames ← query.validatedPredicateFrames.toOption
    let [frame] := frames.filter (fun frame =>
      facts.predicate.all (fun action => frame.predicate == some action)) | none
    facts.assess frame

end CnLaw.Syntax
