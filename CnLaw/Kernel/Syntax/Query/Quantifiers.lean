import CnLaw.Kernel.Syntax.Query.SourceQueries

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

end CnLaw.Syntax
