import CnLaw.Kernel.Syntax.Query.SourceQueries.Bindings

/-! Stable source geometry projections for exact measured nominal phrases.
Runtime factual observations remain in Quantifiers. -/
namespace CnLaw.Syntax
open CnLaw.Objects

/-- A written exact measure preserves the two distinct source occurrences.
The unit and magnitude are separately supplied lexical meanings, not an
authored tuple or an externally supplied truth value. -/
structure SourceExactMeasure where
  magnitude : SourceBinding Nat
  unit : SourceBinding CnLaw.Semantics.ComparisonConditions.Unit
  deriving BEq

/-- Both exact and explicitly indefinite lexical amounts use these same
source occurrences and relation checks. This is not a numerical threshold. -/
structure SourceWrittenMeasure where
  amount : SourceBinding (Option ObjectId)
  unit : SourceBinding CnLaw.Semantics.ComparisonConditions.Unit
  deriving BEq

structure SourceIndefiniteMeasure where
  amount : SourceBinding CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality
  unit : SourceBinding CnLaw.Semantics.ComparisonConditions.Unit
  deriving BEq

private def isWrittenAmount (binding : SourceBinding (Option ObjectId)) : Bool :=
  match binding.meaning with
  | some (.quantityMagnitude _) | some (.indefiniteCardinality _) => true
  | _ => false

/-- Read a typed amount dependent of its actual counted unit from the
same resolved nominal edges. Duplicate, missing and foreign attachments
are rejected before selecting a typed numerical/indefinite projection. -/
private def SourceNominalMember.writtenMeasure? (member : SourceNominalMember)
    (unitBinding : SourceBinding (Option ObjectId)) : Option SourceWrittenMeasure := do
  guard (member.resolution == .complete)
  let unit ← unitBinding.projectMeaning? fun m => match m with
    | .quantityUnit u => some u
    | _ => none
  let [edge] := member.attachments.filter (fun e =>
    e.appositionScope.isNone && e.governedSource == unitBinding.source &&
      e.governed == some unitBinding) | none
  guard (edge.role == .nummod)
  let some (.bound binding) := edge.facet | none
  guard (isWrittenAmount binding)
  return ⟨binding, unit⟩

/-- One source traversal validates all amounts and units, including
nested measurements. The selected semantic meaning cannot manufacture
a missing source unit or take one from another member. -/
def SourceNominalMember.writtenMeasures? (member : SourceNominalMember) :
    Option (List SourceWrittenMeasure) := do
  guard (member.resolution != .unresolved)
  let candidates := member.headBinding.toList ++ member.attachments.filterMap (fun e => do
    guard e.appositionScope.isNone
    let some (.bound b) := e.facet | none
    return b)
  let units := candidates.eraseDups.filter (fun b => match b.meaning with
    | some (.quantityUnit _) => true
    | _ => false)
  let measures ← units.mapM member.writtenMeasure?
  let amounts := candidates.eraseDups.filter isWrittenAmount
  guard (amounts.all fun b => measures.any (fun m =>
    m.amount.source == b.source && m.amount.declaration == b.declaration))
  return measures

/-- Preserve the strict existing exact-measure contract: an indefinite
amount cannot discharge a request for an exact number. -/
def SourceNominalMember.exactMeasures? (member : SourceNominalMember) :
    Option (List SourceExactMeasure) := do
  let measures ← member.writtenMeasures?
  measures.mapM fun measure => do
    let magnitude ← measure.amount.projectMeaning? fun m => match m with
      | .quantityMagnitude n => some n
      | _ => none
    return ⟨magnitude, measure.unit⟩

/-- The independent lexical property of an explicitly unspecified
amount is not a bound and is never evaluated as a concrete number. -/
def SourceNominalMember.indefiniteMeasures? (member : SourceNominalMember) :
    Option (List SourceIndefiniteMeasure) := do
  let measures ← member.writtenMeasures?
  return measures.filterMap fun measure => do
    let amount ← measure.amount.projectMeaning? fun m => match m with
      | .indefiniteCardinality value => some value
      | _ => none
    return ⟨amount, measure.unit⟩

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

end CnLaw.Syntax
