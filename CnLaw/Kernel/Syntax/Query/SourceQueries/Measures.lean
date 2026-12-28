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

end CnLaw.Syntax
