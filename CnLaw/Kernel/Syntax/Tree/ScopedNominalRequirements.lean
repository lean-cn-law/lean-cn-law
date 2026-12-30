import CnLaw.Kernel.Temporal.Edition.Prepared.Application
import CnLaw.Kernel.Syntax.Tree.NominalEligibility

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.Quantitative
variable {E T : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Source validity, classification of the actual location, and the actual
relative propositions are independent evidence. -/
def LocativeCondition.applicability [DecidableEq T] [Hashable E] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)] (context : LocativeCondition s T)
    (windows : Edition.PreparedWindowLookup E T)
    (facts : Observations (DatedOccurrenceKey T)) : Except Failure FactStatus := do
  unless windows.referenceInForceAt s.ref context.event.instant do throw .wrongSource
  return context.conditions.evaluate (context.classification.read facts) facts

/-- The same selected predicate supplies its local subject member, quantity,
property and basis. They remain distinct observations of this concrete case. -/
structure ScopedNominalRequirements (s : Selected db key) (T : Type) where
  private mk ::
  location : LocativeCondition s T
  member : NominalMemberDemand (DatedOccurrenceKey T)
  quantity : QualifiedQuantityDemand (DatedOccurrenceKey T)
  property : LocalPropertyDemand T
  basis : FactKey (DatedOccurrenceKey T)

def PredicateContent.scopedNominalRequirements (frame : PredicateContent s)
    (location : LocativeCondition s T) (member property : Cursor s)
    (subject object : ObjectId) : Except Failure (ScopedNominalRequirements s T) := do
  let some target := frame.object | throw .missingField
  unless target.node.start ≤ property.id && property.id ≤ target.id do throw .wrongSource
  return ⟨location,
    ← frame.nominalMemberDemand member location.event subject,
    ← frame.nominalQuantityDemand location.event subject,
    ← location.propertyDemand frame property object,
    ← frame.circumstantialBasisDemand location.event subject⟩

def ScopedNominalRequirements.evaluate [DecidableEq T] [Hashable E] [LT T]
    [DecidableRel ((· < ·) : T → T → Prop)] (req : ScopedNominalRequirements s T)
    (windows : Edition.PreparedWindowLookup E T)
    (basis : Basis) (facts : Observations (DatedOccurrenceKey T))
    (samples : List (FactKey (DatedOccurrenceKey T) × QuantitySample)) :
    Except Failure FactStatus := do
  let scope ← req.location.applicability windows facts
  unless scope == .established do return .undetermined
  let membership := req.member.membership.read facts
  -- A listed type is a known case category; absence of its membership
  -- evidence is not performance failure. A designated residual type has
  -- independent substantive scope evidence, so a negation matters.
  unless req.member.residual || membership == .established do return .undetermined
  return FactStatus.all [req.basis.read facts,req.property.evaluate facts,
    req.quantity.assess req.location.event.event.key basis samples,
    if req.member.residual then membership else .established]

end CnLaw.Syntax.Static
