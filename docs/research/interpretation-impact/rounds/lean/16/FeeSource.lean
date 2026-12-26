namespace CnLaw.Semantics.PropertyOvercharge
inductive Evidence where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr, Inhabited
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown
def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown
def negate : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown
inductive ChargeKind where
  | scopeExpansion
  | rateIncrease
  | duplicate
  | ordinary
  | unknown
  deriving DecidableEq, Repr
inductive AdjustmentReading where
  | strict
  | existingTerm
  deriving DecidableEq, Repr
structure ChargeFacts where
  kind : ChargeKind := .unknown

  -- Violation of the contract or applicable mandatory
  -- law, regulation or departmental rule.
  contractBreach : Evidence := .unknown
  lawBreach : Evidence := .unknown
  regulationBreach : Evidence := .unknown
  departmentalRuleBreach : Evidence := .unknown

  -- Article 278 interface: lawful collective decision.
  -- No fabricated voting statistics.
  collectiveDecision : Evidence := .unknown

  -- Remaining applicable requirements for adjustment,
  -- including contractual and regulatory requirements.
  otherAdjustmentRequirements : Evidence := .unknown

  -- Independently established lawful implementation of
  -- an existing pricing term, not mere notice or payment.
  existingTermImplementation : Evidence := .unknown
  deriving Repr
def breach (f : ChargeFacts) : Evidence :=
  either f.contractBreach
    (either f.lawBreach
      (either f.regulationBreach f.departmentalRuleBreach))
def adjustmentAuthority
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match reading with
  | .strict => f.collectiveDecision
  | .existingTerm =>
      either f.collectiveDecision f.existingTermImplementation
def validAdjustment
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  both (negate (breach f))
    (both (adjustmentAuthority reading f)
      f.otherAdjustmentRequirements)
def illegalCharge
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match f.kind with
  | .scopeExpansion => breach f
  | .rateIncrease => negate (validAdjustment reading f)
  | .duplicate => breach f
  | .ordinary => .no
  | .unknown => .unknown
def lawfulIncrease : ChargeFacts := {
  kind := .rateIncrease
  contractBreach := .no
  lawBreach := .no
  regulationBreach := .no
  departmentalRuleBreach := .no
  collectiveDecision := .yes
  otherAdjustmentRequirements := .yes
  existingTermImplementation := .no
}
def unauthorizedIncrease : ChargeFacts :=
  { lawfulIncrease with collectiveDecision := .no }
end CnLaw.Semantics.PropertyOvercharge
namespace Fee
open CnLaw.Semantics.PropertyOvercharge
def D (f : ChargeFacts) := f.kind = .rateIncrease
def witness : ChargeFacts := { unauthorizedIncrease with existingTermImplementation := .yes }
end Fee
