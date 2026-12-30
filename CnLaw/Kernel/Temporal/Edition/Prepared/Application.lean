import CnLaw.Kernel.Temporal.Edition.Prepared

namespace CnLaw.Edition

/-- A selected archived reference is not proof of legal applicability at an
actual instant. Missing, inconsistent or out-of-force windows fail closed. -/
def PreparedWindowLookup.referenceInForceAt [DecidableEq α] [Hashable α]
    [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) (instant : Time) : Bool :=
  (lookup.windowForReference? ref).any fun window =>
    window.validInterval && decide (window.statusAt instant = TemporalValidity.ValidityStatus.inForce)

end CnLaw.Edition
