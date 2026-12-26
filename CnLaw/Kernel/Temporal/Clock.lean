import CnLaw.Kernel.Temporal.TemporalValidity

namespace CnLaw.TemporalValidity

/-- Source precision is independent of the ordered timestamp. The clock's basis
must identify the legal timeline; a timezone conversion is supplied by that
clock, never inferred from an edition name. -/
inductive SubdayPrecision where
  | hour | minute | second | fractionalSecond
  deriving DecidableEq, Repr

/-- A date-only boundary remains a date, not an invented midnight timestamp.
For an exact boundary `tick` is the clock's normalized position within the
legal day (including any offset/disambiguation required by its time basis). -/
inductive LegalBoundary (basis : String) where
  | date (day : Day)
  | timed (day : Day) (tick : Nat) (precision : SubdayPrecision)
  deriving DecidableEq, Repr

namespace LegalBoundary

def legalDay : LegalBoundary basis → Day
  | .date d | .timed d _ _ => d

def position : LegalBoundary basis → Option Nat
  | .date _ => none
  | .timed _ tick _ => some tick

/-- The source's precision is metadata, not an additional ordering dimension. -/
def before (a b : LegalBoundary basis) : Bool :=
  if a.legalDay < b.legalDay then true
  else if a.legalDay == b.legalDay then
    match a.position, b.position with
    | none, some _ => true
    | some x, some y => x < y
    | _, _ => false
  else false

instance : LT (LegalBoundary basis) := ⟨fun a b => a.before b = true⟩
instance : DecidableRel ((· < ·) : LegalBoundary basis → LegalBoundary basis → Prop) :=
  fun a b => inferInstanceAs (Decidable (a.before b = true))

end LegalBoundary

/-- The caller supplies a common temporal basis and the legal-day projection.
An exact-only coordinate may decline to represent date-only evidence. -/
class BoundaryClock (Time : Type) where
  basis : String
  legalDay : Time → Day
  dateBoundary? : Day → Option Time

abbrev BoundaryClock.days : BoundaryClock Day := ⟨"legal day", id, some⟩

abbrev BoundaryClock.legal (basis : String) : BoundaryClock (LegalBoundary basis) :=
  ⟨basis, LegalBoundary.legalDay, fun d => some (.date d)⟩

instance : BoundaryClock Day := BoundaryClock.days

instance : BoundaryClock (LegalBoundary basis) := BoundaryClock.legal basis

def BoundaryClock.dayWindow (clock : BoundaryClock Time) (w : ProvisionWindow Time) : ProvisionWindow :=
  ⟨w.scope, clock.legalDay w.begins, w.ending.map (fun (stop, reason) => (clock.legalDay stop, reason))⟩

def BoundaryClock.dateWindow? (clock : BoundaryClock Time) (w : ProvisionWindow) :
    Option (ProvisionWindow Time) := do
  let start ← clock.dateBoundary? w.begins
  guard (clock.legalDay start == w.begins)
  let ending ← match w.ending with
    | none => some none
    | some (d, reason) => do
      let stop ← clock.dateBoundary? d
      guard (clock.legalDay stop == d)
      some (some (stop, reason))
  return ⟨w.scope, start, ending⟩

end CnLaw.TemporalValidity
