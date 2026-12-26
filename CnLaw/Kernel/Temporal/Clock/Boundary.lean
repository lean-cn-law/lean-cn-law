import CnLaw.Kernel.Source.Basic

namespace CnLaw.TemporalValidity

/-- Chronologically sortable, already validated YYYYMMDD keys. -/
abbrev Day := Nat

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

/-- Interpret a case instant on an explicitly identified legal timeline.
A date observation is distinct from an unavailable clock normalization. The
legacy legal-day projection remains the default only for that basis. -/
structure EditionClock (Instant : Type u) where
  legalDay : Instant → Day
  boundaryAt? : (basis : String) → Instant → Option (LegalBoundary basis) :=
    fun basis instant => if basis == "legal day" then some (.date (legalDay instant)) else none

def dateClock : EditionClock Day := { legalDay := id }

/-- The caller supplies a common temporal basis and the legal-day projection.
An exact-only coordinate may decline to represent date-only evidence. -/
class BoundaryClock (Time : Type) where
  basis : String
  legalDay : Time → Day
  dateBoundary? : Day → Option Time
  evidenceBoundary? : Time → Option (LegalBoundary basis) := fun _ => none
  pointFromBoundary? : LegalBoundary basis → Option Time := fun _ => none

abbrev BoundaryClock.days : BoundaryClock Day :=
  { basis := "legal day", legalDay := id, dateBoundary? := some,
    evidenceBoundary? := fun d => some (.date d), pointFromBoundary? := fun p => some p.legalDay }

abbrev BoundaryClock.legal (basis : String) : BoundaryClock (LegalBoundary basis) :=
  { basis := basis, legalDay := LegalBoundary.legalDay, dateBoundary? := fun d => some (.date d),
    evidenceBoundary? := some, pointFromBoundary? := some }

/-- Two source boundaries may refer to one normalized point with different
precision metadata. Preserve exact source equality; otherwise require the
explicit clock to agree on both legal days and positions, and reject any
contradictory strict ordering. An unavailable normalization is not evidence. -/
def BoundaryClock.coincident [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (clock : BoundaryClock Time) (a b : Time) : Bool :=
  if a == b then true
  else if clock.basis.isEmpty then false
  else match clock.evidenceBoundary? a, clock.evidenceBoundary? b with
    | some x, some y => x.legalDay == clock.legalDay a &&
        y.legalDay == clock.legalDay b && x.legalDay == y.legalDay &&
        x.position == y.position && !(a < b) && !(b < a)
    | _, _ => false

instance : BoundaryClock Day := BoundaryClock.days

instance : BoundaryClock (LegalBoundary basis) := BoundaryClock.legal basis

end CnLaw.TemporalValidity
