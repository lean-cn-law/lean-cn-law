import Std.Data.TreeMap.Basic

/-! The same immutable ordered event sweep can index legal temporal
coordinates or registered source ordinals. The caller supplies validated
events; this layer does not decide legal validity or source authority. -/
namespace CnLaw.TemporalBoundary

structure Event (Value Time : Type) where
  boundary : Time
  ordinal : Nat
  value : Value
  begins : Bool

abbrev Boundaries (Value Time : Type) := Array (Time × Std.TreeMap Nat Value)

/-- Keep multiplicity and original ordinal ordering. Each distinct cut
uses a persistent balanced snapshot; untouched branches are shared. -/
def sweep [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (events : List (Event Value Time)) : Boundaries Value Time := Id.run do
  let orderedEvents := events.mergeSort (fun a b => !(b.boundary < a.boundary))
  let mut active : Std.TreeMap Nat Value := ∅
  let mut boundaries : Boundaries Value Time := #[]
  for event in orderedEvents do
    if event.begins then
      active := active.insert event.ordinal event.value
    else
      active := active.erase event.ordinal
    if boundaries.back?.any (fun row => !(row.1 < event.boundary) && !(event.boundary < row.1)) then
      boundaries := boundaries.pop
    boundaries := boundaries.push (event.boundary, active)
  return boundaries

/-- Existing logarithmic point selection over actual sorted boundaries. -/
def upperBound (boundaries : Boundaries Value Time)
    (atOrBefore : Time → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo >= hi then lo else
      let mid := lo + (hi - lo) / 2
      match boundaries[mid]? with
      | some row =>
        if atOrBefore row.1 then upperBound boundaries atOrBefore fuel (mid + 1) hi
        else upperBound boundaries atOrBefore fuel lo mid
      | none => lo

/-- An actual sparse run is bounded by the preceding and next cut.
Neither endpoint is synthesized by inspecting intervening versions. -/
structure Selection (Value Time : Type) where
  first : Option Time
  next : Option Time
  active : Std.TreeMap Nat Value

def selectionAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (boundaries : Boundaries Value Time) (point : Time) : Selection Value Time :=
  let stop := upperBound boundaries (fun boundary => !(point < boundary))
    boundaries.size 0 boundaries.size
  let prior := if stop == 0 then none else boundaries[stop - 1]?
  ⟨prior.map Prod.fst, boundaries[stop]?.map Prod.fst,
    (prior.map Prod.snd).getD ∅⟩

def activeSetAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (boundaries : Boundaries Value Time) (point : Time) : Std.TreeMap Nat Value :=
  (selectionAt boundaries point).active

end CnLaw.TemporalBoundary
