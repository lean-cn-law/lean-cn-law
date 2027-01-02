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

/-- Ordinal keys are input row positions, not identities or values. Each
actual closed window contributes its begin and exclusive end. -/
def closedEvents (rows : List Value) (bounds : Value → Nat × Nat) (base : Nat := 0) :
    List (Event Value Nat) :=
  (rows.zipIdx base).flatMap fun (value,key) =>
    [⟨(bounds value).1,key,value,true⟩, ⟨(bounds value).2+1,key,value,false⟩]

/-- The active set transition used by the boundary sweep. -/
def applyEvent (active : Std.TreeMap Nat Value) (event : Event Value Time) :
    Std.TreeMap Nat Value :=
  if event.begins then active.insert event.ordinal event.value
  else active.erase event.ordinal

abbrev Boundaries (Value Time : Type) := Array (Time × Std.TreeMap Nat Value)

/-- The actual sweep accumulator: current active set and completed snapshots. -/
abbrev SweepState (Value Time : Type) :=
  Std.TreeMap Nat Value × Boundaries Value Time

def sweepStep [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (state : SweepState Value Time) (event : Event Value Time) : SweepState Value Time :=
  let active := applyEvent state.1 event
  let boundaries := if state.2.back?.any
      (fun row => !(row.1 < event.boundary) && !(event.boundary < row.1)) then
      state.2.pop else state.2
  (active, boundaries.push (event.boundary,active))

/-- Keep multiplicity and original ordinal ordering. Each distinct cut
uses a persistent balanced snapshot; untouched branches are shared. -/
def sweep [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (events : List (Event Value Time)) : Boundaries Value Time :=
  ((events.mergeSort (fun a b => !(b.boundary < a.boundary))).foldl
    sweepStep (∅,#[])).2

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
