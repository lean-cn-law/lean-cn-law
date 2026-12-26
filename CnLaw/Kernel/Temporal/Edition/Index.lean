import CnLaw.Kernel.Temporal.Edition.Prepared
import Std.Data.TreeMap.Basic

namespace CnLaw.Edition

/-- At a legal temporal coordinate, resolve only verified operative windows. Unknown evidence
is not a past or future edition, and overlapping windows never choose a winner. -/
inductive WindowLookup (α : Type) where
  | outsideRecordedPeriods
  | incompleteEvidence
  | conflictingVersions
  | unique (edition : α) (reference : Reference)
  deriving DecidableEq, Repr

private structure WindowEvent (α Time : Type) where
  boundary : Time
  ordinal : Nat
  edition : α
  reference : Reference
  begins : Bool

/-- The index contains only legal window boundaries and active edition identities,
not any realization of the sentence tree or its legal model. -/
structure WindowIndex (α : Type) (Time : Type := Day) where
  private mk ::
  boundaries : Array (Time × Std.TreeMap Nat (α × Reference))
  incomplete : Bool

/-- Construct one sweep over verified half-open windows. No unknown successor
is skipped over: `windowFor?` is the existing authority for valid evidence. -/
private def Family.indexUsing [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (resolve : α → Option (Reference × TemporalValidity.ProvisionWindow Time))
    (editions : List α) : WindowIndex α Time := Id.run do
  let mut events : List (WindowEvent α Time) := []
  let mut incomplete := false
  for (edition, ordinal) in editions.zipIdx do
    match resolve edition with
    | none => incomplete := true
    | some (reference, w) =>
      if !w.validInterval then incomplete := true
      else
        events := ⟨w.begins, ordinal, edition, reference, true⟩ :: events
        if let some (stop, _) := w.ending then
          events := ⟨stop, ordinal, edition, reference, false⟩ :: events
  let orderedEvents := events.mergeSort (fun a b => !(b.boundary < a.boundary))
  let mut active : Std.TreeMap Nat (α × Reference) := ∅
  let mut boundaries : Array (Time × Std.TreeMap Nat (α × Reference)) := #[]
  for event in orderedEvents do
    if event.begins then
      active := active.insert event.ordinal (event.edition, event.reference)
    else
      active := active.erase event.ordinal
    if boundaries.back?.any (fun row => !(row.1 < event.boundary) && !(event.boundary < row.1)) then
      boundaries := boundaries.pop
    boundaries := boundaries.push (event.boundary, active)
  return ⟨boundaries, incomplete⟩

/-- Find the last boundary at or before the query day, in logarithmic time.
The fuel bounds the search without weakening kernel evaluation. -/
private def WindowIndex.upperBound (index : WindowIndex α Time)
    (atOrBefore : Time → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo >= hi then lo else
      let mid := lo + (hi - lo) / 2
      match index.boundaries[mid]? with
      | some row =>
        if atOrBefore row.1 then index.upperBound atOrBefore fuel (mid + 1) hi
        else index.upperBound atOrBefore fuel lo mid
      | none => lo

/-- Persistent balanced snapshots share unchanged branches even across conflicting
windows. Only an explicit enumeration constructs the active reference list. -/
def WindowIndex.activeSetAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (point : Time) : Std.TreeMap Nat (α × Reference) :=
  let stop := index.upperBound (fun boundary => !(point < boundary)) index.boundaries.size 0 index.boundaries.size
  if stop == 0 then ∅ else (index.boundaries[stop - 1]?.map Prod.snd).getD ∅

def WindowIndex.activeAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (point : Time) : List (α × Reference) :=
  (index.activeSetAt point).toList.map Prod.snd

def WindowLookup.classifyActiveReferences (incomplete : Bool) : List (α × Reference) → WindowLookup α
  | [(edition, reference)] => .unique edition reference
  | [] => if incomplete then .incompleteEvidence else .outsideRecordedPeriods
  | _ => .conflictingVersions

/-- A conflict does not enumerate thousands of overlapping references. -/
def WindowLookup.classifyActiveSet (incomplete : Bool) (active : Std.TreeMap Nat (α × Reference)) : WindowLookup α :=
  if 1 < active.size then .conflictingVersions
  else WindowLookup.classifyActiveReferences incomplete (active.toList.map Prod.snd)

def WindowIndex.selectionAt [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (point : Time) : WindowLookup α :=
  WindowLookup.classifyActiveSet index.incomplete (index.activeSetAt point)

/-- A date observation can select an operative edition only if the selected
legal identity is constant throughout that clock's legal day. The search
inspects only boundaries on that day and never realizes a syntax tree. -/
def WindowIndex.selectionAtLegalDay [DecidableEq α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : TemporalValidity.BoundaryClock Time]
    (index : WindowIndex α Time) (day : Day) : WindowLookup α :=
  match clock.dateBoundary? day with
  | none => .incompleteEvidence
  | some anchor =>
    if clock.legalDay anchor != day then .incompleteEvidence else
    let initial := index.selectionAt anchor
    let first := index.upperBound (fun row => !(anchor < row))
      index.boundaries.size 0 index.boundaries.size
    let stop := index.upperBound (fun row => clock.legalDay row <= day)
      index.boundaries.size first index.boundaries.size
    let later := index.boundaries.extract first stop
    if later.all (fun row => index.selectionAt row.1 == initial) then initial
    else .incompleteEvidence

/-- One actual edition reader for every query route. Unknown, outside or
conflicting evidence never invokes the callback. -/
@[inline] def WindowLookup.readM [Monad m] (selected : WindowLookup α)
    (query : α → m (Option β)) : m (Option β) := do
  let .unique edition _ := selected | return none
  query edition

@[inline] def WindowIndex.queryAtM [Monad m] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (query : α → m (Option β)) (point : Time) : m (Option β) :=
  (index.selectionAt point).readM query

@[inline] def WindowIndex.queryAt? [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (index : WindowIndex α Time) (query : α → Option β) (point : Time) : Option β :=
  index.queryAtM (m := Id) query point

@[inline] def WindowIndex.queryAtDay? [DecidableEq α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [TemporalValidity.BoundaryClock Time]
    (index : WindowIndex α Time) (query : α → Option β) (day : Day) : Option β :=
  (index.selectionAtLegalDay day).readM (m := Id) query

/-- An observation on the exact legal clock either yields its normalized
point or is a date-only observation; a missing clock never defaults. -/
def WindowIndex.selectionAtObservation [DecidableEq α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : TemporalValidity.BoundaryClock Time]
    (index : WindowIndex α Time) (point : TemporalValidity.LegalBoundary clock.basis) : WindowLookup α :=
  if point.position.isNone then index.selectionAtLegalDay point.legalDay
  else match clock.pointFromBoundary? point with
    | some p => index.selectionAt p
    | none => .incompleteEvidence

@[inline] def WindowIndex.queryAtObservation? [DecidableEq α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : TemporalValidity.BoundaryClock Time]
    (index : WindowIndex α Time) (query : α → Option β)
    (point : TemporalValidity.LegalBoundary clock.basis) : Option β :=
  (index.selectionAtObservation point).readM (m := Id) query

/-- Reuse prepared evidence when different source scopes select different
edition ranges from the same instrument. The ranges are not merged. -/
def PreparedWindowLookup.windowIndex [DecidableEq α] [Hashable α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup α Time) (editions : List α) : WindowIndex α Time :=
  Family.indexUsing lookup.resolve editions

def Family.windowIndexOn [DecidableEq α] [Hashable α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] (family : Family α)
    (clock : TemporalValidity.BoundaryClock Time)
    (evidence : List (WindowEvidence α Time)) (editions : List α) : WindowIndex α Time :=
  let lookup := family.prepareWindowLookup clock evidence
  lookup.windowIndex editions

def Family.windowIndex [DecidableEq α] [Hashable α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [TemporalValidity.BoundaryClock Time]
    (family : Family α) (evidence : List (WindowEvidence α Time))
    (editions : List α) : WindowIndex α Time :=
  family.windowIndexOn inferInstance evidence editions

/-- For a finer clock, the application's normalization must yield an actual
instant on the same typed time basis. An unresolved clock or a date-only
projection cannot be mistaken for an exact point. -/
def WindowIndex.queryAtInstant? (index : WindowIndex α (TemporalValidity.LegalBoundary basis))
    (clock : Instant → Option (TemporalValidity.LegalBoundary basis))
    (query : α → Option β) (instant : Instant) : Option β := do
  let boundary ← clock instant
  guard boundary.position.isSome
  index.queryAt? query boundary
end CnLaw.Edition