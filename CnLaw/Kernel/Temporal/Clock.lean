import CnLaw.Kernel.Temporal.TemporalValidity

namespace CnLaw.TemporalValidity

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

/-- One source-specific temporal witness, preserving the independently
recorded legal basis and original boundary precision. -/
structure RecordedWindow where
  basis : String
  value : ProvisionWindow (LegalBoundary basis)

instance : DecidableEq RecordedWindow := fun a b =>
  match a,b with
  | ⟨ba,wa⟩,⟨bb,wb⟩ =>
    if same : ba = bb then by
      subst bb
      exact if value : wa = wb then
        isTrue (by rw [value])
      else
        isFalse (fun equal => value (by cases equal; rfl))
    else isFalse (fun equal => same (congrArg RecordedWindow.basis equal))

def BoundaryClock.recordedWindow? (clock : BoundaryClock Time) (w : ProvisionWindow Time) :
    Option RecordedWindow := do
  guard (!clock.basis.isEmpty)
  let first ← clock.evidenceBoundary? w.begins
  guard (first.legalDay == clock.legalDay w.begins)
  let ending ← match w.ending with
    | none => some none
    | some (stop, reason) => do
      let boundary ← clock.evidenceBoundary? stop
      guard (boundary.legalDay == clock.legalDay stop)
      some (some (boundary, reason))
  let value : ProvisionWindow (LegalBoundary clock.basis) := ⟨w.scope, first, ending⟩
  guard value.validInterval
  return ⟨clock.basis, value⟩

def RecordedWindow.fromDay (w : ProvisionWindow) : RecordedWindow :=
  ⟨"legal day", ⟨w.scope, .date w.begins,
    w.ending.map (fun (stop, reason) => (.date stop, reason))⟩⟩

instance : Coe ProvisionWindow RecordedWindow := ⟨RecordedWindow.fromDay⟩
instance : CoeOut (ProvisionWindow (LegalBoundary basis)) RecordedWindow :=
  ⟨fun w => ⟨basis, w⟩⟩

def RecordedWindow.validInterval (w : RecordedWindow) : Bool :=
  !w.basis.isEmpty && w.value.validInterval

def RecordedWindow.statusAtBoundary? (w : RecordedWindow) (point : LegalBoundary w.basis) :
    Option ValidityStatus :=
  if !w.validInterval then none
  else if point.position.isSome then some (w.value.statusAt point)
  else if w.value.begins.legalDay == point.legalDay && w.value.begins.position.isSome then none
  else if w.value.ending.any (fun (stop, _) =>
      stop.legalDay == point.legalDay && stop.position.isSome) then none
  else some (w.value.statusAt point)

def RecordedWindow.statusAt? (w : RecordedWindow) (clock : EditionClock Instant) (instant : Instant) :
    Option ValidityStatus :=
  if w.basis.isEmpty then none
  else do
    let point ← clock.boundaryAt? w.basis instant
    guard (point.legalDay == clock.legalDay instant)
    w.statusAtBoundary? point

/-- Evidence of in-force applicability. An absent normalized point cannot
establish applicability, and does not assert a negative legal outcome. -/
def RecordedWindow.inForceAt (w : RecordedWindow) (clock : EditionClock Instant)
    (instant : Instant) : Prop := w.statusAt? clock instant = some .inForce

end CnLaw.TemporalValidity
