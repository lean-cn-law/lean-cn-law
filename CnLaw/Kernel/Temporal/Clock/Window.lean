import CnLaw.Kernel.Temporal.Clock.Boundary

/-! A source window records and selects one explicit interval on its actual
clock. Resolving competing or inherited provision windows and their authority
remains in TemporalValidity; this module supplies the same single window type. -/
namespace CnLaw.TemporalValidity

/-- Reason why an edition or provision ceased to be in force as a text. -/
inductive EndReason where
  | superseded
  | repealed
  | expired
  deriving DecidableEq, Repr, Inhabited

/-- Text validity status on a calendar day.
Text validity is strictly separate from case-specific intertemporal applicability. -/
inductive ValidityStatus where
  | notYetInForce
  | inForce
  | superseded
  | repealed
  | expired
  deriving DecidableEq, Repr, Inhabited

def ValidityStatus.ofEndReason : EndReason → ValidityStatus
  | .superseded => .superseded
  | .repealed => .repealed
  | .expired => .expired

/-- Structural scope to which a validity window attaches within one corpus edition. -/
inductive ValidityScope where
  | corpus (corpusId : String)
  | provision (corpusId : String) (article : ArticleId) (path : StructuralPath)
  deriving DecidableEq, Repr, Inhabited

/-- Prefix test on arbitrary-depth structural paths (`[]` prefixes every path). -/
def pathPrefix : StructuralPath → StructuralPath → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && pathPrefix as bs

theorem pathPrefix_refl : ∀ (p : StructuralPath), pathPrefix p p = true
  | [] => rfl
  | a :: as => by simp [pathPrefix, pathPrefix_refl as]

theorem pathPrefix_length_le : ∀ {p q : StructuralPath},
    pathPrefix p q = true → p.length ≤ q.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => by simp [pathPrefix] at h
  | a :: as, b :: bs, h => by
    simp only [pathPrefix, Bool.and_eq_true] at h
    exact Nat.succ_le_succ (pathPrefix_length_le h.2)

theorem pathPrefix_same_length_eq : ∀ {p₁ p₂ q : StructuralPath},
    pathPrefix p₁ q = true → pathPrefix p₂ q = true → p₁.length = p₂.length → p₁ = p₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | _ :: _, _ :: _, [], h₁, _, _ => by simp [pathPrefix] at h₁
  | a :: as, b :: bs, c :: cs, h₁, h₂, hl => by
    simp only [pathPrefix, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    have htail : as = bs := pathPrefix_same_length_eq h₁.2 h₂.2 (Nat.succ.inj hl)
    rw [h₁.1, h₂.1, htail]

namespace ValidityScope

def covers (s : ValidityScope) (corpusId : String) (article : ArticleId)
    (path : StructuralPath) : Bool :=
  match s with
  | .corpus cid => cid == corpusId
  | .provision cid art p => cid == corpusId && art == article && pathPrefix p path

def isExact (s : ValidityScope) (corpusId : String) (article : ArticleId)
    (path : StructuralPath) : Bool :=
  match s with
  | .corpus _ => false
  | .provision cid art p => cid == corpusId && art == article && p == path

def specificity : ValidityScope → Nat
  | .corpus _ => 0
  | .provision _ _ p => p.length + 1

theorem isExact_covers {s : ValidityScope} {cid : String} {art : ArticleId}
    {path : StructuralPath} (h : s.isExact cid art path = true) :
    s.covers cid art path = true := by
  cases s with
  | corpus _ => simp [isExact] at h
  | provision c a p =>
    simp only [isExact, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hc, ha⟩, hp⟩
    subst hc ha hp
    simp [covers, pathPrefix_refl]

theorem covers_specificity_le {s : ValidityScope} {cid : String} {art : ArticleId}
    {path : StructuralPath} (h : s.covers cid art path = true) :
    s.specificity ≤ path.length + 1 := by
  cases s with
  | corpus _ => exact Nat.zero_le _
  | provision _ _ p =>
    simp only [covers, Bool.and_eq_true] at h
    exact Nat.succ_le_succ (pathPrefix_length_le h.2)

theorem isExact_specificity {s : ValidityScope} {cid : String} {art : ArticleId}
    {path : StructuralPath} (h : s.isExact cid art path = true) :
    s.specificity = path.length + 1 := by
  cases s with
  | corpus _ => simp [isExact] at h
  | provision _ _ p =>
    simp only [isExact, Bool.and_eq_true, beq_iff_eq] at h
    rw [specificity, h.2]

theorem covers_same_specificity_eq {s₁ s₂ : ValidityScope} {cid : String}
    {art : ArticleId} {path : StructuralPath}
    (h₁ : s₁.covers cid art path = true) (h₂ : s₂.covers cid art path = true)
    (hsp : s₁.specificity = s₂.specificity) : s₁ = s₂ := by
  cases s₁ with
  | corpus c₁ =>
    cases s₂ with
    | corpus c₂ =>
      simp only [covers, beq_iff_eq] at h₁ h₂
      rw [h₁, h₂]
    | provision _ _ _ => simp [specificity] at hsp
  | provision c₁ a₁ p₁ =>
    cases s₂ with
    | corpus _ => simp [specificity] at hsp
    | provision c₂ a₂ p₂ =>
      simp only [covers, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      simp only [specificity] at hsp
      have hp : p₁ = p₂ := pathPrefix_same_length_eq h₁.2 h₂.2 (Nat.succ.inj hsp)
      rw [h₁.1.1, h₂.1.1, h₁.1.2, h₂.1.2, hp]

end ValidityScope

/-- A half-open validity interval `[begins, stop)` attached to a corpus or any structural path. -/
structure ProvisionWindow (Time : Type := Day) where
  scope : ValidityScope
  begins : Time
  ending : Option (Time × EndReason)
  deriving DecidableEq, Repr

namespace ProvisionWindow

def statusAt {Time : Type} [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (w : ProvisionWindow Time) (d : Time) : ValidityStatus :=
  if d < w.begins then .notYetInForce
  else match w.ending with
  | some (stop, reason) => if d < stop then .inForce else ValidityStatus.ofEndReason reason
  | none => .inForce

/-- Read day-precision textual validity at the instant's legal day. This does not
establish a finer commencement time or case-specific intertemporal applicability. -/
def statusAtInstant (w : ProvisionWindow) (clock : EditionClock Instant)
    (instant : Instant) : ValidityStatus :=
  w.statusAt (clock.legalDay instant)

/-- AI: The caller supplies the instant and its legal clock. An author uses the
declared window without specifying how to convert an instant or compare dates. -/
def inForceAt (w : ProvisionWindow) (clock : EditionClock Instant)
    (instant : Instant) : Prop :=
  w.statusAtInstant clock instant = .inForce

@[simp] theorem statusAtInstant_dateClock (w : ProvisionWindow) (day : Day) :
    w.statusAtInstant dateClock day = w.statusAt day :=
  rfl

theorem statusAtInstant_sameLegalDay (w : ProvisionWindow) (clock : EditionClock Instant)
    {first second : Instant} (sameDay : clock.legalDay first = clock.legalDay second) :
    w.statusAtInstant clock first = w.statusAtInstant clock second :=
  congrArg w.statusAt sameDay

-- Synthetic day-precision window: the extra instant coordinate is retained for
-- other facts but is not used to invent an hour of commencement.
private def clockFixture : EditionClock (Day × Nat) := { legalDay := Prod.fst }
private def clockWindow : ProvisionWindow :=
  ⟨.corpus "clock fixture", 20260102, some (20260103, .superseded)⟩

example : clockWindow.statusAtInstant clockFixture (20260102, 1) =
    clockWindow.statusAtInstant clockFixture (20260102, 23) := rfl

example : clockWindow.statusAtInstant clockFixture (20260101, 23) = .notYetInForce ∧
    clockWindow.statusAtInstant clockFixture (20260102, 0) = .inForce ∧
    clockWindow.statusAtInstant clockFixture (20260103, 0) = .superseded := by decide

-- The same input can have a different legal day under different explicit clocks.
example : clockWindow.statusAtInstant ({ legalDay := fun (_ : Unit) => 20260101 } : EditionClock Unit) () =
      .notYetInForce ∧
    clockWindow.statusAtInstant ({ legalDay := fun (_ : Unit) => 20260102 } : EditionClock Unit) () = .inForce := by decide

def isEndedAt (w : ProvisionWindow) (d : Day) : Bool :=
  match w.ending with
  | some (stop, _) => decide (w.begins ≤ d ∧ stop ≤ d)
  | none => false

/-- A recorded half-open interval `[begins, stop)` is well-formed when `begins < stop`
(or open-ended). -/
def validInterval {Time : Type} [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (w : ProvisionWindow Time) : Bool :=
  match w.ending with
  | some (stop, _) => decide (w.begins < stop)
  | none => true

/-- Join windows only across an explicitly recorded, gap-free replacement chain.
Reenactment after repeal, missing ends, overlaps and gaps do not certify retention. -/
def contiguous? {Time : Type} [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : BoundaryClock Time]
    (windows : List (ProvisionWindow Time)) : Option (ProvisionWindow Time) := do
  let first :: rest := windows | none
  if !first.validInterval then none
  else rest.foldlM (fun accumulated next =>
    match accumulated.ending with
    | some (stop, .superseded) =>
      if next.validInterval && clock.coincident stop next.begins then
        some { accumulated with ending := next.ending }
      else none
    | _ => none) first

example :
    let first : ProvisionWindow := ⟨.corpus "synthetic", 10, some (20, .superseded)⟩
    let next : ProvisionWindow := ⟨.corpus "synthetic-next", 20, none⟩
    contiguous? [first, next] = some { first with ending := none } ∧
    contiguous? [first, { next with begins := 21 }] = none ∧
    contiguous? [{ first with ending := some (20, .repealed) }, next] = none :=
  ⟨rfl, rfl, rfl⟩

theorem statusAt_before_begins (w : ProvisionWindow) (d : Day) (h : d < w.begins) :
    w.statusAt d = .notYetInForce := by
  simp [statusAt, h]

theorem statusAt_inForce_iff (w : ProvisionWindow) (d : Day) :
    w.statusAt d = .inForce ↔
      w.begins ≤ d ∧ ∀ stop reason, w.ending = some (stop, reason) → d < stop := by
  unfold statusAt
  by_cases hlt : d < w.begins
  · constructor
    · intro h; simp [hlt] at h
    · intro h; exact absurd h.1 (Nat.not_le.mpr hlt)
  · have hge : w.begins ≤ d := Nat.le_of_not_lt hlt
    cases he : w.ending with
    | none => simp [hlt, hge]
    | some pair =>
      rcases pair with ⟨stop, reason⟩
      by_cases hstop : d < stop
      · simp [hlt, hge, hstop]
      · cases reason <;> simp [hlt, hstop, ValidityStatus.ofEndReason]

theorem statusAt_ended (w : ProvisionWindow) (d stop : Day) (reason : EndReason)
    (hstart : w.begins ≤ d) (hend : w.ending = some (stop, reason)) (hstop : stop ≤ d) :
    w.statusAt d = ValidityStatus.ofEndReason reason := by
  have h1 : ¬ d < w.begins := Nat.not_lt.mpr hstart
  have h2 : ¬ d < stop := Nat.not_lt.mpr hstop
  simp [statusAt, h1, hend, h2]

theorem not_inForce_cases {w : ProvisionWindow} {d : Day} (h : w.statusAt d ≠ .inForce) :
    d < w.begins ∨ w.isEndedAt d = true := by
  by_cases hlt : d < w.begins
  · exact Or.inl hlt
  · right
    have hge : w.begins ≤ d := Nat.le_of_not_lt hlt
    cases he : w.ending with
    | none =>
      exfalso
      apply h
      simp [statusAt, hlt, he]
    | some pair =>
      rcases pair with ⟨stop, reason⟩
      by_cases hstop : d < stop
      · exfalso
        apply h
        simp [statusAt, hlt, he, hstop]
      · have hle : stop ≤ d := Nat.le_of_not_lt hstop
        simp [isEndedAt, he, hge, hle]

end ProvisionWindow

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

namespace CnLaw.TimePeriod

/-- Whether the start day itself is counted in a statutory period.
- `excludeStartDay`: default under PRC Civil Code Art. 201(1) & Civil Procedure Law Art. 85(2);
- `includeStartDay`: when statute or valid agreement includes the start day (Art. 204). -/
inductive StartRule where
  | excludeStartDay
  | includeStartDay
  deriving DecidableEq, Repr, Inhabited

/-- Whether a period ending on a statutory holiday rolls over to the next workday. -/
inductive HolidayPolicy where
  | rolloverToNextWorkday
  | noRollover
  deriving DecidableEq, Repr, Inhabited

end CnLaw.TimePeriod
