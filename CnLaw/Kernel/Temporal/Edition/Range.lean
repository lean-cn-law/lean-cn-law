import CnLaw.Kernel.Temporal.Edition.Prepared

namespace CnLaw.Edition

/-- A registered suffix stops at the first unverified window. The shared
lookup retains the legal register's exact order. -/
def PreparedWindowLookup.recordedFrom [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (first : α) : List α :=
  ((lookup.family.registered.dropWhile fun e => e.1 != first).takeWhile fun e =>
    (lookup.resolve e.1).isSome).map Prod.fst

def PreparedWindowLookup.retainedWindow? [DecidableEq α] [Hashable α] [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup α Time) (editions : List α) :
    Option (TemporalValidity.ProvisionWindow Time) := do
  let windows ← editions.mapM fun edition => (lookup.resolve edition).map Prod.snd
  TemporalValidity.ProvisionWindow.contiguous? windows

def PreparedWindowLookup.retainedWindow [DecidableEq α] [Hashable α] [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup α Time) (editions : List α)
    (verified : (lookup.retainedWindow? editions).isSome = true := by decide) :
    TemporalValidity.ProvisionWindow Time := (lookup.retainedWindow? editions).get verified

/-- Convenience entry for a caller without an existing evidence domain. -/
def Family.recordedFrom [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time] (family : Family α)
    (evidence : List (WindowEvidence α Time)) (first : α) : List α :=
  (family.prepareWindowLookup inferInstance evidence).recordedFrom first

def Family.retainedWindow? [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time]
    [DecidableEq Time] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)] (family : Family α)
    (evidence : List (WindowEvidence α Time)) (editions : List α) : Option (TemporalValidity.ProvisionWindow Time) :=
  (family.prepareWindowLookup inferInstance evidence).retainedWindow? editions

def Family.retainedWindow [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time]
    [DecidableEq Time] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)] (family : Family α)
    (evidence : List (WindowEvidence α Time)) (editions : List α)
    (verified : (family.retainedWindow? evidence editions).isSome = true := by decide) :
    TemporalValidity.ProvisionWindow Time :=
  (family.prepareWindowLookup inferInstance evidence).retainedWindow editions verified

private theorem takeWhile_congr_mem (rows : List β) (p q : β → Bool)
    (same : ∀ r ∈ rows, p r = q r) : rows.takeWhile p = rows.takeWhile q := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    simp only [List.takeWhile_cons, same row (by simp)]
    rw [ih (fun r mem => same r (by simp [mem]))]

/-- The shared executable lookup preserves the registered suffix, including gaps. -/
theorem Family.recordedFrom_eq [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time] (family : Family α)
    (evidence : List (WindowEvidence α Time)) (first : α) :
    family.recordedFrom evidence first =
      ((family.registered.dropWhile fun e => e.1 != first).takeWhile fun e =>
        (family.windowForOn? inferInstance evidence e.2.reference).isSome).map Prod.fst := by
  unfold Family.recordedFrom PreparedWindowLookup.recordedFrom
  apply congrArg (List.map Prod.fst)
  apply takeWhile_congr_mem
  intro row member
  have real := (List.dropWhile_sublist (l := family.registered) (fun e => e.1 != first)).subset member
  rw [Family.prepareWindowLookup_resolve, family.reference_of_member real]
  simp

/-- Retaining ranges are never repaired, reordered or silently truncated. -/
theorem Family.retainedWindow_eq [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time]
    [DecidableEq Time] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (family : Family α) (evidence : List (WindowEvidence α Time)) (editions : List α) :
    family.retainedWindow? evidence editions = (do
      let windows ← editions.mapM fun edition => do
        let ref ← family.reference? edition
        family.windowForOn? inferInstance evidence ref
      TemporalValidity.ProvisionWindow.contiguous? windows) := by
  have point (edition : α) :
      ((family.prepareWindowLookup inferInstance evidence).resolve edition).map Prod.snd =
        (family.reference? edition).bind (family.windowForOn? inferInstance evidence) := by
    rw [Family.prepareWindowLookup_resolve]
    cases h : family.reference? edition <;> simp [Option.map_map, Function.comp_def]
  unfold Family.retainedWindow? PreparedWindowLookup.retainedWindow?
  simp only [point] <;> rfl

def ArticleDefaults.preparedWindows [DecidableEq α] [Hashable α] [TemporalValidity.BoundaryClock Time]
    (defaults : ArticleDefaults α Time) : PreparedWindowLookup α Time :=
  defaults.family.prepareWindowLookup inferInstance defaults.windows

/-- Preserve registered reference keys even when their temporal evidence is
unknown. Calculate once for all term occurrences in the same source range. -/
def PreparedWindowLookup.recordedWindows [DecidableEq α] [Hashable α] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup α Time) (editions : List α) :
    List (String × Option (TemporalValidity.ProvisionWindow Time)) :=
  editions.map fun edition =>
    match lookup.referenceFor? edition with
    | none => ("", none)
    | some ref => (ref.key, (lookup.resolve edition |>.map Prod.snd).filter (·.validInterval))

end CnLaw.Edition
