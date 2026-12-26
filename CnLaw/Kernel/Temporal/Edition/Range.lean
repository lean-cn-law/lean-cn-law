import CnLaw.Kernel.Temporal.Edition.Prepared.Proofs

namespace CnLaw.Edition

/-- AI: Select only the recorded sequence with window evidence, starting at the
baseline and stopping before any gap in evidence. An absent last end date stays
open; this does not project the clause into editions not in the register. -/
def Family.recordedFrom [DecidableEq α] [Hashable α] (family : Family α)
    (evidence : List (WindowEvidence α)) (first : α) : List α :=
  ((family.registered.dropWhile fun e => e.1 != first).takeWhile fun e =>
    (family.windowFor? evidence e.2.reference).isSome).map Prod.fst

/-- Derive the window for an explicitly checked list of retaining editions.
Unknown source windows are not skipped and the given order is not repaired. -/
def Family.retainedWindow? [DecidableEq α] [Hashable α] (family : Family α)
    (evidence : List (WindowEvidence α)) (editions : List α) : Option TemporalValidity.ProvisionWindow := do
  let windows ← editions.mapM fun edition => do
    let ref ← family.reference? edition
    family.windowFor? evidence ref
  TemporalValidity.ProvisionWindow.contiguous? windows

private theorem takeWhile_congr_mem (rows : List β) (p q : β → Bool)
    (same : ∀ r ∈ rows, p r = q r) : rows.takeWhile p = rows.takeWhile q := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    simp only [List.takeWhile_cons, same row (by simp)]
    rw [ih (fun r mem => same r (by simp [mem]))]

private def Family.recordedFromIndexed [DecidableEq α] [Hashable α] (family : Family α)
    (evidence : List (WindowEvidence α)) (first : α) : List α :=
  let prepared := family.prepareWindowLookup TemporalValidity.BoundaryClock.days evidence
  ((family.registered.dropWhile fun e => e.1 != first).takeWhile fun e =>
    (prepared.resolve e.1).isSome).map Prod.fst

theorem Family.recordedFromIndexed_eq [DecidableEq α] [Hashable α] (family : Family α)
    (evidence : List (WindowEvidence α)) (first : α) :
    family.recordedFromIndexed evidence first = family.recordedFrom evidence first := by
  unfold Family.recordedFromIndexed Family.recordedFrom
  apply congrArg (List.map Prod.fst)
  apply takeWhile_congr_mem
  intro row member
  have real := (List.dropWhile_sublist (l := family.registered) (fun e => e.1 != first)).subset member
  rw [Family.prepareWindowLookup_resolve, family.reference_of_member real]
  simp [Family.windowFor?]


def PreparedWindowLookup.retainedWindow? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Day) (editions : List α) :
    Option TemporalValidity.ProvisionWindow := do
  let windows ← editions.mapM fun edition => (lookup.resolve edition).map Prod.snd
  TemporalValidity.ProvisionWindow.contiguous? windows

private def Family.retainedWindowIndexed? [DecidableEq α] [Hashable α]
    (family : Family α) (evidence : List (WindowEvidence α)) (editions : List α) :
    Option TemporalValidity.ProvisionWindow :=
  (family.prepareWindowLookup TemporalValidity.BoundaryClock.days evidence).retainedWindow? editions

theorem Family.retainedWindowIndexed_eq [DecidableEq α] [Hashable α]
    (family : Family α) (evidence : List (WindowEvidence α)) (editions : List α) :
    (family.prepareWindowLookup TemporalValidity.BoundaryClock.days evidence).retainedWindow? editions =
      family.retainedWindow? evidence editions := by
  have point (edition : α) :
      ((family.prepareWindowLookup TemporalValidity.BoundaryClock.days evidence).resolve edition).map Prod.snd =
        (family.reference? edition).bind (family.windowFor? evidence) := by
    rw [Family.prepareWindowLookup_resolve]
    cases h : family.reference? edition <;> simp [Family.windowFor?, Option.map_map, Function.comp_def]
  unfold PreparedWindowLookup.retainedWindow? Family.retainedWindow?
  simp only [point] <;> rfl



/-- The compiler uses the exact prepared lookup; the logical definitions
remain reducible for trusted kernel proofs over string-backed edition keys. -/
@[csimp] theorem Family.recordedFrom_compiled : @Family.recordedFrom = @Family.recordedFromIndexed := by
  funext α dec hash family evidence first
  exact (Family.recordedFromIndexed_eq family evidence first).symm

@[csimp] theorem Family.retainedWindow_compiled : @Family.retainedWindow? = @Family.retainedWindowIndexed? := by
  funext α dec hash family evidence editions
  exact (Family.retainedWindowIndexed_eq family evidence editions).symm

def Family.retainedWindow [DecidableEq α] [Hashable α] (family : Family α)
    (evidence : List (WindowEvidence α)) (editions : List α)
    (verified : (family.retainedWindow? evidence editions).isSome = true := by decide) :
    TemporalValidity.ProvisionWindow :=
  (family.retainedWindow? evidence editions).get verified


end CnLaw.Edition
