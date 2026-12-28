import CnLaw.Kernel.Temporal.Edition.Prepared.Rows

namespace CnLaw.Edition

/-- One evidence-bound lookup; the maps retain exact order and multiplicity.
The kernel proofs remain reducible independently of the executable index. -/
structure PreparedWindowLookup (α Time : Type) [DecidableEq α] [Hashable α] where
  family : Family α
  clock : TemporalValidity.BoundaryClock Time
  evidence : List (WindowEvidence α Time)
  registered : Std.HashMap α (List (α × NamedReference))
  pinned : Std.HashMap α (List (α × PinnedVersion))
  witnesses : Std.HashMap α (List (WindowEvidence α Time))
  /-- Materialize the reverse index only when a source reference is queried. -/
  references : Thunk (Std.HashMap Reference (List (α × NamedReference)))
  referencesValid : ∀ ref, references.get.getD ref [] = family.registered.filter (fun r => r.2.reference == ref)
  registeredValid : ∀ e, registered.getD e [] = family.registered.filter (fun r => r.1 == e)
  pinnedValid : ∀ e, pinned.getD e [] = family.pinnedVersions.filter (fun r => r.1 == e)
  witnessesValid : ∀ e, witnesses.getD e [] = evidence.filter (fun r => r.edition == e)

def Family.prepareWindowLookup [DecidableEq α] [Hashable α] (family : Family α)
    (clock : TemporalValidity.BoundaryClock Time) (evidence : List (WindowEvidence α Time)) :
    PreparedWindowLookup α Time :=
  ⟨family, clock, evidence, groupedRows Prod.fst family.registered,
    groupedRows Prod.fst family.pinnedVersions, groupedRows WindowEvidence.edition evidence,
    Thunk.mk (fun _ => groupedRows (fun row => row.2.reference) family.registered),
    groupedRows_getD (fun row => row.2.reference) family.registered,
    groupedRows_getD Prod.fst family.registered, groupedRows_getD Prod.fst family.pinnedVersions,
    groupedRows_getD WindowEvidence.edition evidence⟩

def PreparedWindowLookup.resolve [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : Option (Reference × TemporalValidity.ProvisionWindow Time) :=
  (lookup.family.reference? edition).bind (fun ref => (lookup.family.windowForOn? lookup.clock lookup.evidence ref).map (ref, ·))

private def PreparedWindowLookup.resolveIndexed [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : Option (Reference × TemporalValidity.ProvisionWindow Time) := do
  let [entry] := lookup.registered.getD edition [] | none
  let ref := entry.2.reference
  let p := (resolvePinnedText lookup.family.instrument ref (lookup.pinned.getD edition [])).map Version.validityWindow
  let w ← resolveWindowEvidence lookup.clock p (lookup.witnesses.getD edition [])
  return (ref, w)

private theorem PreparedWindowLookup.resolveIndexed_eq [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : lookup.resolveIndexed edition = lookup.resolve edition := by
  unfold PreparedWindowLookup.resolveIndexed PreparedWindowLookup.resolve
  simp only [lookup.registeredValid, lookup.pinnedValid, lookup.witnessesValid]
  rw [filter_unique_toList_find Prod.fst lookup.family.registered lookup.family.uniqueValues edition]
  cases found : lookup.family.registered.find? (fun row => row.1 == edition) with
  | none => simp [found, Family.reference?, Family.namedReference?]
  | some entry =>
    have member : entry ∈ lookup.family.registered := List.mem_of_find?_eq_some found
    have same : entry.1 = edition := by simpa using List.find?_some found
    have exactRef := lookup.family.referenceFilter_exact member
    simp [found, Family.reference?, Family.namedReference?, Family.windowForOn?, exactRef,
      Family.pinnedText, same, Option.map_eq_bind, Function.comp_def]


@[csimp] theorem PreparedWindowLookup.resolve_compiled : @PreparedWindowLookup.resolve = @PreparedWindowLookup.resolveIndexed := by
  funext α Time dec hash lookup edition
  exact (lookup.resolveIndexed_eq edition).symm

theorem Family.prepareWindowLookup_resolve [DecidableEq α] [Hashable α]
    (family : Family α) (clock : TemporalValidity.BoundaryClock Time)
    (evidence : List (WindowEvidence α Time)) (edition : α) :
    (family.prepareWindowLookup clock evidence).resolve edition =
      (family.reference? edition).bind (fun ref => (family.windowForOn? clock evidence ref).map (ref, ·)) := rfl

/-- Identity remains available even when its source window is not verified. -/
def PreparedWindowLookup.referenceFor? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : Option Reference :=
  lookup.family.reference? edition

private def PreparedWindowLookup.referenceIndexed? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (edition : α) : Option Reference := do
  let [entry] := lookup.registered.getD edition [] | none
  return entry.2.reference

@[csimp] theorem PreparedWindowLookup.reference_compiled :
    @PreparedWindowLookup.referenceFor? = @PreparedWindowLookup.referenceIndexed? := by
  funext α Time dec hash lookup edition
  unfold PreparedWindowLookup.referenceFor? PreparedWindowLookup.referenceIndexed?
  rw [lookup.registeredValid, filter_unique_toList_find Prod.fst lookup.family.registered lookup.family.uniqueValues edition]
  cases found : lookup.family.registered.find? (fun row => row.1 == edition) <;>
    simp [Family.reference?, Family.namedReference?, found]

/-- Resolve an exact instrument and edition reference using the same evidence
and validation as a typed edition lookup, not the spelling of its key alone. -/
def PreparedWindowLookup.windowForReference? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) : Option (TemporalValidity.ProvisionWindow Time) :=
  lookup.family.windowForOn? lookup.clock lookup.evidence ref

private def PreparedWindowLookup.windowForReferenceIndexed? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) : Option (TemporalValidity.ProvisionWindow Time) := do
  let [entry] := lookup.references.get.getD ref [] | none
  (lookup.resolve entry.1).map Prod.snd

private theorem PreparedWindowLookup.windowForReferenceIndexed_eq [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) :
    lookup.windowForReferenceIndexed? ref = lookup.windowForReference? ref := by
  unfold PreparedWindowLookup.windowForReferenceIndexed? PreparedWindowLookup.windowForReference?
  rw [lookup.referencesValid]
  cases h : lookup.family.registered.filter (fun r => r.2.reference == ref) with
  | nil => simp [Family.windowForOn?, h]
  | cons entry tail =>
    cases tail with
    | cons x xs => simp [Family.windowForOn?, h]
    | nil =>
      have mem : entry ∈ lookup.family.registered.filter (fun r => r.2.reference == ref) := by rw [h]; simp
      have member := (List.mem_filter.mp mem).1
      have equal : entry.2.reference = ref := by simpa using (List.mem_filter.mp mem).2
      simp [PreparedWindowLookup.resolve, lookup.family.reference_of_member member, equal, Family.windowForOn?, h, Function.comp_def]

@[csimp] theorem PreparedWindowLookup.windowForReference_compiled :
    @PreparedWindowLookup.windowForReference? = @PreparedWindowLookup.windowForReferenceIndexed? := by
  funext α Time dec hash lookup ref
  exact (lookup.windowForReferenceIndexed_eq ref).symm

/-- Exact reverse identity lookup; no operative-date inference. -/
def PreparedWindowLookup.editionForReference? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) : Option α := do
  let [entry] := lookup.family.registered.filter (fun r => r.2.reference == ref) | none
  return entry.1

private def PreparedWindowLookup.editionForReferenceIndexed? [DecidableEq α] [Hashable α]
    (lookup : PreparedWindowLookup α Time) (ref : Reference) : Option α := do
  let [entry] := lookup.references.get.getD ref [] | none
  return entry.1

@[csimp] theorem PreparedWindowLookup.editionForReference_compiled :
    @PreparedWindowLookup.editionForReference? = @PreparedWindowLookup.editionForReferenceIndexed? := by
  funext α Time dec hash lookup ref
  unfold PreparedWindowLookup.editionForReference? PreparedWindowLookup.editionForReferenceIndexed?
  rw [lookup.referencesValid]

end CnLaw.Edition
