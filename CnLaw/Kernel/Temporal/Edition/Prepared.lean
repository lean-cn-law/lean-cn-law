import CnLaw.Kernel.Temporal.Edition.Prepared.Rows

namespace CnLaw.Edition

/-- One evidence-bound lookup; the three maps retain exact order and multiplicity.
The kernel proofs remain reducible independently of the executable index. -/
structure PreparedWindowLookup (α Time : Type) [DecidableEq α] [Hashable α] where
  family : Family α
  clock : TemporalValidity.BoundaryClock Time
  evidence : List (WindowEvidence α Time)
  registered : Std.HashMap α (List (α × NamedReference))
  pinned : Std.HashMap α (List (α × PinnedVersion))
  witnesses : Std.HashMap α (List (WindowEvidence α Time))
  registeredValid : ∀ e, registered.getD e [] = family.registered.filter (fun r => r.1 == e)
  pinnedValid : ∀ e, pinned.getD e [] = family.pinnedVersions.filter (fun r => r.1 == e)
  witnessesValid : ∀ e, witnesses.getD e [] = evidence.filter (fun r => r.edition == e)

def Family.prepareWindowLookup [DecidableEq α] [Hashable α] (family : Family α)
    (clock : TemporalValidity.BoundaryClock Time) (evidence : List (WindowEvidence α Time)) :
    PreparedWindowLookup α Time :=
  ⟨family, clock, evidence, groupedRows Prod.fst family.registered,
    groupedRows Prod.fst family.pinnedVersions, groupedRows WindowEvidence.edition evidence,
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

end CnLaw.Edition
