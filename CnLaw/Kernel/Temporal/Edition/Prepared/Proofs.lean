import CnLaw.Kernel.Temporal.Edition.Prepared
import Std.Data.HashMap.Lemmas

namespace CnLaw.Edition

theorem groupedRows_getD [DecidableEq α] [Hashable α] (key : β → α) (rows : List β) (k : α) :
    (groupedRows key rows).getD k [] = rows.filter (fun row => key row == k) := by
  induction rows with
  | nil => simp [groupedRows]
  | cons row rows ih =>
    unfold groupedRows at *
    simp only [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
    split
    next h =>
      have same : key row = k := by simpa using h
      simp [same, ih]
    next h =>
      have different : key row ≠ k := by simpa using h
      simp [ih]

private theorem filter_unique_toList_find [DecidableEq α] (key : β → α) (rows : List β)
    (distinct : (rows.map key).Nodup) (k : α) :
    rows.filter (fun row => key row == k) = (rows.find? (fun row => key row == k)).toList := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases h : key row = k
    · have absent : rows.filter (fun r => key r == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r mem eq
        have same : key r = k := by simpa using eq
        exact distinct.1 (List.mem_map.mpr ⟨r, mem, same.trans h.symm⟩)
      simp [h, absent]
    · simp [h, ih distinct.2]

private theorem filter_unique_at [DecidableEq α] (key : β → α) (rows : List β)
    (distinct : (rows.map key).Nodup) {row : β} (member : row ∈ rows) :
    rows.filter (fun r => key r == key row) = [row] := by
  have hit : row ∈ rows.filter (fun r => key r == key row) := List.mem_filter.mpr ⟨member, by simp⟩
  rw [filter_unique_toList_find key rows distinct] at hit ⊢
  cases found : rows.find? (fun r => key r == key row) with
  | none => simp [found] at hit
  | some r => simpa [found, Eq.comm] using hit

private theorem nodup_map_of_composed {xs : List α} (f : α → β) (g : β → γ)
    (h : (xs.map (g ∘ f)).Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hit
    obtain ⟨other, mem, same⟩ := List.mem_map.mp hit
    exact h.1 (List.mem_map.mpr ⟨other, mem, congrArg g same⟩)

private theorem Family.uniqueReferences (family : Family α) :
    (family.registered.map (fun row => row.2.reference)).Nodup :=
  nodup_map_of_composed (fun (row : α × NamedReference) => row.2.reference) Reference.key family.uniqueKeys

private theorem Family.referenceFilter_exact (family : Family α) {row : α × NamedReference}
    (member : row ∈ family.registered) :
    family.registered.filter (fun actual => actual.2.reference == row.2.reference) = [row] :=
  filter_unique_at (fun item => item.2.reference) family.registered family.uniqueReferences member

/-- A prepared lookup selects exactly the same typed edition and independently
verified window as the direct reference lookup, for arbitrary evidence order. -/
theorem Family.prepareWindowLookup_resolve [DecidableEq α] [Hashable α]
    (family : Family α) (clock : TemporalValidity.BoundaryClock Time)
    (evidence : List (WindowEvidence α Time)) (edition : α) :
    (family.prepareWindowLookup clock evidence).resolve edition =
      (family.reference? edition).bind (fun ref => (family.windowForOn? clock evidence ref).map (ref, ·)) := by
  unfold Family.prepareWindowLookup PreparedWindowLookup.resolve
  simp only [groupedRows_getD]
  rw [filter_unique_toList_find Prod.fst family.registered family.uniqueValues edition]
  cases found : family.registered.find? (fun row => row.1 == edition) with
  | none => simp [found, Family.reference?, Family.namedReference?]
  | some entry =>
    have member : entry ∈ family.registered := List.mem_of_find?_eq_some found
    have same : entry.1 = edition := by simpa using List.find?_some found
    have exactRef := family.referenceFilter_exact member
    simp [found, Family.reference?, Family.namedReference?, Family.windowForOn?, exactRef,
      Family.pinnedText, same, Option.map_eq_bind, Function.comp_def]

theorem Family.reference_of_member [DecidableEq α] (family : Family α)
    {row : α × NamedReference} (member : row ∈ family.registered) :
    family.reference? row.1 = some row.2.reference := by
  have exactRow := filter_unique_at Prod.fst family.registered family.uniqueValues member
  rw [filter_unique_toList_find Prod.fst family.registered family.uniqueValues row.1] at exactRow
  unfold Family.reference? Family.namedReference?
  cases found : family.registered.find? (fun r => r.1 == row.1) with
  | none => simp [found] at exactRow
  | some r =>
    have eq : r = row := by simpa [found] using exactRow
    simp [eq]


end CnLaw.Edition
