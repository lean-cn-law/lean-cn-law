import CnLaw.Kernel.Syntax.Source.ScopedRows
import CnLaw.Kernel.Syntax.Source.ScopeIndex.Proofs

namespace CnLaw.Edition

theorem EditionOrdinals.ordinal_eq_of_editions_eq (a b : EditionOrdinals E)
    (same : a.editions = b.editions) (edition : E) :
    a.ordinal? edition = b.ordinal? edition := by
  unfold ordinal?
  have sameDecidable : a.equal = b.equal := Subsingleton.elim _ _
  rw [sameDecidable,same]

theorem EditionOrdinals.ordinal_lt_size (domain : EditionOrdinals E)
    (index : Nat) (h : domain.ordinal? edition = some index) : index < domain.size := by
  letI := domain.equal
  unfold ordinal? at h
  rw [domain.sizeValid]
  exact (List.idxOf?_eq_some_iff.mp h).choose

end CnLaw.Edition

namespace CnLaw.Syntax.Static

theorem prepareScopedRows_exact (rows : List R) (domain : R → Edition.EditionOrdinals E)
    (window : R → Interval) (edition : E) :
    (prepareScopedRows rows domain window).read edition = scopedRows rows domain window edition := by
  cases rows with
  | nil => rfl
  | cons first tail =>
    cases tail with
    | nil => rfl
    | cons second rest =>
      let rows := first :: second :: rest
      let chosen := domain first
      letI := chosen.equal
      unfold prepareScopedRows
      dsimp only
      split
      · rename_i shared
        cases prepared : SourceScopeIndex.prepare chosen.size (rows.map fun row => (window row,row)) with
        | some index =>
          have same : ∀ row ∈ rows, (domain row).ordinal? edition = chosen.ordinal? edition := by
            intro row present
            have sameList := List.all_eq_true.mp shared row present
            exact Edition.EditionOrdinals.ordinal_eq_of_editions_eq _ _ (beq_iff_eq.mp sameList) edition
          change ((chosen.ordinal? edition).bind index.activeAt).getD [] = _
          have refFilter : scopedRows rows domain window edition =
              rows.filter fun row => (chosen.ordinal? edition).any (window row).contains := by
            unfold scopedRows
            apply List.filter_congr
            intro row present
            rw [same row present]
          rw [refFilter]
          cases ordinal : chosen.ordinal? edition with
          | none => simp
          | some n =>
            have bound := chosen.ordinal_lt_size n ordinal
            have exactRows := SourceScopeIndex.prepare_activeAt chosen.size
              (rows.map fun row => (window row,row)) index prepared n
            simp [bound] at exactRows
            simp [exactRows, List.filter_map, List.map_map, Function.comp_def]
        | none => rfl
      · rfl

theorem prepareScopedTable_exact {cmp : Key → Key → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (table : Std.TreeMap Key (List R) cmp)
    (domain : R → Edition.EditionOrdinals E) (window : R → Interval)
    (name : Key) (edition : E) :
    (prepareScopedTable table domain window).read name edition =
      scopedRows (table.getD name []) domain window edition := by
  unfold ScopedTable.read prepareScopedTable
  rw [Std.TreeMap.getElem?_map, Std.TreeMap.getD_eq_getD_getElem?]
  cases h : table[name]? with
  | none => rfl
  | some rows => exact prepareScopedRows_exact rows domain window edition

end CnLaw.Syntax.Static
