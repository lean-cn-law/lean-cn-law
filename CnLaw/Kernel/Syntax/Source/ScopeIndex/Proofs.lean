import CnLaw.Kernel.Syntax.Source.ScopeIndex
import Init.Omega
import CnLaw.Kernel.Temporal.BoundarySweep.Proofs


namespace CnLaw.Syntax.Static

/-- If no beginning or exclusive ending boundary lies between the two
ordinals, the original closed-window predicate is constant. This is a
statement about the source window, not about edition validity. -/
theorem Interval.contains_eq_of_no_cut (window : Interval) (lo hi : Nat)
    (ordered : lo ≤ hi)
    (noStart : ¬ (lo < window.first ∧ window.first ≤ hi))
    (noStop : ¬ (lo < window.last + 1 ∧ window.last + 1 ≤ hi)) :
    window.contains lo = window.contains hi := by
  have starts : (window.first ≤ lo) ↔ (window.first ≤ hi) := by omega
  have stops : (lo ≤ window.last) ↔ (hi ≤ window.last) := by omega
  simp [Interval.contains, starts, stops]

/-- The original ordered candidate selection is constant if every actual
input interval has no cut. No statement about actual source pins or legal
citations follows from this lemma. -/
theorem scopeRows_eq_of_no_cut (rows : List (Interval × Value)) (lo hi : Nat)
    (ordered : lo ≤ hi)
    (noCut : ∀ row ∈ rows,
      (¬ (lo < row.1.first ∧ row.1.first ≤ hi)) ∧
      (¬ (lo < row.1.last + 1 ∧ row.1.last + 1 ≤ hi))) :
    rows.filter (fun row => row.1.contains lo) =
      rows.filter (fun row => row.1.contains hi) := by
  apply List.filter_congr
  intro row present
  obtain ⟨noStart,noStop⟩ := noCut row present
  exact row.1.contains_eq_of_no_cut lo hi ordered noStart noStop

/-- The actual prepared source index exactly selects the original
ordered source rows, or refuses an out-of-domain ordinal. -/
theorem SourceScopeIndex.prepare_activeAt (size : Nat) (rows : List (Interval × Value))
    (index : SourceScopeIndex Value) (prepared : SourceScopeIndex.prepare size rows = some index)
    (ordinal : Nat) :
    index.activeAt ordinal =
      if ordinal < size then some ((rows.filter (fun row => row.1.contains ordinal)).map Prod.snd)
      else none := by
  unfold SourceScopeIndex.prepare at prepared
  simp [guard] at prepared
  by_cases positive : 0 < size
  · by_cases allValid : (rows.all fun row => row.1.first ≤ row.1.last && row.1.last < size) = true
    · simp [positive,allValid] at prepared
      subst index
      unfold SourceScopeIndex.activeAt SourceScopeIndex.runAt
      by_cases inDomain : ordinal < size
      · simp [guard,inDomain]
        have valid : ∀ row ∈ rows, row.1.first ≤ row.1.last := by
          intro row h
          have hv := List.all_eq_true.mp allValid row h
          simp at hv
          exact hv.1
        have exactRows := TemporalBoundary.closedEvents_activeList rows
          (fun row => (row.1.first,row.1.last)) valid ordinal
        unfold TemporalBoundary.activeSetAt at exactRows
        have mapped := congrArg (List.map Prod.snd) exactRows
        simpa [List.map_map,Function.comp_def,Interval.contains] using mapped
      · simp [guard,inDomain]
    · simp [positive,allValid] at prepared
      change none = some index at prepared
      contradiction
  · simp [positive] at prepared
    change none = some index at prepared
    contradiction

end CnLaw.Syntax.Static
