import Refresh

namespace Live29
open Loop FiniteLoop
variable {N : Type}

private theorem subset (r : Rules N) (k : Nat) : Loop.Sub (stage (step r) k) (grounded r) := by
  induction k with
  | zero => exact fun _ h => False.elim h
  | succ n ih => exact fun i h => (unroll _ _).mp (grow r _ _ ih i h)

private theorem first (P : Nat → Prop) (n : Nat) (p : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ P j
    · obtain ⟨j,l,q⟩ := earlier
      exact ih j l q
    · exact ⟨n,p,fun j q => Nat.le_of_not_gt fun lt => earlier ⟨j,lt,q⟩⟩

-- The certificate check loses nothing for *all* changes to the chosen region.
-- Pick first grounding times with those rows disabled. A positive row must have
-- one strictly earlier witness. A retained false row must survive all rows enabled.
theorem rankExists (all : List N) (cover : ∀ i, i ∈ all)
    (r : Rules N) (H cache : Region N)
    (robust : ∀ i, ¬ H i → Stable r H cache i) :
    ∃ rank, Fence r H cache rank := by
  classical
  let l := force r H false
  let u := force r H true
  have reaches (j : N) (h : ¬ H j) (c : cache j) :
      stage (step l) all.length j :=
    (atBound _ (grow l) all cover j).mpr ((robust j h _ (extremes r H false)).mp c)
  have pick : ∀ j, ∃ k, (¬ H j → cache j →
      stage (step l) k j ∧ ∀ n, stage (step l) n j → k ≤ n) := by
    intro j
    by_cases a : ¬ H j ∧ cache j
    · obtain ⟨k,b,c⟩ := first (fun t => stage (step l) t j) _ (reaches j a.1 a.2)
      exact ⟨k,fun _ _ => ⟨b,c⟩⟩
    · exact ⟨0,fun h c => False.elim (a ⟨h,c⟩)⟩
  let rank := fun j => Classical.choose (pick j)
  have rk (j) := Classical.choose_spec (pick j)
  refine ⟨rank,?_⟩
  intro i out
  constructor
  · intro ci
    have q : stage (step l) (rank i) i := (rk i out ci).1
    cases e : rank i with
    | zero => rw [e] at q; exact False.elim q
    | succ k =>
      rw [e] at q
      obtain ⟨ds,m,a⟩ := q
      refine ⟨ds,?_,?_⟩
      · simpa only [l,extremes r H false i out] using m
      · intro j hj
        have reach : stage (step l) k j := a j hj
        have gj : grounded l j := subset l k j reach
        have oj : ¬ H j := by
          intro h
          have b := (unroll l j).mpr gj
          simp [l,force,step,h] at b
        have cj := (robust j oj _ (extremes _ _ false)).mpr gj
        exact ⟨oj,cj,Nat.lt_succ_of_le ((rk j oj cj).2 k reach)⟩
  · intro n ds mem
    apply Classical.byContradiction
    intro no
    apply n
    apply (robust i out u (extremes _ _ true)).mpr
    apply (unroll _ _).mp
    refine ⟨ds,?_,?_⟩
    · simpa only [u,extremes r H true i out] using mem
    · intro j hj
      by_cases h : H j
      · apply (unroll _ _).mp
        simp [step,u,force,h]
      · exact (robust j h _ (extremes _ _ true)).mp
          (Classical.byContradiction fun c => no ⟨j,hj,h,c⟩)

theorem certifiesAll (all : List N) (cover : ∀ i, i ∈ all)
    (r : Rules N) (H cache : Region N) :
    (∃ rank, Fence r H cache rank) ↔
    (∀ s, patch H r s → ∀ i, Restart.rebuild H cache (step s) i ↔ grounded s i) := by
  rw [restartAll]
  exact ⟨fun ⟨_,v⟩ i h => byFence v i h, rankExists all cover r H cache⟩

end Live29
