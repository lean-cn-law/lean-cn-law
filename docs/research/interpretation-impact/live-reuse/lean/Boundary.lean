import Justify

namespace Live29
open Loop
variable {N W V : Type}

/- The two extremal edits turn *all* rows in H off or on. Every possible
   replacement by positive rules lies between those edits on least models. -/
def patch (H : Region N) (r s : Rules N) := ∀ i, ¬ H i → s i = r i
open Classical in
noncomputable def force (r : Rules N) (H : Region N) (on : Bool) : Rules N :=
  fun i => if H i then (if on then [[]] else []) else r i

theorem extremes (r : Rules N) (H : Region N) (on : Bool) :
    patch H r (force r H on) := by
  intro i h
  simp [force,h]

theorem limits {r s : Rules N} {H : Region N} (e : patch H r s) :
    Sub (grounded (force r H false)) (grounded s) ∧
    Sub (grounded s) (grounded (force r H true)) := by
  constructor
  · apply least
    intro i p
    by_cases h : H i
    · simp [step,force,h] at p
    · apply (unroll s i).mp
      simpa only [step,e i h,(extremes r H false) i h] using p
  · apply least
    intro i p
    apply (unroll _ i).mp
    by_cases h : H i
    · simp [step,force,h]
    · simpa only [step,e i h,(extremes r H true) i h] using p

def Stable (r : Rules N) (H cache : Region N) (i : N) :=
  ∀ s, patch H r s → (cache i ↔ grounded s i)

theorem twoTests (r : Rules N) (H cache : Region N) (i : N) :
    Stable r H cache i ↔
      (cache i → grounded (force r H false) i) ∧
      (grounded (force r H true) i → cache i) := by
  constructor
  · exact fun h => ⟨(h _ (extremes _ _ false)).mp,(h _ (extremes _ _ true)).mpr⟩
  · rintro ⟨lo,hi⟩ s m
    exact ⟨fun h => (limits m).1 i (lo h),fun h => hi ((limits m).2 i h)⟩

-- Least set of *flags* to refresh after any allowed patch, given this cache.
theorem leastFlags (r : Rules N) (H cache zone : Region N) :
    (∀ s, patch H r s → ∀ i, ¬ zone i → (cache i ↔ grounded s i)) ↔
    Sub (fun i => ¬ Stable r H cache i) zone := by
  classical
  constructor
  · intro test i bad
    exact Classical.byContradiction fun z => bad (fun s e => test s e i z)
  · intro sub s e i z
    have h : Stable r H cache i := Classical.byContradiction fun n => z (sub _ n)
    exact h s e

theorem missedFlag {r : Rules N} {H cache : Region N} {i : N}
    (no : ¬ Stable r H cache i) :
    ∃ b, ¬ (cache i ↔ grounded (force r H b) i) := by
  classical
  exact Classical.byContradiction fun k => no ((twoTests _ _ _ _).mpr
    ⟨fun a => Classical.byContradiction fun d => k ⟨false,fun f => d (f.mp a)⟩,
     fun a => Classical.byContradiction fun d => k ⟨true,fun f => d (f.mpr a)⟩⟩)

def freshNet (r s : Rules N) : Net N :=
  ⟨fun i => s i ≠ r i,fun j i => ∃ ds ∈ s i, j ∈ ds⟩

theorem structural (r s : Rules N) (cut : Region N)
    (cert : agrees cut (grounded r) (grounded s)) :
    Sub (changed (step r) (step s)) (Walk (freshNet r s) cut) := by
  apply upper
  refine ⟨grow r,grow s,?_,?_,cert⟩
  · rintro i n x y link ⟨ds,m,h⟩
    have eq : s i = r i := Classical.byContradiction n
    have m' : ds ∈ s i := eq.symm ▸ m
    exact ⟨ds,m',fun j hj => link j ⟨ds,m',hj⟩ (h j hj)⟩
  · rintro i n x y link ⟨ds,m,h⟩
    have eq : s i = r i := Classical.byContradiction n
    exact ⟨ds,eq ▸ m,fun j hj => link j ⟨ds,m,hj⟩ (h j hj)⟩

-- No assumption about old rows inside the refresh region is necessary.
-- "cut" cannot be a set of names: stability on it is a separate premise.
theorem byCone (r s : Rules N) (cut zone : Region N)
    (cert : agrees cut (grounded r) (grounded s))
    (cover : Sub (Walk (freshNet r s) cut) zone) (i : N) (out : ¬ zone i) :
    grounded r i ↔ grounded s i :=
  Classical.byContradiction fun diff => out (cover i (structural r s cut cert i diff))

-- A ranked support certifies outside positives. Outside negatives require a blocker
-- in EVERY alternative. Both tests inspect the *current* rows, not their old hashes.
def Fence (r : Rules N) (H cache : Region N) (rank : N → Nat) :=
  ∀ i, ¬ H i →
    (cache i → ∃ ds ∈ r i, ∀ j ∈ ds, ¬ H j ∧ cache j ∧ rank j < rank i) ∧
    (¬ cache i → ∀ ds ∈ r i, ∃ j ∈ ds, ¬ H j ∧ ¬ cache j)

theorem byFence {r : Rules N} {H cache : Region N} {rank : N → Nat}
    (v : Fence r H cache rank) (i : N) (out : ¬ H i) : Stable r H cache i := by
  intro s e
  have pos (k : Nat) : ∀ j, rank j < k → ¬ H j → cache j → grounded s j := by
    induction k with
    | zero => intro j h; omega
    | succ k ih =>
      intro j lt outside yes
      obtain ⟨ds,m,all⟩ := (v j outside).1 yes
      apply (unroll _ _).mp
      refine ⟨ds,?_,?_⟩
      · rw [e j outside]
        exact m
      · intro l ml
        obtain ⟨o,hlt,lt'⟩ := all l ml
        exact ih l (by omega) o hlt
  have neg : Sub (grounded s) (fun j => ¬ H j → cache j) := by
    apply least
    rintro j ⟨ds,m,f⟩ o
    apply Classical.byContradiction
    intro n
    rw [e j o] at m
    obtain ⟨l,u,b,c⟩ := (v j o).2 n ds m
    exact c (f l u b)
  exact ⟨pos (rank i+1) i (Nat.lt_succ_self _) out,fun h => neg i h out⟩

-- The two tests characterize *every* implementable retention claim on the
-- complement. There is no assumption that the last graph was acyclic.
theorem restartAll (r : Rules N) (H cache : Region N) :
    (∀ s, patch H r s → ∀ i, Restart.rebuild H cache (step s) i ↔ grounded s i) ↔
    ∀ i, ¬ H i → Stable r H cache i := by
  constructor
  · intro a i out s m
    exact (Restart.exactRebuild _ _ _ (grow s)).mp (a s m) i out
  · intro a s m
    exact (Restart.exactRebuild _ _ _ (grow s)).mpr (fun i h => a i h s m)

end Live29
