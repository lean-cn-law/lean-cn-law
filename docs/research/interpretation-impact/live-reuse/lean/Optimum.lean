import Ranked
namespace Live29
open Loop
variable {N : Type}

-- With a correct old cache, the minimal set of flags is also safe as an
-- independent replacement region: reclassifying the region once is enough.
def region (r : Rules N) (H : Region N) : Region N :=
  fun i => ¬ Stable r H (grounded r) i

theorem extremeInterval (r : Rules N) (H : Region N) (i : N) :
    region r H i ↔ ¬ grounded (force r H false) i ∧ grounded (force r H true) i := by
  classical
  have limits' := limits (show patch H r r from fun _ _ => rfl)
  constructor
  · intro n
    constructor
    · intro l
      exact n ((twoTests _ _ _ _).mpr ⟨fun _ => l,fun _ => limits'.1 i l⟩)
    · apply Classical.byContradiction
      intro nh
      exact n ((twoTests _ _ _ _).mpr
          ⟨fun g => False.elim (nh (limits'.2 i g)),fun h => False.elim (nh h)⟩)
  · rintro ⟨l,h⟩ yes
    have u := (twoTests _ _ _ _).mp yes
    exact l (u.1 (u.2 h))

theorem includesEdits (r : Rules N) (H : Region N) : Loop.Sub H (region r H) := by
  intro i hi
  apply (extremeInterval _ _ _).mpr
  constructor
  · intro h
    have x := (unroll _ _).mpr h
    simp [step, force, hi] at x
  · apply (unroll _ _).mp
    simp [step,force,hi]

theorem unchangedOutside {r : Rules N} {H : Region N} {i : N}
    (b : Bool) (out : ¬ region r H i) :
    force r H b i = force r (region r H) b i := by
  have h : ¬ H i := fun hi => out (includesEdits _ _ _ hi)
  simp [force,h,out]

theorem lowerPreserved (r : Rules N) (H : Region N) :
    Loop.Sub (grounded (force r H false)) (grounded (force r (region r H) false)) := by
  classical
  let a := force r H false
  let b := force r (region r H) false
  let z := fun i => grounded a i ∧ grounded b i
  have closed : Loop.Sub (step a z) z := by
    intro i p
    have low : grounded a i := (unroll _ _).mp (grow a _ _ (fun _ x => x.1) i p)
    have out : ¬ region r H i := fun k => ((extremeInterval r H i).mp k).1 low
    refine ⟨low,(unroll b i).mp ?_⟩
    have e : a i = b i := unchangedOutside false out
    have h := grow a z (grounded b) (fun _ x => x.2) i p
    simpa only [step,e] using h
  exact fun i h => (least (step a) z closed i h).2

theorem upperPreserved (r : Rules N) (H : Region N) :
    Loop.Sub (grounded (force r (region r H) true)) (grounded (force r H true)) := by
  classical
  apply least
  intro i h
  by_cases inside : region r H i
  · exact ((extremeInterval r H i).mp inside).2
  · apply (unroll _ _).mp
    simpa only [step,unchangedOutside true inside] using h

theorem onePass (r : Rules N) (H : Region N) :
    ∀ i, ¬ region r H i → Stable r (region r H) (grounded r) i := by
  classical
  intro i outside
  have h : Stable r H (grounded r) i := Classical.byContradiction outside
  obtain ⟨lo,hi⟩ := (twoTests _ _ _ _).mp h
  exact (twoTests _ _ _ _).mpr ⟨fun x => lowerPreserved r H i (lo x),
    fun x => hi (upperPreserved r H i x)⟩

theorem idempotent (r : Rules N) (H : Region N) :
    region r (region r H) = region r H := by
  funext i
  apply propext
  exact ⟨fun no => Classical.byContradiction fun k => no (onePass r H i k),
    includesEdits r (region r H) i⟩

theorem fenceTransport {r s : Rules N} {z cache : Region N} {rank : N → Nat}
    (a : Fence r z cache rank) (b : patch z r s) : Fence s z cache rank := by
  intro i out
  rw [b i out]
  exact a i out

/- The same ranked certificate survives every edit confined to H. Any smaller
   zone omits a conflict exposed by at least one of the two extremal edits. -/
theorem optimum (all : List N) (cover : ∀ i, i ∈ all) (r : Rules N) (H : Region N) :
    (∃ rank, ∀ s, patch H r s → Fence s (region r H) (grounded r) rank) ∧
    (∀ z : Region N, (∀ s, patch H r s → ∀ i, ¬ z i → (grounded r i ↔ grounded s i)) →
      Loop.Sub (region r H) z) ∧
    ∀ i, region r H i → ∃ b, ¬ (grounded r i ↔ grounded (force r H b) i) := by
  obtain ⟨rank,a⟩ := rankExists all cover r _ _ (onePass r H)
  exact ⟨⟨rank,fun _ e => fenceTransport a (fun i out => e i (fun h => out (includesEdits _ _ i h)))⟩,
    fun z => (leastFlags _ _ _ z).mp,fun _ => missedFlag⟩

-- Executable flag certificate. Completeness concerns a supplied valid rank, not
-- every attempted rank. Invalid rank/partition always takes the safe fallback.
theorem checkComplete [DecidableEq N] {all dirty : List N}
    {r : Rules N} {old : N → Bool} {rank : N → Nat}
    (a : Fence r (fun i => i ∈ dirty) (fun i => old i = true) rank) :
    check all dirty r old rank = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases h : i ∈ dirty
  · simp [h]
  · have v := a i h
    cases t : old i <;>
      simp [h,t,List.any_eq_true,List.all_eq_true,and_assoc] at v ⊢ <;> exact v

theorem certifiedMinimum [DecidableEq N] (all dirty : List N) (cover : ∀ i, i ∈ all)
    (r : Rules N) (H : Region N)
    (exactList : ∀ i, i ∈ dirty ↔ region r H i) :
    ∃ rank, ∀ s, patch H r s →
      check all dirty s (recalc r all.length) rank = true ∧
      ∀ i, update dirty s (recalc r all.length) dirty.length i = recalc s all.length i := by
  obtain ⟨rank,f⟩ := (optimum all cover r H).1
  refine ⟨rank,fun s m => ?_⟩
  have hot : (fun i => i ∈ dirty) = region r H := funext (fun i => propext (exactList i))
  have old : (fun i => recalc r all.length i = true) = grounded r :=
    funext (fun i => propext (recalcOK _ _ cover i))
  have a : Fence s (fun i => i ∈ dirty) (fun i => recalc r all.length i = true) rank := by
    rw [hot,old]
    exact f s m
  have pass : check all dirty s (recalc r all.length) rank = true := checkComplete a
  refine ⟨pass,fun i => ?_⟩
  have h := (fullAgreement all dirty cover s (recalc r all.length) rank i).trans
    (recalcOK s all cover i).symm
  simp only [decideFlags,pass,ite_true] at h
  exact Bool.eq_iff_iff.mpr h

end Live29
