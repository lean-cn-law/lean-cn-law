namespace Restart
open Loop FiniteLoop Audit
variable {N : Type}

-- U is the region to solve afresh. Only its complement reuses the old cache.
open Classical in
noncomputable def fill (u : Region N) (cache : Region N)
    (x : Region (Subtype u)) (i : N) : Prop :=
  if h : u i then x ⟨i,h⟩ else cache i
def block (u : Region N) (cache : Region N) (f : Step N) : Step (Subtype u) :=
  fun x i => f (fill u cache x) i.val

theorem fillMono (u cache : Region N) (x y : Region (Subtype u)) (le : Sub x y) :
    Sub (fill u cache x) (fill u cache y) := by
  intro i
  by_cases a : u i
  · simpa [fill,a] using le ⟨i,a⟩
  · simp [fill,a]
theorem blockMono (u cache : Region N) (f : Step N) (m : Mono f) :
    Mono (block u cache f) :=
  fun x y le j => m _ _ (fillMono u cache x y le) j.val
def rebuild (u cache : Region N) (f : Step N) :=
  fill u cache (mu (block u cache f))

theorem exactRebuild (u cache : Region N) (f : Step N) (mf : Mono f) :
    (∀ i, rebuild u cache f i ↔ mu f i) ↔
      ∀ i, ¬u i → (cache i ↔ mu f i) := by
  constructor
  · intro ok i hi
    simpa [rebuild,fill,hi] using ok i
  · intro outside
    let y : Region (Subtype u) := fun j => mu f j.val
    have same : fill u cache y = mu f := by
      funext i
      by_cases a : u i
      · simp [fill,a,y]
      · simp [fill,a,outside i a]
    have sub : Sub (mu (block u cache f)) y := by
      apply least
      intro i
      unfold block
      rw [same]
      exact (fixed f mf i.val).mp
    have ub : Sub (rebuild u cache f) (mu f) := by
      have z := fillMono u cache _ _ sub
      rw [same] at z
      exact z
    have pref : Sub (f (rebuild u cache f)) (rebuild u cache f) := by
      intro i h
      by_cases a : u i
      · have b := (fixed _ (blockMono u cache f mf) ⟨i,a⟩).mp h
        simpa [rebuild,fill,a] using b
      · have b := (outside i a).mpr ((fixed f mf i).mp (mf _ _ ub i h))
        simpa [rebuild,fill,a] using b
    exact fun i => ⟨ub i,least f _ pref i⟩

theorem minimal (allowed : Net N → Prop) (s u : Region N) :
    (∀ g, allowed g → ∀ f h, pair g s f h →
      ∀ j, rebuild u (mu f) h j ↔ mu h j) ↔ Sub (possible allowed s) u := by
  rw [← leastAcross]
  constructor
  · intro ok g a f h p i diff
    exact Classical.byContradiction (fun ex =>
      diff ((exactRebuild u (mu f) h p.2.1).mp (ok g a f h p) i ex))
  · intro le g a f h p
    apply (exactRebuild u (mu f) h p.2.1).mpr
    intro i skip
    exact Classical.byContradiction (fun diff => skip (le g a f h p i diff))

theorem localBound (u cache : Region N) (f : Step N) (mf : Mono f)
    (sound : ∀ i, ¬u i → (cache i ↔ mu f i))
    (xs : List (Subtype u)) (cover : ∀ i, i ∈ xs) (i : N) :
    fill u cache (stage (block u cache f) xs.length) i ↔ mu f i := by
  have eq : stage (block u cache f) xs.length = mu (block u cache f) :=
    funext (fun j => propext (atBound _ (blockMono u cache f mf) xs cover j))
  rw [eq]
  exact (exactRebuild u cache f mf).mpr sound i
end Restart

#print axioms Restart.fillMono
#print axioms Restart.blockMono
#print axioms Restart.exactRebuild
#print axioms Restart.minimal
#print axioms Restart.localBound
