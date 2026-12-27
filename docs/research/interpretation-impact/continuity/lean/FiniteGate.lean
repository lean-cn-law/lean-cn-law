import CutAudit
namespace Audit46
open Policy
variable {W E V : Type} (m : Model W E V)
def look (x y : W) := ∀ e ∈ m.menu, m.read x e = m.read y e
def spans (d r : List W) := ∀ x ∈ d, ∃ y ∈ r, look m x y ∧ m.target x = m.target y
def allPlans (d r : List W) := ∀ p b, fits m r p b → fits m d p b

theorem sufficient (d r : List W) (cover : spans m d r) : allPlans m d r := by
  intro p b ok x hx
  obtain ⟨y,hy,eq,tag⟩ := cover x hx
  obtain ⟨⟨leg,out⟩,le⟩ := ok y hy
  have a : along m m y x p := by
    clear out le ok
    induction p with
    | stop v => trivial
    | ask e l r il ir =>
      rw [legal] at leg
      refine ⟨leg.1,(eq e leg.1).symm,Nat.le_refl _,?_⟩
      split
      · rename_i h
        exact il (by simpa only [h,ite_true] using leg.2)
      · rename_i h
        exact ir (by simpa [h] using leg.2)
  obtain ⟨allowed,same,bound⟩ := transport _ _ _ _ _ a
  exact ⟨⟨allowed,same.trans (out.trans tag.symm)⟩,Nat.le_trans bound le⟩

-- A plan that agrees off the selected observation fibre, but returns
-- the chosen answer there. The prefix uses only permitted tests.
def trap (x : W) (bad : V) (p : Plan E V) : List E → Plan E V
  | [] => .stop bad
  | q :: qs =>
    if m.read x q then .ask q (trap x bad p qs) p else .ask q p (trap x bad p qs)

theorem trapped (x : W) (bad : V) (p : Plan E V) (l : List E) :
    run m x (trap m x bad p l) = bad := by
  induction l with
  | nil => rfl
  | cons q qs ih => cases z : m.read x q <;> simp [trap,z,run,ih]

theorem outside (x y : W) (bad : V) (p : Plan E V) (b : Nat)
    (ok : holds m y p b) (l : List E) (sub : l ⊆ m.menu)
    (diff : ∃ q ∈ l, m.read x q ≠ m.read y q) :
    holds m y (trap m x bad p l) ((l.map m.price).sum + b) := by
  induction l with
  | nil => simp at diff
  | cons q qs ih =>
    have hq := sub (List.mem_cons_self (a := q) (l := qs))
    let t := trap m x bad p qs
    have a : holds m y (if m.read x q = m.read y q then t else p)
        ((qs.map m.price).sum + b) := by
      split
      · rename_i eq
        apply ih (fun i hi => sub (List.mem_cons_of_mem _ hi))
        obtain ⟨e,he,ne⟩ := diff
        rcases List.mem_cons.mp he with rfl|u
        · exact False.elim (ne eq)
        · exact ⟨_,u,ne⟩
      · exact ⟨ok.1,Nat.le_trans ok.2 (Nat.le_add_left _ _)⟩
    cases ex : m.read x q <;> cases ey : m.read y q <;>
      simp [holds,good,trap,legal,cost,run,ex,ey,t,hq,Nat.add_assoc] at a ⊢ <;> exact a

theorem required (d r : List W) (different : ∀ v : V, ∃ u, u ≠ v)
    (ok : allPlans m d r) {p : Plan E V} {b : Nat} (yes : fits m r p b) :
    spans m d r := by
  intro x hx
  have has : ∃ y ∈ r, look m x y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨bad,ne⟩ := different (m.target x)
    have full : fits m r (trap m x bad p m.menu) ((m.menu.map m.price).sum + b) := by
      intro y hy
      apply outside m x y bad p b (yes y hy) _ (fun _ z => z)
      apply Classical.byContradiction
      intro lost
      exact no ⟨y,hy,fun e he => Classical.byContradiction fun diff => lost ⟨e,he,diff⟩⟩
    have got := (ok _ _ full x hx).1.2
    rw [trapped] at got
    exact ne got
  obtain ⟨y,hy,h⟩ := has
  obtain ⟨⟨leg,res⟩,_⟩ := ok _ _ yes x hx
  exact ⟨y,hy,h,res.symm.trans ((indistinguishable m p x y leg h).trans (yes y hy).1.2)⟩

variable [DecidableEq V] [Inhabited V]
theorem criterion (d r : List W) (different : ∀ v : V, ∃ u, u ≠ v) (c : Nat)
    (bound : ∀ q ∈ m.menu, m.price q ≤ c) :
    allPlans m d r ↔ ¬ separates m r ∨ spans m d r := by
  constructor
  · intro h
    by_cases sep : separates m r
    · obtain ⟨p,hp⟩ := (certified m _ _).mp ((boundary m r c bound).mpr sep)
      exact .inr (required m d r different h hp)
    · exact .inl sep
  · rintro (fail|cover)
    · exact fun p b yes => False.elim (fail (must_separate m r p fun y hy => (yes y hy).1))
    · exact sufficient m d r cover

variable {X A : Type} (f : Packet X A W E V)
theorem finiteGate (c : Evidence f) (keep : W → Bool)
    (live : Policy.live f.history = true) (ne : ∃ w, w ∈ f.rows)
    (different : ∀ v : V, ∃ u, u ≠ v) :
    (panel f).counter.covers (selected keep) ↔
      ¬ separates (tab f) (f.rows.filter keep) ∨ spans (tab f) f.rows (f.rows.filter keep) := by
  rw [← tests f c,← criterion _ _ _ different _ (bounded f)]
  constructor
  · intro eq p b ok
    apply ((fixed f c p b).mp (((eq (p,b) ⟨live,ne⟩).mp ?_))).2.2
    exact fun i k hi => ok i (List.mem_filter.mpr ⟨hi,k⟩)
  · intro h z d
    constructor
    · intro passes
      apply (fixed f c z.1 z.2).mpr
      exact ⟨live,ne,h _ _ (fun i hi => passes i (List.mem_filter.mp hi).2 (List.mem_filter.mp hi).1)⟩
    · exact fun t => benign f c _ z d t

-- The finite premise has no quantifiers over executable plans.
theorem jointMinimum (c : Evidence f) (keep : W → Bool)
    (live : Policy.live f.history = true) (ne : ∃ w, w ∈ f.rows.filter keep)
    (different : ∀ v : V, ∃ u, u ≠ v)
    (gate : ¬ separates (tab f) (f.rows.filter keep) ∨ spans (tab f) f.rows (f.rows.filter keep))
    (t : Schedule X A W E V) (later : anchored t) (s n : Nat) :
    Horizon.value s (fast f keep t) = some n ↔
      (∃ p, works p s n (.review f t)) ∧ ∀ k, (∃ p, works p s k (.review f t)) → n ≤ k := by
  obtain ⟨w,hw⟩ := ne
  have yes := (finiteGate f c keep live ⟨w,(List.mem_filter.mp hw).1⟩ different).mpr gate
  exact auditedOptimum f c keep ⟨w,hw⟩ yes t later s n

end Audit46
