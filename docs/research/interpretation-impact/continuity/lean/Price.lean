import Joint

namespace Policy
variable {W Q V : Type} (m u : Model W Q V)

-- Sufficient transport of an old minimax lower bound to the new snapshot.
-- Only old feasible rows must have representatives. New tests are a subset.
theorem harder_of (d e : List W)
    (allowed : ∀ q ∈ u.menu, q ∈ m.menu ∧ m.price q ≤ u.price q)
    (mirror : ∀ x ∈ d, ∃ y ∈ e, m.target x = u.target y ∧
        ∀ q ∈ u.menu, m.read x q = u.read y q) :
    harder m u d e := by
  intro p b h x hx
  obtain ⟨y,hy,t,r⟩ := mirror x hx
  have build : ∀ z, legal u y z → along u m y x z := by
    intro z
    induction z with
    | stop v => exact fun _ => trivial
    | ask q l a il ia =>
      rw [legal,along]
      rintro ⟨hq,k⟩
      refine ⟨(allowed q hq).1,(r q hq).symm,(allowed q hq).2,?_⟩
      cases z : u.read y q with
      | false => simp [z] at k;exact ia k
      | true => simp [z] at k;exact il k
  obtain ⟨⟨ok,out⟩,le⟩ := h y hy
  obtain ⟨lk,v,c⟩ := transport u m y x p (build p ok)
  exact ⟨⟨lk,v.trans (out.trans t.symm)⟩,Nat.le_trans c le⟩

theorem drift_bounds {d e : List W} (a b : Nat)
    (old : optimum m d a) (fresh : optimum u e b) (hard : harder m u d e) :
    a ≤ b := by
  obtain ⟨p,h⟩ := fresh.1
  exact old.2 b ⟨p,hard p b h⟩

-- A fixed checklist must hit every disagreeing pair with its summed cost.
def fixed (d : List W) (qs : List Q) :=
  qs ⊆ m.menu ∧ ∀ x ∈ d, Nested.pins (fun y => y ∈ d)
    m.read m.target x (fun q => q ∈ qs)

theorem fixed_iff (d : List W) (qs : List Q) :
    fixed m d qs ↔ qs ⊆ m.menu ∧
      ∀ x ∈ d, ∀ y ∈ d, m.target x ≠ m.target y →
        ∃ q ∈ qs, m.read x q ≠ m.read y q := by
  simp only [fixed,Nested.separates]

-- Directly construct an adaptive competitor bounded by the fixed bill.
-- Induct over the listed checks, dropping the current one in both fibres.
theorem fixed_upper [Inhabited V] (d : List W) (qs : List Q) (h : fixed m d qs) :
    attainable m d (qs.map m.price).sum := by
  induction qs generalizing d with
  | nil =>
    cases d with
    | nil => exact ⟨.stop default,fun _ e => nomatch e⟩
    | cons x xs =>
      refine ⟨.stop (m.target x),?_⟩
      intro y hy
      have z := h.2 x (by simp) y hy (fun q hq => nomatch hq)
      exact ⟨⟨trivial,z⟩,Nat.zero_le _⟩
  | cons q qs ih =>
    have sub : ∀ b, fixed m (branch m d q b) qs := by
      intro b
      refine ⟨fun _ hx => h.1 (List.mem_cons_of_mem _ hx),?_⟩
      intro x hx y hy k
      obtain ⟨dx,ex⟩ := (member m).mp hx
      obtain ⟨dy,ey⟩ := (member m).mp hy
      apply h.2 x dx y dy
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hs
      · exact ex.trans ey.symm
      · exact k i hs
    obtain ⟨l,hl⟩ := ih _ (sub true)
    obtain ⟨r,hr⟩ := ih _ (sub false)
    refine ⟨.ask q l r,?_⟩
    by_cases non : ∃ w, w ∈ d
    · obtain ⟨w,hw⟩ := non
      apply (ask_iff m _ w hw _ _ _ _).2
      have hq : q ∈ m.menu := h.1 (by simp)
      simp only [List.map_cons,List.sum_cons,Nat.add_sub_cancel_left]
      exact ⟨hq,Nat.le_add_right _ _,hl,hr⟩
    · exact fun w hw => False.elim (non ⟨w,hw⟩)
end Policy
