import Menu

namespace S4Menu
open Pool52
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (xs : List W)

-- A complete enumeration of sets, including the empty set.
def choices : List Q → List (List Q)
  | [] => [[]]
  | q :: qs => choices qs ++ (choices qs).map (q :: ·)

theorem origin (s : List Q) (h : s ∈ choices menu) : s ⊆ menu := by
  induction menu generalizing s with
  | nil =>
    simp [choices] at h
    subst s
    exact List.Subset.refl _
  | cons q qs ih =>
    rw [choices,List.mem_append,List.mem_map] at h
    rcases h with m | ⟨t,m,rfl⟩
    · exact fun _ u => List.mem_cons_of_mem _ (ih _ m u)
    · intro a v
      rcases List.mem_cons.mp v with rfl|u
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (ih _ m u)

theorem listed : menu ∈ choices menu := by
  induction menu with
  | nil => simp [choices]
  | cons q qs ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨qs,ih,rfl⟩)

theorem cheaper (p : Q → Bool) (s : List Q) :
    total price (s.filter p) ≤ total price s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons q qs ih => cases e : p q <;> simp only [List.filter_cons,e,Bool.false_eq_true,
      ↓reduceIte,total] <;> omega

theorem pay [DecidableEq Q] (q : Q) (s : List Q) (m : q ∈ s) :
    price q + total price (s.filter fun x => decide (x ≠ q)) ≤ total price s := by
  induction s with
  | nil => cases m
  | cons i t ih =>
    by_cases h : i = q
    · subst i
      simpa [List.filter_cons,total] using Nat.add_le_add_left
        (cheaper price (fun x => decide (x ≠ q)) t) (price q)
    · have hq := ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))
      simp only [List.filter_cons,h,ne_eq,not_false_eq_true,decide_true,↓reduceIte,total] at hq ⊢
      omega

-- Covers arbitrary lists, including repeated questions and other orders.
theorem normal (s : List Q) (sub : s ⊆ menu) :
    ∃ t ∈ choices menu, s ⊆ t ∧ total price t ≤ total price s := by
  classical
  induction menu generalizing s with
  | nil =>
    have e : s = [] := by cases s with
      | nil => rfl
      | cons q t => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
    subst s
    exact ⟨[],listed _,List.Subset.refl _,Nat.le_refl _⟩
  | cons q qs ih =>
    by_cases h : q ∈ s
    · let u := s.filter fun i => decide (i ≠ q)
      have v : u ⊆ qs := by
        intro i m
        obtain ⟨a,b⟩ := List.mem_filter.mp m
        exact (List.mem_cons.mp (sub a)).resolve_left (of_decide_eq_true b)
      obtain ⟨t,m,a,b⟩ := ih u v
      refine ⟨q::t,List.mem_append_right _ (List.mem_map.mpr ⟨t,m,rfl⟩),?_,
        Nat.le_trans (Nat.add_le_add_left b _) (pay price q s h)⟩
      intro i mi
      by_cases e : i = q
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (a (List.mem_filter.mpr ⟨mi,decide_eq_true e⟩))
    · have v : s ⊆ qs := by
        intro i m
        exact (List.mem_cons.mp (sub m)).resolve_left (fun e => h (e ▸ m))
      obtain ⟨t,m,a,b⟩ := ih s v
      exact ⟨t,List.mem_append_left _ m,a,b⟩

variable [DecidableEq R] [DecidableEq A]
def test (focus : W → Bool) (s : List Q) : Bool :=
  xs.all fun x => !focus x || xs.all fun y =>
    decide (out x = out y) || s.any fun q => decide (read x q ≠ read y q)
def select (focus : W → Bool) :=
  Search29.seek (total price) (test read out xs focus) (choices menu)

theorem check (focus : W → Bool) (s : List Q) :
    test read out xs focus s = true ↔ works read out xs focus s := by
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.any_eq_true]
  constructor
  · intro h x m a
    apply (point_iff ..).mpr
    intro y n d
    exact ((h x m).resolve_left (by simp [a]) y n).resolve_left d
  · intro h x m
    by_cases a : focus x = true
    · right
      intro y n
      by_cases e : out x = out y
      · exact .inl e
      · exact .inr ((point_iff ..).mp (h x m a) y n e)
    · exact .inl (by simp [a])

theorem select_minimum (focus : W → Bool) {s : List Q}
    (h : select read out price menu xs focus = some s) :
    costed read out price menu xs focus s := by
  obtain ⟨m,e,l⟩ := Search29.minimal _ _ _ h
  refine ⟨origin menu s m,(check ..).mp e,?_⟩
  intro t n ok
  obtain ⟨u,i,a,b⟩ := normal price menu t n
  exact Nat.le_trans (l _ i ((check ..).mpr (extendDocs _ _ _ a _ ok))) b

theorem select_none (focus : W → Bool) :
    select read out price menu xs focus = none ↔ failure read out xs focus menu := by
  rw [select,Search29.noneIff,← failed]
  exact ⟨fun no ok => no menu (listed _) ((check ..).mpr ok),
    fun no t m ok => no (extendDocs _ _ _ (origin _ t m) _ ((check ..).mp ok))⟩

def atRow [DecidableEq W] (x : W) (w : W) := decide (w = x)
omit [DecidableEq R] [DecidableEq A] in
theorem at_iff [DecidableEq W] (x : W) (m : x ∈ xs) (s : List Q) :
    works read out xs (atRow x) s ↔ point read out xs x s := by
  constructor
  · exact fun h => h x m (by simp [atRow])
  · intro h w _ a
    have e : w = x := of_decide_eq_true a
    exact e.symm ▸ h

end S4Menu
