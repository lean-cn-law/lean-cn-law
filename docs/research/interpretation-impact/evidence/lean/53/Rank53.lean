import Prior48
namespace Rank53
variable {X Y K : Type}
/-- Representatives after free, certified equalities have been contracted. -/
def tags [DecidableEq Y] (f : X → Y) : List X → List Y
  | [] => []
  | x::xs => if f x ∈ tags f xs then tags f xs else f x :: tags f xs
def rank [DecidableEq Y] (xs : List X) (f : X → Y) := (tags f xs).length
def stable (xs : List X) (k : X → K) (f : X → Y) :=
  ∀ x ∈ xs, ∀ y ∈ xs, k x = k y → f x = f y
def agree (es : List (X × X)) (f : X → Y) := ∀ p ∈ es, f p.1 = f p.2
def certifies (xs : List X) (k : X → K) (es : List (X × X)) :=
  ∀ f : X → Bool, agree es f → stable xs k f

theorem member [DecidableEq Y] (f : X → Y) (xs : List X) (y : Y) :
    y ∈ tags f xs ↔ ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil => simp [tags]
  | cons a xs ih =>
    rw [tags]
    split
    · rename_i h
      constructor
      · intro m
        obtain ⟨x,mx,e⟩ := ih.mp m
        exact ⟨x,List.mem_cons_of_mem _ mx,e⟩
      · rintro ⟨x,m,rfl⟩
        rcases List.mem_cons.mp m with rfl|u
        · exact h
        · exact ih.mpr ⟨x,u,rfl⟩
    · simp [ih,eq_comm]

theorem unique [DecidableEq Y] (f : X → Y) (xs : List X) : (tags f xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [tags]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem original [DecidableEq X] (xs : List X) (no : xs.Nodup) : rank xs id = xs.length := by
  apply Nat.le_antisymm
  · apply (unique id xs).length_le_of_subset
    intro x m
    obtain ⟨u,h,rfl⟩ := (member id xs x).mp m
    exact h
  · apply no.length_le_of_subset
    exact fun x m => (member id xs x).mpr ⟨x,m,rfl⟩

theorem contracts [DecidableEq K] [DecidableEq Y] (xs : List X) (k : X → K) (f : X → Y)
    (st : stable xs k f) : rank xs f ≤ rank xs k := by
  unfold rank
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have prev := ih (fun a ha b hb =>
      st a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [tags,tags]
    by_cases h : k x ∈ tags k xs
    · obtain ⟨y,m,e⟩ := (member _ _ _).mp h
      have q := (member f xs (f x)).mpr
        ⟨y,m,st y (List.mem_cons_of_mem _ m) x List.mem_cons_self e⟩
      rwa [ite_eq_left h,ite_eq_left q]
    · rw [ite_eq_right h,List.length_cons]
      split
      · omega
      · exact Nat.succ_le_succ prev

def merge [DecidableEq X] (g : X → X) (p : X × X) (x : X) :=
  if g x = g p.1 then g p.2 else g x
def reduce [DecidableEq X] : List (X × X) → X → X
  | [] => id
  | p::ps => merge (reduce ps) p

theorem coalesced [DecidableEq X] (es : List (X × X)) : agree es (reduce es) := by
  induction es with
  | nil => intro p h;cases h
  | cons p ps ih =>
    intro q m
    rw [reduce]
    rcases List.mem_cons.mp m with rfl|u
    · simp [merge]
    · simp only [merge,ih _ u]

theorem oneDrop [DecidableEq X] (xs : List X) (g : X → X) (p : X × X) :
    rank xs g ≤ rank xs (merge g p) + 1 := by
  change (tags g xs).length ≤ (g p.1 :: tags (merge g p) xs).length
  apply (unique g xs).length_le_of_subset
  intro y m
  obtain ⟨x,mx,rfl⟩ := (member _ _ _).mp m
  by_cases e : g x = g p.1
  · exact List.mem_cons.mpr (.inl e)
  · exact List.mem_cons_of_mem _ ((member _ _ _).mpr ⟨x,mx,by simp [merge,e]⟩)

theorem loss [DecidableEq X] (xs : List X) (es : List (X × X)) :
    rank xs id ≤ rank xs (reduce es) + es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons p es ih =>
    have t := oneDrop xs (reduce es) p
    rw [reduce,List.length_cons]
    omega

/-- On an all-equal run, even comparisons across different keys can
eliminate at most one independent Boolean label per query. -/
theorem lower [DecidableEq X] [DecidableEq K] (xs : List X) (k : X → K)
    (es : List (X × X)) (h : certifies xs k es) :
    rank xs id ≤ rank xs k + es.length := by
  have st : stable xs k (reduce es) := by
    intro a ma b mb e
    let label := fun x => decide (reduce es a = reduce es x)
    have yes : agree es label := by
      intro p m
      simp only [label,coalesced es p m]
    have w := h label yes a ma b mb e
    exact of_decide_eq_true (w.symm.trans (decide_eq_true rfl))
  exact Nat.le_trans (loss xs es) (Nat.add_le_add_right (contracts _ _ _ st) _)
end Rank53

#print axioms Rank53.member
#print axioms Rank53.unique
#print axioms Rank53.original
#print axioms Rank53.contracts
#print axioms Rank53.coalesced
#print axioms Rank53.oneDrop
#print axioms Rank53.loss
#print axioms Rank53.lower
