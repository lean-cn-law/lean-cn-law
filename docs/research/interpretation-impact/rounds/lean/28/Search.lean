namespace Search29
variable {A : Type}
def best (cost : A → Nat) : List A → Option A
  | [] => none
  | a::xs => match best cost xs with
    | none => some a
    | some b => if cost a ≤ cost b then some a else some b

def Spec (cost : A → Nat) (xs : List A) : Option A → Prop
  | none => xs = []
  | some a => a ∈ xs ∧ ∀ b ∈ xs, cost a ≤ cost b

theorem optimum (c : A → Nat) (xs : List A) : Spec c xs (best c xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [best]
    cases e : best c xs with
    | none =>
      rw [e] at ih
      change xs = [] at ih
      subst xs
      simp [Spec]
    | some b =>
      rw [e] at ih
      change b ∈ xs ∧ ∀ z ∈ xs, c b ≤ c z at ih
      by_cases h : c a ≤ c b
      · simp only [ite_eq_left h,Spec]
        refine ⟨List.mem_cons_self,?_⟩
        intro x m
        rcases List.mem_cons.mp m with rfl|v
        · exact Nat.le_refl _
        · exact Nat.le_trans h (ih.2 _ v)
      · simp only [ite_eq_right h,Spec]
        refine ⟨List.mem_cons_of_mem _ ih.1,?_⟩
        intro x m
        rcases List.mem_cons.mp m with rfl|v
        · omega
        · exact ih.2 _ v

def seek (c : A → Nat) (f : A → Bool) (xs : List A) := best c (xs.filter f)
theorem minimal (c : A → Nat) (f : A → Bool) (xs : List A) {x}
    (h : seek c f xs = some x) :
    x ∈ xs ∧ f x = true ∧ ∀ z ∈ xs, f z = true → c x ≤ c z := by
  have p := optimum c (xs.filter f)
  unfold seek at h
  rw [h] at p
  simp only [Spec] at p
  obtain ⟨a,b⟩ := List.mem_filter.mp p.1
  exact ⟨a,b,fun y m v => p.2 y (List.mem_filter.mpr ⟨m,v⟩)⟩

theorem noneIff (c : A → Nat) (f : A → Bool) (xs : List A) :
    seek c f xs = none ↔ ∀ x ∈ xs, f x ≠ true := by
  constructor
  · intro h x m v
    have p := optimum c (xs.filter f)
    unfold seek at h
    rw [h] at p
    have a := List.mem_filter.mpr (show x ∈ xs ∧ f x = true from ⟨m,v⟩)
    change xs.filter f = [] at p
    rw [p] at a
    contradiction
  · intro h
    cases e : seek c f xs with
    | none => rfl
    | some x =>
      obtain ⟨m,v,_⟩ := minimal _ _ _ e
      exact (h _ m v).elim

def delta (p q : A → Bool) (x : A) := p x != q x
theorem noDifference (c : A → Nat) (p q : A → Bool) (xs : List A)
    (all : ∀ x, x ∈ xs) :
    seek c (delta p q) xs = none ↔ ∀ x, p x = q x := by
  rw [noneIff]
  simp [delta,all]

def blocks (rows : List A) (obs : A → A → Bool) (x : A) :=
  rows.all (fun r => !(obs x r))
theorem blockSpec (rows : List A) (obs : A → A → Bool) (x : A) :
    blocks rows obs x = true ↔ ∀ r ∈ rows, obs x r = false := by simp [blocks]

theorem economical {B : Type} (rows : List A) (same : B → A → A → Bool)
    (x : A) (c : B → Nat) (views : List B)
    (all : ∀ v, v ∈ views) {v : B}
    (h : seek c (fun u => blocks rows (same u) x) views = some v) :
    (∀ y ∈ rows, same v x y = false) ∧
    ∀ u, c u < c v → ∃ y ∈ rows, same u x y = true := by
  obtain ⟨_,p,m⟩ := minimal _ _ _ h
  refine ⟨(blockSpec _ _ _).mp p,?_⟩
  intro u lt
  apply Classical.byContradiction
  intro no
  have k : blocks rows (same u) x = true := by
    refine (blockSpec _ _ _).mpr ?_
    intro r hr
    cases e : same u x r with
    | false => rfl
    | true => exact (no ⟨r,hr,e⟩).elim
  exact Nat.not_le_of_lt lt (m u (all u) k)
end Search29

#print axioms Search29.optimum
#print axioms Search29.minimal
#print axioms Search29.noneIff
#print axioms Search29.noDifference
#print axioms Search29.blockSpec
#print axioms Search29.economical
