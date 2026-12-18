namespace Certificate
variable {N W Y Z : Type}
def solves (allowed : W → Prop) (read : W → N → Y) (target : W → Z)
    (now : W) (s : N → Prop) :=
  ∀ w, allowed w → (∀ i, s i → read w i = read now i) → target w = target now

theorem hits (a : W → Prop) (r : W → N → Y) (q : W → Z)
    (w : W) (s : N → Prop) :
    solves a r q w s ↔
    ∀ v, a v → q v ≠ q w → ∃ i, s i ∧ r v i ≠ r w i := by
  constructor
  · intro h v av diff
    apply Classical.byContradiction
    intro no
    apply diff
    apply h v av
    intro i hi
    exact Classical.byContradiction (fun ne => no ⟨i,hi,ne⟩)
  · intro h v av eq
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,m,e⟩ := h v av diff
    exact e (eq i m)

theorem indispensable (a : W → Prop) (r : W → N → Y) (q : W → Z)
    (w : W) (s : N → Prop) (j : N) (ok : solves a r q w s) :
    (¬ solves a r q w (fun i => s i ∧ i ≠ j)) ↔
    ∃ v, a v ∧ q v ≠ q w ∧ r v j ≠ r w j ∧
        ∀ i, s i → i ≠ j → r v i = r w i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro v av agree
    apply Classical.byContradiction
    intro diff
    have other : ∀ i, s i → i ≠ j → r v i = r w i :=
      fun i m ne => agree i ⟨m,ne⟩
    have same : r v j = r w j :=
      Classical.byContradiction (fun ne => no ⟨v,av,diff,ne,other⟩)
    apply diff
    apply ok v av
    intro i m
    by_cases h : i = j
    · exact h.symm ▸ same
    · exact other i m h
  · rintro ⟨v,av,diff,_,other⟩ h
    exact diff (h v av (fun i m => other i m.1 m.2))

-- All sublists of a finite catalogue, including the empty certificate.
def picks : List N → List (List N)
  | [] => [[]]
  | x :: xs => picks xs ++ (picks xs).map (x :: ·)

theorem complete (s xs : List N) : s ∈ picks xs ↔ s.Sublist xs := by
  constructor
  · induction xs generalizing s with
    | nil => simp [picks]
    | cons x xs ih =>
      simp only [picks,List.mem_append,List.mem_map]
      rintro (m|⟨t,m,rfl⟩)
      · exact .cons _ (ih _ m)
      · exact .cons_cons _ (ih _ m)
  · intro h
    induction h with
    | slnil => simp [picks]
    | cons a _ ih => exact List.mem_append_left _ ih
    | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def cheapest (cost : N → Nat) : List N → Option N
  | [] => none
  | x :: xs => match cheapest cost xs with
    | none => some x
    | some y => if cost x ≤ cost y then some x else some y

theorem best (cost : N → Nat) (xs : List N) :
    (cheapest cost xs = none ↔ xs = []) ∧
    ∀ z, cheapest cost xs = some z → z ∈ xs ∧ ∀ u ∈ xs, cost z ≤ cost u := by
  induction xs with
  | nil => simp [cheapest]
  | cons x xs ih =>
    cases h : cheapest cost xs with
    | none =>
      have q := ih.1.mp h
      subst xs
      simp [cheapest]
    | some y =>
      have ⟨m,k⟩ := ih.2 y h
      simp only [cheapest,h]
      split
      · rename_i xy
        exact ⟨by simp, by
          intro z e
          cases e
          refine ⟨by simp,?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl|a
          · exact Nat.le_refl _
          · exact Nat.le_trans xy (k u a)⟩
      · rename_i xy
        exact ⟨by simp, by
          intro z e
          cases e
          refine ⟨List.mem_cons_of_mem _ m,?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl|a
          · omega
          · exact k u a⟩

def optimum (xs : List N) (test : List N → Bool) (cost : List N → Nat) :=
  cheapest cost ((picks xs).filter test)

-- Accepts arbitrary costs per subset, including batched tests.
theorem optimal (xs : List N) (test : List N → Bool) (cost : List N → Nat)
    (ok : List N → Prop) (exactTest : ∀ s, test s = true ↔ ok s) :
    (optimum xs test cost = none ↔ ¬ ∃ s, s.Sublist xs ∧ ok s) ∧
    ∀ z, optimum xs test cost = some z →
        z.Sublist xs ∧ ok z ∧ ∀ u, u.Sublist xs → ok u → cost z ≤ cost u := by
  have h := best cost ((picks xs).filter test)
  have mem (s : List N) : s ∈ (picks xs).filter test ↔ s.Sublist xs ∧ ok s := by
    rw [List.mem_filter,complete,exactTest]
  constructor
  · rw [optimum,h.1]
    constructor
    · rintro e ⟨s,a,b⟩
      have m := (mem s).mpr ⟨a,b⟩
      rw [e] at m
      contradiction
    · intro no
      cases eq : (picks xs).filter test with
      | nil => rfl
      | cons s ss =>
        exfalso
        exact no ⟨s,(mem s).mp (by rw [eq]; simp)⟩
  · intro z hz
    obtain ⟨mz,least⟩ := h.2 z hz
    exact ⟨((mem z).mp mz).1,((mem z).mp mz).2,fun u a b => least u ((mem u).mpr ⟨a,b⟩)⟩
end Certificate

#print axioms Certificate.hits
#print axioms Certificate.indispensable
#print axioms Certificate.complete
#print axioms Certificate.best
#print axioms Certificate.optimal
