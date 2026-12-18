namespace Joint23
open CnLaw.Semantics.LiquidatedDamagesAdjustment
def relation (a b : Nat) := decide (13 * b < 10 * a)
theorem reflected (a b : Nat) : relation a b = isExcessiveLd a b := rfl
def edge (i : Nat) := (13 * i)/10 + 1
theorem diagonal (i : Nat) : isExcessiveLd (edge i) i = true := by
  change decide (13 * i < 10 * edge i) = true
  rw [decide_eq_true_eq]
  unfold edge
  omega
theorem cross (i j : Nat) (lt : i < j) : isExcessiveLd (edge i) j = false := by
  change decide (13 * j < 10 * edge i) = false
  rw [decide_eq_false_iff_not]
  unfold edge
  omega

-- A finite family of products cannot cover the diagonal without hitting a forbidden corner.
theorem impossible {P : Type} (ps : List P) (left right : P → Nat → Prop)
    (clean : ∀ p ∈ ps, ∀ a b, left p a → right p b → isExcessiveLd a b = true) :
    ∃ k, ∀ i ≥ k, ¬ ∃ p ∈ ps, left p (edge i) ∧ right p i := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨k,q⟩ := ih (fun z hz => clean z (by simp [hz]))
    by_cases h : ∃ n, left p (edge n) ∧ right p n
    · obtain ⟨n,l,_⟩ := h
      refine ⟨max k (n+1),?_⟩
      rintro i m ⟨r,v,a,b⟩
      rcases List.mem_cons.mp v with rfl|e
      · have d := clean r (by simp) _ _ l b
        rw [cross n i (by omega)] at d
        contradiction
      · exact q i (by omega) ⟨r,e,a,b⟩
    · refine ⟨k,?_⟩
      rintro i m ⟨r,v,a,b⟩
      rcases List.mem_cons.mp v with rfl|e
      · exact h ⟨i,a,b⟩
      · exact q i m ⟨r,e,a,b⟩

theorem finiteFails {P : Type} (ps : List P) (left right : P → Nat → Prop) :
    ¬ ∀ a b, (∃ p ∈ ps, left p a ∧ right p b) ↔ isExcessiveLd a b = true := by
  intro h
  obtain ⟨k,q⟩ := impossible ps left right (fun p t a b u v => (h a b).mp ⟨p,t,u,v⟩)
  exact q k (by omega) ((h _ _).mpr (diagonal k))
end Joint23
#print axioms Joint23.reflected
#print axioms Joint23.diagonal
#print axioms Joint23.cross
#print axioms Joint23.impossible
#print axioms Joint23.finiteFails
