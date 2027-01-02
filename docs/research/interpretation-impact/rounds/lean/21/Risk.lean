namespace Risk21
variable {X A I : Type} [DecidableEq A]

def errors (Q : List X) (f g : X → A) : Nat :=
  (Q.filter (fun x => decide (f x ≠ g x))).length

theorem tri (Q : List X) (f g h : X → A) :
    errors Q f g ≤ errors Q h f + errors Q h g := by
  induction Q with
  | nil => exact Nat.le_refl 0
  | cons x q ih =>
    unfold errors at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> try simp only [List.length_cons]
    all_goals first | omega | (rename_i p q r; exact (p ((Classical.byContradiction q).symm.trans (Classical.byContradiction r))).elim)

theorem forced (Q : List X) (f g h : X → A) (budget : Nat)
    (apart : 2*budget < errors Q f g) :
    budget < errors Q h f ∨ budget < errors Q h g := by
  have t := tri Q f g h
  omega

-- Certify new candidates by a finite net, without assuming independent slot choices.
theorem netBound (Q : List X) (model : X → A) (fn : I → X → A)
    (valid anchors : I → Prop) (b r : Nat)
    (cover : ∀ i, valid i → ∃ j, anchors j ∧ errors Q (fn j) (fn i) ≤ r)
    (cal : ∀ j, anchors j → errors Q (fn j) model ≤ b) :
    ∀ i, valid i → errors Q (fn i) model ≤ r+b := by
  intro i p
  obtain ⟨j,a,d⟩ := cover i p
  exact Nat.le_trans (tri Q (fn i) model (fn j)) (Nat.add_le_add d (cal j a))

theorem zero (Q : List X) (f g : X → A) :
    errors Q f g = 0 ↔ ∀ x ∈ Q, f x = g x := by
  induction Q with
  | nil => simp [errors]
  | cons x q ih =>
    unfold errors at *
    by_cases e : f x = g x <;> simp [e]

-- The panel separates all non-equivalent pairs precisely when zero panel error is safe.
theorem separating (Q : List X) (D : X → Prop) (fn : I → X → A) :
    (∀ i j, errors Q (fn i) (fn j) = 0 → ∀ x, D x → fn i x = fn j x) ↔
      ∀ i j x, D x → fn i x ≠ fn j x → ∃ y ∈ Q, fn i y ≠ fn j y := by
  constructor
  · intro h i j x p e
    apply Classical.byContradiction
    intro n
    exact e (h i j ((zero _ _ _).mpr (fun y z =>
      Classical.byContradiction (fun u => n ⟨y,z,u⟩))) x p)
  · intro h i j e x p
    apply Classical.byContradiction
    intro n
    obtain ⟨y,z,r⟩ := h i j x p n
    exact r ((zero _ _ _).mp e y z)

-- Two syntactic scope readings: one witness for each claimant vs one shared witness.
def distributed (R : X → I → Prop) := ∀ x, ∃ i, R x i
def shared (R : X → I → Prop) := ∃ i, ∀ x, R x i

theorem oneWay (R : X → I → Prop) : shared R → distributed R :=
  fun ⟨i,p⟩ x => ⟨i,p x⟩

theorem twoPeople : distributed (@Eq Bool) ∧ ¬shared (@Eq Bool) := by
  refine ⟨fun x => ⟨x,rfl⟩,?_⟩
  rintro ⟨i,p⟩
  exact Bool.noConfusion ((p true).trans (p false).symm)
end Risk21

#print axioms Risk21.tri
#print axioms Risk21.forced
#print axioms Risk21.netBound
#print axioms Risk21.zero
#print axioms Risk21.separating
#print axioms Risk21.oneWay
#print axioms Risk21.twoPeople
