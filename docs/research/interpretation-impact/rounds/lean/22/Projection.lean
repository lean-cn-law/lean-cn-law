namespace Projection22
variable {X I V G : Type}

-- One local obstruction per failed generator. X is already the joint fact space.
def fails (f : X → I → V) (gate : G → I → V → Prop) (x : X) :=
  ∀ g, ¬ ∀ i, gate g i (f x i)
def projected (G : Type) (f : X → I → V) (D T : X → Prop) :=
  ∀ x, D x → ∀ pick : G → I, ∃ y, D y ∧ T y ∧ ∀ g, f y (pick g) = f x (pick g)
def detects (G : Type) (f : X → I → V) (D T : X → Prop) :=
  ∀ gate : G → I → V → Prop, ∀ x, D x → fails f gate x →
    ∃ y, D y ∧ T y ∧ fails f gate y

theorem certificate (f : X → I → V) (gate : G → I → V → Prop) (x : X) :
    fails f gate x ↔ ∃ pick : G → I, ∀ g, ¬ gate g (pick g) (f x (pick g)) := by
  constructor
  · intro h
    have q : ∀ g, ∃ i, ¬ gate g i (f x i) := by
      intro g
      apply Classical.byContradiction
      intro n
      exact h g (fun i => Classical.byContradiction (fun u => n ⟨i,u⟩))
    exact ⟨fun g => Classical.choose (q g),fun g => Classical.choose_spec (q g)⟩
  · rintro ⟨pick,h⟩ g p
    exact h g (p (pick g))

theorem sharp (G : Type) (f : X → I → V) (D T : X → Prop) :
    detects G f D T ↔ projected G f D T := by
  constructor
  · intro tests x d pick
    let gate := fun g i v => i ≠ pick g ∨ v ≠ f x (pick g)
    have h : fails f gate x := fun g p => (p (pick g)).elim (fun k => k rfl) (fun k => k rfl)
    obtain ⟨y,e,t,u⟩ := tests gate x d h
    refine ⟨y,e,t,?_⟩
    intro g
    apply Classical.byContradiction
    intro n
    apply u g
    intro i
    by_cases b : i = pick g
    · subst i
      exact .inr n
    · exact .inl b
  · intro h gate x d failed
    obtain ⟨p,k⟩ := (certificate f gate x).mp failed
    obtain ⟨y,e,t,u⟩ := h x d p
    refine ⟨y,e,t,(certificate _ _ _).mpr ⟨p,?_⟩⟩
    intro g
    rw [u g]
    exact k g

-- If the observations jointly identify each input, even a single omitted
-- point may force a new common gap when one rejecting gate is available per slot.
theorem allSlots (f : X → I → V) (D T : X → Prop)
    (inj : ∀ x y, D x → D y → (∀ i, f y i = f x i) → y = x) :
    detects I f D T ↔ ∀ x, D x → T x := by
  rw [sharp]
  constructor
  · intro e x d
    obtain ⟨y,m,t,q⟩ := e x d id
    exact inj x y d m q ▸ t
  · exact fun a x d _ => ⟨x,d,a x d,fun _ => rfl⟩

-- Features may themselves carry values of multi-slot observations.
theorem refine (G : Type) (f : X → I → V) (D T : X → Prop)
    (W U : X → Prop) (lo : ∀ x, W x → D x) (hi : ∀ x, D x → U x)
    (cover : ∀ x, U x → ∀ p : G → I, ∃ y, W y ∧ T y ∧ ∀ g, f y (p g) = f x (p g)) :
    detects G f D T := by
  apply (sharp G f D T).mpr
  intro x d p
  obtain ⟨y,k,t,e⟩ := cover x (hi x d) p
  exact ⟨y,lo y k,t,e⟩

-- Equal marginals do not justify recombining rows.
def diag (x : Bool × Bool) := x.1 = x.2
def view (x : Bool × Bool) (i : Bool) := if i then x.1 else x.2
theorem oneEnough :
    detects Unit view (fun _ => True) diag := by
  apply (sharp _ _ _ _).mpr
  intro x _ p
  exact ⟨(view x (p ()),view x (p ())),trivial,rfl,
    fun g => by cases g; cases p () <;> simp [view]⟩

theorem twoFail :
    ¬ detects Bool view (fun _ => True) diag := by
  intro h
  obtain ⟨y,_,z,t⟩ := (sharp _ _ _ _).mp h (true,false) trivial id
  have a : y.1 = true := t true
  have b : y.2 = false := t false
  exact Bool.noConfusion (a.symm.trans (z.trans b))

-- One arbitrary interaction destroys marginal sufficiency.
theorem nonlocalFails :
    detects Unit view (fun _ => True) diag ∧
    (∀ y, diag y → y.1 = y.2) ∧ (∃ x : Bool × Bool, x.1 ≠ x.2) :=
  ⟨oneEnough,fun _ h => h,⟨(true,false),by decide⟩⟩
end Projection22

#print axioms Projection22.certificate
#print axioms Projection22.sharp
#print axioms Projection22.allSlots
#print axioms Projection22.refine
#print axioms Projection22.oneEnough
#print axioms Projection22.twoFail
#print axioms Projection22.nonlocalFails
