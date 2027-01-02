namespace Gap20
variable {X A I : Type}
-- R is the independent target. L and B may have different implementations.
def lost (R L B : X → A → Prop) (x : X) (a : A) :=
  R x a ∧ ¬ L x a ∧ ¬ B x a

def panel (v : X → I) (D T : X → Prop) :=
  ∀ x, D x → ∃ t, D t ∧ T t ∧ v t = v x

def respects (v : X → I) (D : X → Prop) (f : X → A → Prop) :=
  ∀ x y, D x → D y → v x = v y → ∀ a, f x a ↔ f y a

-- Quotient tests are complete only on functions proved invariant on the cells.
theorem transfer (v : X → I) (D T : X → Prop) (R L B : X → A → Prop)
    (cov : panel v D T) (r : respects v D R) (l : respects v D L) (b : respects v D B)
    (x : X) (d : D x) (a : A) (p : lost R L B x a) :
    ∃ t, D t ∧ T t ∧ v t = v x ∧ lost R L B t a := by
  obtain ⟨t,e,u,h⟩ := cov x d
  exact ⟨t,e,u,h,(r t x e d h a).mpr p.1,
    fun k => p.2.1 ((l t x e d h a).mp k),
    fun k => p.2.2 ((b t x e d h a).mp k)⟩

-- Fix the target: only cells with some positive target matter.
def completeOn (v : X → I) (D T : X → Prop) (R : X → A → Prop) :=
  ∀ L B : X → A → Prop, respects v D L → respects v D B →
    ∀ x a, D x → lost R L B x a → ∃ t, D t ∧ T t ∧ lost R L B t a

theorem sharp (v : X → I) (D T : X → Prop) (R : X → A → Prop) :
    completeOn v D T R ↔
    ∀ x a, D x → R x a → ∃ t, D t ∧ T t ∧ v t = v x ∧ R t a := by
  constructor
  · intro h x a d p
    let hide := fun y (_ : A) => v y ≠ v x
    have q : respects v D hide := by
      intro i j _ _ e _
      unfold hide
      rw [e]
    obtain ⟨t,f,u,g⟩ := h hide hide q q x a d ⟨p,fun n => n rfl,fun n => n rfl⟩
    exact ⟨t,f,u,Classical.byContradiction g.2.1,g.1⟩
  · intro h L B l b x a d p
    obtain ⟨t,f,u,e,g⟩ := h x a d p.1
    exact ⟨t,f,u,g,fun z => p.2.1 ((l t x f d e a).mp z),
      fun z => p.2.2 ((b t x f d e a).mp z)⟩

-- With unrestricted output relations there is no justification for merging rows.
theorem singleton (D T : X → Prop) (R : X → A → Prop) :
    completeOn id D T R ↔ ∀ x a, D x → R x a → T x := by
  rw [sharp]
  constructor
  · intro h x a d p
    obtain ⟨t,_,u,e,_⟩ := h x a d p
    exact (show t = x from e) ▸ u
  · exact fun h x a d p => ⟨x,d,h x a d p,rfl,p⟩

-- There is no positive output on a row if one records only firings, hiding excess firings.
theorem oneSided :
    let R := fun x (_ : Unit) => x = true
    let B := fun (_ : Bool) (_ : Unit) => True
    (∀ x a, ¬ lost R B B x a) ∧ B false () ∧ ¬ R false () :=
  ⟨fun _ _ h => h.2.1 trivial,trivial,by decide⟩

theorem graphTest (target l r : X → A) (x : X) :
    lost (fun y a => target y = a) (fun y a => l y = a)
      (fun y a => r y = a) x (target x) ↔
    l x ≠ target x ∧ r x ≠ target x :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

-- Keeping only changes that the two implementations disagree about loses shared errors.
theorem agreementBlind (t f : X → A) (x : X) (h : f x ≠ t x) :
    (∀ y, f y = f y) ∧ lost (fun y a => t y = a) (fun y a => f y = a)
      (fun y a => f y = a) x (t x) :=
  ⟨fun _ => rfl,rfl,h,h⟩
end Gap20

#print axioms Gap20.transfer
#print axioms Gap20.sharp
#print axioms Gap20.singleton
#print axioms Gap20.oneSided
#print axioms Gap20.graphTest
#print axioms Gap20.agreementBlind
