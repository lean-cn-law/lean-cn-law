namespace View31
variable {W V A : Type}
def answer (D : W → Prop) (see : W → V) (q : W → A) (v : V) (a : A) :=
  ∃ x, D x ∧ see x = v ∧ q x = a

def distinguishes (D : W → Prop) (see : W → V) (q : W → A) : Prop :=
  ∃ x y, D x ∧ D y ∧ see x = see y ∧ q x ≠ q y

def one (D : W → Prop) (see : W → V) (q : W → A) : Prop :=
  ∀ x y, D x → D y → see x = see y → q x = q y

theorem twin (D : W → Prop) (s : W → V) (q : W → A) :
    one D s q ↔ ¬distinguishes D s q := by
  constructor
  · rintro p ⟨x,y,a,b,h,n⟩
    exact n (p x y a b h)
  · intro p x y a b h
    exact Classical.byContradiction fun n => p ⟨x,y,a,b,h,n⟩

theorem decode (D : W → Prop) (s : W → V) (q : W → A) (defaultA : A) :
    one D s q ↔ ∃ f : V → A, ∀ x, D x → f (s x) = q x := by
  classical
  constructor
  · intro h
    let f := fun v => if t : ∃ w, D w ∧ s w = v then q (Classical.choose t) else defaultA
    refine ⟨f,?_⟩
    intro x p
    have t : ∃ w, D w ∧ s w = s x := ⟨x,p,rfl⟩
    simp only [f,dite_eq_left t]
    exact h _ _ (Classical.choose_spec t).1 p (Classical.choose_spec t).2
  · rintro ⟨f,h⟩ x y a b e
    exact (h x a).symm.trans ((congrArg f e).trans (h y b))

theorem exactSet (D : W → Prop) (s : W → V) (q : W → A) (p : V → A → Prop) :
    (∀ v a, p v a ↔ answer D s q v a) ↔
    (∀ x, D x → p (s x) (q x)) ∧ (∀ v a, p v a → ∃ x, D x ∧ s x = v ∧ q x = a) := by
  constructor
  · intro h
    exact ⟨fun x d => (h _ _).mpr ⟨x,d,rfl,rfl⟩,fun v a => (h v a).mp⟩
  · rintro ⟨l,r⟩ v a
    refine ⟨r v a,?_⟩
    rintro ⟨x,d,rfl,rfl⟩
    exact l x d

theorem monotone {D E : W → Prop} (s : W → V) (q : W → A) (le : ∀ x, D x → E x)
    {v a} : answer D s q v a → answer E s q v a :=
  fun ⟨x,d,b,c⟩ => ⟨x,le x d,b,c⟩

theorem compression {L U : W → Prop} (s : W → V) (q : W → A)
    (lu : ∀ x,L x → U x) :
    (∀ x, U x → ∃ y,L y ∧ s y = s x ∧ q y = q x) ↔
    ∀ D : W → Prop, (∀ x,L x → D x) → (∀ x,D x → U x) →
       ∀ v a, answer L s q v a ↔ answer D s q v a := by
  constructor
  · intro h D l u v a
    refine ⟨monotone _ _ l,?_⟩
    rintro ⟨x,d,rfl,rfl⟩
    exact h x (u x d)
  · intro h x d
    exact (h U lu (fun _ z => z) _ _).mpr ⟨x,d,rfl,rfl⟩

theorem onlyKeys {L U : W → Prop} (s : W → V) (q : W → A)
    (lu : ∀ x,L x → U x) (det : one U s q)
    (cover : ∀ x,U x → ∃ y,L y ∧ s y = s x) :
    ∀ x,U x → ∃ y,L y ∧ s y = s x ∧ q y = q x := by
  intro x d
  obtain ⟨y,h,e⟩ := cover x d
  exact ⟨y,h,e,det _ _ (lu y h) d e⟩

theorem boundTriage {L D U : W → Prop} (s : W → V) (q : W → A)
    (l : ∀ x,L x → D x) (u : ∀ x,D x → U x) :
    (one U s q → one D s q) ∧ (distinguishes L s q → distinguishes D s q) := by
  refine ⟨fun t x y a b e => t x y (u x a) (u y b) e,?_⟩
  rintro ⟨x,y,a,b,e,n⟩
  exact ⟨x,y,l x a,l y b,e,n⟩

theorem noWitness : one (fun _ : Bool => False) (fun _ => ()) id ∧
    ¬ answer (fun _ : Bool => False) (fun _ => ()) id () true :=
  ⟨fun _ _ h => h.elim,fun ⟨_,h,_⟩ => h⟩

theorem keyOnlyFails :
    let s := fun _ : Bool => ()
    let L := fun b : Bool => b = true
    let U := fun _ : Bool => True
    (∀ x,U x → ∃ y,L y ∧ s y = s x) ∧ answer U s id () false ∧ ¬answer L s id () false :=
  ⟨fun _ _ => ⟨true,rfl,rfl⟩,⟨false,trivial,rfl,rfl⟩,by
    rintro ⟨b,e,_,k⟩
    exact Bool.noConfusion (e.symm.trans k)⟩
end View31

#print axioms View31.twin
#print axioms View31.decode
#print axioms View31.exactSet
#print axioms View31.monotone
#print axioms View31.compression
#print axioms View31.onlyKeys
#print axioms View31.boundTriage
#print axioms View31.noWitness
#print axioms View31.keyOnlyFails
