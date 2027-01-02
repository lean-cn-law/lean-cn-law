import Cover

namespace Joint
variable {W K A H : Type}

/-- R x a means a is a possible complete answer on row x.
    Fits only asks whether one consistent decoder is possible. -/
def Fits (k : W → K) (R : W → A → Prop) : Prop :=
  ∃ d : K → A, ∀ x, R x (d (k x))

def Obstruction (k : W → K) (R : W → A → Prop) (i : K) (xs : List W) : Prop :=
  (∀ x ∈ xs, k x = i) ∧ (∀ a, ∃ x ∈ xs, ¬ R x a)

theorem fits_iff (k : W → K) (R : W → A → Prop) :
    Fits k R ↔ ∀ i, ∃ a, ∀ x, k x = i → R x a := by
  constructor
  · rintro ⟨d,h⟩ i
    exact ⟨d i,fun x he => he ▸ h x⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i),fun x => Classical.choose_spec (h (k x)) x rfl⟩

theorem finite_core (k : W → K) (R : W → A → Prop)
    (ys : List A) (exhaust : ∀ a, a ∈ ys) :
    ¬ Fits k R ↔ ∃ i xs, Obstruction k R i xs ∧ xs.length ≤ ys.length := by
  constructor
  · intro bad
    have impossible : ∃ i, ∀ a, ∃ x, k x = i ∧ ¬ R x a := by
      apply Classical.byContradiction
      intro no
      apply bad
      apply (fits_iff k R).mpr
      intro i
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨i,fun a => ?_⟩
      apply Classical.byContradiction
      intro fail
      exact none ⟨a,fun x hx => Classical.byContradiction (fun n => fail ⟨x,hx,n⟩)⟩
    obtain ⟨i,h⟩ := impossible
    let row := fun a => Classical.choose (h a)
    refine ⟨i,ys.map row,⟨?_,?_⟩,by simp⟩
    · intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact (Classical.choose_spec (h a)).1
    · intro a
      exact ⟨row a,List.mem_map.mpr ⟨a,exhaust a,rfl⟩,(Classical.choose_spec (h a)).2⟩
  · rintro ⟨i,xs,⟨same,blocks⟩,_⟩ ⟨d,hd⟩
    obtain ⟨x,hx,bad⟩ := blocks (d i)
    apply bad
    rw [← same x hx]
    exact hd x

/-- For X=Y and R x a meaning x rules out precisely a, every core must contain
    every x. Hence the cardinal bound cannot be uniformly decreased. -/
theorem tight (xs : List A) :
    Obstruction (fun _ : A => ()) (fun x a => x ≠ a) () xs ↔ ∀ a, a ∈ xs := by
  constructor
  · intro h a
    obtain ⟨x,hx,nn⟩ := h.2 a
    exact (Classical.byContradiction nn : x = a) ▸ hx
  · intro h
    exact ⟨fun _ _ => rfl,fun a => ⟨a,h a,fun ne => ne rfl⟩⟩

theorem three :
    (∀ x y : Fin 3, ∃ a : Fin 3, x ≠ a ∧ y ≠ a) ∧
    ¬ Fits (fun _ : Fin 3 => ()) (fun x a => x ≠ a) := by
  refine ⟨by decide,?_⟩
  rintro ⟨d,h⟩
  exact h (d ()) rfl

def Exact (k : W → K) (f : W → A) := ∀ x y, k x = k y → f x = f y
def Supports (R : W → A → Prop) (f : W → A) := ∀ x, R x (f x)

theorem possible (k : W → K) (R : W → A → Prop) (fallback : A) :
    Fits k R ↔ ∃ f, Supports R f ∧ Exact k f := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨fun x => d (k x),h,fun _ _ e => congrArg d e⟩
  · rintro ⟨f,s,h⟩
    apply (fits_iff _ _).mpr
    intro i
    by_cases occ : ∃ x, k x = i
    · obtain ⟨x,hx⟩ := occ
      refine ⟨f x,fun y hy => ?_⟩
      rw [h x y (hx.trans hy.symm)]
      exact s y
    · exact ⟨fallback,fun x hx => (occ ⟨x,hx⟩).elim⟩

/-- For independent choices each *distinct* pair can be spliced into a completion.
    The same row never needs to determine its own true label to prove sufficiency. -/
theorem robust (k : W → K) (R : W → A → Prop) (sat : ∃ f, Supports R f) :
    (∀ f, Supports R f → Exact k f) ↔
    ∀ x y, x ≠ y → k x = k y → ∀ a b, R x a → R y b → a = b := by
  classical
  constructor
  · intro h x y ne he a b hx hy
    obtain ⟨f,s⟩ := sat
    let g := fun w => if w = x then a else if w = y then b else f w
    have sg : Supports R g := by
      intro w
      by_cases wx : w = x
      · subst w; simpa [g] using hx
      by_cases wy : w = y
      · subst w; simpa [g,wx] using hy
      simpa [g,wx,wy] using s w
    simpa [g,Ne.symm ne] using h g sg x y he
  · intro h f s x y he
    by_cases e : x = y
    · exact congrArg f e
    · exact h x y e he _ _ (s x) (s y)

def projection (v : H → W → A) (x : W) (a : A) := ∃ h, v h x = a

theorem joint_iff (k : W → K) (v : H → W → A) :
    (∀ h, Exact k (v h)) ↔ ∀ x y, k x = k y →
      ∀ a b, (∃ h, v h x = a ∧ v h y = b) → a = b := by
  constructor
  · rintro all x y e _ _ ⟨h,rfl,rfl⟩
    exact all h x y e
  · intro all h x y e
    exact all x y e _ _ ⟨h,rfl,rfl⟩

theorem relax (k : W → K) (v : H → W → A) (fallback : A) :
    (∃ h, Exact k (v h)) → Fits k (projection v) := by
  rintro ⟨h,ok⟩
  exact (possible _ _ fallback).mpr ⟨v h,fun _ => ⟨h,rfl⟩,ok⟩

/-- Equal unary projections. All joint hypotheses pass on one side,
    none pass on the other. The marginal relaxation is unable to distinguish. -/
theorem crossing :
    (∀ x a, projection (fun h _ : Bool => h) x a ↔
      projection (fun h w : Bool => xor h w) x a) ∧
    (∀ h : Bool, Exact (fun _ : Bool => ()) (fun _ => h)) ∧
    (∀ h : Bool, ¬ Exact (fun _ : Bool => ()) (fun w => xor h w)) := by
  unfold projection Exact
  decide

end Joint

#print axioms Joint.fits_iff
#print axioms Joint.finite_core
#print axioms Joint.tight
#print axioms Joint.three
#print axioms Joint.possible
#print axioms Joint.robust
#print axioms Joint.joint_iff
#print axioms Joint.relax
#print axioms Joint.crossing
