namespace Source32
variable {W I V Q : Type}
def fits (err : (I → Prop) → Prop) (s : W → I → V) (w : W) (r : I → V) :=
  ∃ e, err e ∧ ∀ i, ¬ e i → s w i = r i
def cover (err : (I → Prop) → Prop) (s : W → I → V) (x y : W) :=
  ∃ e f, err e ∧ err f ∧ ∀ i, s x i ≠ s y i → e i ∨ f i
theorem overlap (err : (I → Prop) → Prop) (s : W → I → V) (x y : W) :
    (∃ r, fits err s x r ∧ fits err s y r) ↔ cover err s x y := by
  classical
  constructor
  · rintro ⟨r,⟨e,he,a⟩,⟨f,hf,b⟩⟩
    refine ⟨e,f,he,hf,fun i d => ?_⟩
    by_cases p : e i
    · exact Or.inl p
    · exact Or.inr (Classical.byContradiction fun t => d ((a i p).trans (b i t).symm))
  · rintro ⟨e,f,he,hf,a⟩
    refine ⟨fun i => if e i then s y i else s x i,
        ⟨e,he,fun i p => by simp [p]⟩, ⟨f,hf,?_⟩⟩
    intro i p
    by_cases u : e i
    · simp [u]
    · simp only [u,ite_false]
      exact (Classical.byContradiction fun h => (a i h).elim u p).symm

def unique (D : W → Prop) (err : (I → Prop) → Prop) (s : W → I → V) (q : W → Q) :=
  ∀ r x y, D x → D y → fits err s x r → fits err s y r → q x = q y
theorem robust (D : W → Prop) (err : (I → Prop) → Prop) (s : W → I → V) (q : W → Q) :
    unique D err s q ↔ ∀ x y, D x → D y → q x ≠ q y → ¬cover err s x y := by
  constructor
  · intro h x y a b d k
    obtain ⟨r,u,v⟩ := (overlap _ _ _ _).mpr k
    exact d (h r x y a b u v)
  · intro h r x y a b p z
    exact Classical.byContradiction fun e => h x y a b e ((overlap _ _ _ _).mp ⟨r,p,z⟩)

-- Copies inherit their source's failure mask.
variable {J : Type}
def copy (err : (I → Prop) → Prop) (orig : J → I) (mask : J → Prop) :=
  ∃ e, err e ∧ mask = e ∘ orig
theorem duplicate (D : W → Prop) (err : (I → Prop) → Prop)
    (s : W → I → V) (q : W → Q) (orig : J → I) (all : ∀ i, ∃ j, orig j = i) :
    unique D (copy err orig) (fun w => s w ∘ orig) q ↔ unique D err s q := by
  rw [robust,robust]
  constructor
  · rintro h x y a b d ⟨e,f,p,t,c⟩
    exact h x y a b d ⟨e ∘ orig,f ∘ orig,⟨e,p,rfl⟩,⟨f,t,rfl⟩,fun j => c (orig j)⟩
  · rintro h x y a b d ⟨_,_,⟨e,p,rfl⟩,⟨f,t,rfl⟩,c⟩
    apply h x y a b d
    refine ⟨e,f,p,t,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := all i
    exact c j

def compatible (D : W → Prop) (err : (I → Prop) → Prop)
    (s : W → I → V) (r : I → V) (w : W) := D w ∧ fits err s w r
def may (P : W → Prop) (answers : W → Q → Prop) (q : Q) :=
  ∃ w, P w ∧ answers w q
def must (P : W → Prop) (answers : W → Q → Prop) (q : Q) :=
  (∃ w, P w) ∧ ∀ w, P w → answers w q
theorem envelope (P : W → Prop) (answers : W → Q → Prop) (w : W) (t : P w) (q : Q) :
    (must P answers q → answers w q) ∧ (answers w q → may P answers q) :=
  ⟨fun h => h.2 w t,fun a => ⟨w,t,a⟩⟩
theorem invariant (P : W → Prop) (answers : W → Q → Prop) :
    (∀ q, may P answers q ↔ must P answers q) ↔
      ∀ x y, P x → P y → ∀ q, answers x q ↔ answers y q := by
  constructor
  · intro h x y a b q
    exact ⟨fun hx => ((h q).mp ⟨x,a,hx⟩).2 y b,fun hy => ((h q).mp ⟨y,b,hy⟩).2 x a⟩
  · intro h q
    constructor
    · rintro ⟨x,a,p⟩
      exact ⟨⟨x,a⟩,fun y b => (h x y a b q).mp p⟩
    · rintro ⟨⟨x,a⟩,p⟩
      exact ⟨x,a,p x a⟩
theorem inconsistent (P : W → Prop) (empty : ¬∃ w, P w) (answers : W → Q → Prop) (q : Q) :
    ¬may P answers q ∧ ¬must P answers q :=
  ⟨fun ⟨x,h,_⟩ => empty ⟨x,h⟩,fun h => empty h.1⟩
theorem oneWorld (P : W → Prop) (answers : W → Q → Prop)
    (ok : ∃ w, P w) (q : Q) :
    must P answers q ↔ ¬ may P (fun w a => ¬ answers w a) q := by
  constructor
  · rintro h ⟨w,p,n⟩
    exact n (h.2 w p)
  · exact fun h => ⟨ok,fun w p => Classical.byContradiction fun n => h ⟨w,p,n⟩⟩
end Source32

#print axioms Source32.overlap
#print axioms Source32.robust
#print axioms Source32.duplicate
#print axioms Source32.envelope
#print axioms Source32.invariant
#print axioms Source32.inconsistent
#print axioms Source32.oneWorld
