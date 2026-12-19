import Basis61
/-! Raw worlds can share every proposed field. Collapsing them before checking would hide omissions. -/
namespace Quotient61
open Chain61 Basis61
variable {X K O : Type} {D : X → Prop} {o : X → O} {f : K → X → Bool}
abbrev full (o : X → O) (f : K → X → Bool) := record o f (fun _ => True)
def fixed (D : X → Prop) (r : X → X) := fun x => D x ∧ r x = x
def liftEdges (D : X → Prop) (r : X → X) (S : Pairs X) : Pairs X :=
  fun a b => ∃ x y, D x ∧ D y ∧ S x y ∧ r x = a ∧ r y = b

structure Representatives (D : X → Prop) (o : X → O) (f : K → X → Bool) (r : X → X) : Prop where
  inside : ∀ x, D x → fixed D r (r x)
  keeps : ∀ x, D x → full o f x = full o f (r x)

theorem weaker {x y : X} (h : full o f x = full o f y) (s : K → Prop) :
    record o f s x = record o f s y := by
  obtain ⟨eq,a⟩ := same.mp h
  exact same.mpr ⟨eq,fun i _ => a i trivial⟩

theorem decompose {r : X → X} (rep : Representatives D o f r) (S : Pairs X) :
    robust D o f S ↔
    Covers (tested D (full o f) S) (fiber D (full o f)) ∧
    robust (fixed D r) o f (liftEdges D r S) := by
  constructor
  · intro h
    refine ⟨(fixed_iff _ _ _).mp (h (fun _ => True)),?_⟩
    intro s a
    constructor
    · intro ok u v he
      have agree : Agrees (tested D (record o f s) S) (a ∘ r) := by
        intro x y e
        obtain ⟨⟨dx,dy,xy⟩,t⟩ := e
        exact ok (r x) (r y)
          ⟨⟨rep.inside x dx, rep.inside y dy,
            (weaker (rep.keeps x dx) s).symm.trans (xy.trans (weaker (rep.keeps y dy) s))⟩,
            x,y,dx,dy,t,rfl,rfl⟩
      have z := (h s _).mp agree u v ⟨he.1.1,he.2.1.1,he.2.2⟩
      simpa only [Function.comp_apply,he.1.2,he.2.1.2] using z
    · exact fun a x y b => a x y b.1
  · rintro ⟨inside,outside⟩ s a
    constructor
    · intro ok u v he
      have agree : Agrees (tested D (full o f) S) a :=
        fun _ _ e => ok _ _ ⟨⟨e.1.1,e.1.2.1,weaker e.1.2.2 s⟩,e.2⟩
      have keep : ∀ x, D x → a x = a (r x) := fun x dx =>
        along agree (inside x (r x) ⟨dx,(rep.inside x dx).1,rep.keeps x dx⟩)
      have proj : Agrees (tested (fixed D r) (record o f s) (liftEdges D r S)) a := by
        rintro _ _ ⟨e,x,y,dx,dy,t,rfl,rfl⟩
        have xy := (weaker (rep.keeps x dx) s).trans (e.2.2.trans (weaker (rep.keeps y dy) s).symm)
        exact (keep x dx).symm.trans ((ok x y ⟨⟨dx,dy,xy⟩,t⟩).trans (keep y dy))
      have between := (outside s a).mp proj (r u) (r v)
        ⟨rep.inside u he.1,rep.inside v he.2.1,
         (weaker (rep.keeps u he.1) s).symm.trans (he.2.2.trans (weaker (rep.keeps v he.2.1) s))⟩
      exact (keep u he.1).trans (between.trans (keep v he.2.1).symm)
    · exact fun a x y b => a x y b.1

theorem exact_basis {r : X → X} (rep : Representatives D o f r) {ks : List K}
    (inj : separated (fixed D r) o f ks) (S : Pairs X) :
    robust D o f S ↔
      Covers (tested D (full o f) S) (fiber D (full o f)) ∧
      ∀ a b, required (fixed D r) o f a b →
        liftEdges D r S a b ∨ liftEdges D r S b a :=
  (decompose rep S).trans (and_congr_right (fun _ => basis_iff inj _))

/-- If two raw worlds have different answers in the same complete cell, no subset works. -/
theorem hidden {x y : X} {Y : Type} {a : X → Y}
    (e : fiber D (full o f) x y) (diff : a x ≠ a y) (s : K → Prop) :
    ¬ Agrees (fiber D (record o f s)) a :=
  fun ok => diff (ok x y ⟨e.1,e.2.1,weaker e.2.2 s⟩)

end Quotient61
