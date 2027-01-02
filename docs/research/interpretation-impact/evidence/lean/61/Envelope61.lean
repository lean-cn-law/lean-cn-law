import Local61

/-! Conditions sufficient for EVERY target in a given uncertainty family.
A pointwise envelope can deliberately lose cross-world correlation. -/
namespace Envelope61
open Chain61 Basis61
variable {X G I O K : Type}
abbrev Ans (X G : Type) := X → G → Prop
def inside (lo hi a : Ans X G) : Prop :=
  ∀ x g, (lo x g → a x g) ∧ (a x g → hi x g)
def valid (lo hi : Ans X G) : Prop := ∀ x g, lo x g → hi x g

def locks (lo hi : Ans X G) (x y : X) :=
  x ≠ y → ∀ g, (hi x g → lo y g) ∧ (hi y g → lo x g)

theorem precise {lo hi : Ans X G} (ok : valid lo hi) (x y : X) :
    (∀ a, inside lo hi a → a x = a y) ↔ locks lo hi x y := by
  constructor
  · intro h ne g
    have test (u v : X) (uv : u ≠ v)
        (e : ∀ a, inside lo hi a → a u = a v) : hi u g → lo v g := by
      let z := fun w l => lo w l ∨ (w = u ∧ hi w l)
      have good : inside lo hi z :=
        fun w l => ⟨Or.inl,fun m => m.elim (ok w l) And.right⟩
      intro a
      have m : z v g := e z good ▸ (show z u g from .inr ⟨rfl,a⟩)
      exact m.resolve_right fun i => uv i.1.symm
    exact ⟨test x y ne h,test y x ne.symm (fun a z => (h a z).symm)⟩
  · intro exactAt a m
    by_cases eq : x = y
    · rw [eq]
    funext g
    apply propext
    exact ⟨fun h => (m y g).1 ((exactAt eq g).1 ((m x g).2 h)),
      fun h => (m x g).1 ((exactAt eq g).2 ((m y g).2 h))⟩

theorem on_edges {lo hi : Ans X G} (ok : valid lo hi)
    {D : X → Prop} {obs : X → O} {f : K → X → Bool} {S : Pairs X}
    (cut : robust D obs f S) (s : K → Prop) :
    (∀ a, inside lo hi a → Agrees (fiber D (record obs f s)) a) ↔
      ∀ x y, tested D (record obs f s) S x y → locks lo hi x y := by
  constructor
  · intro h x y m
    exact (precise ok x y).mp (fun a b => h a b x y m.1)
  · intro h a b
    exact (reflect cut s a).mp fun x y m => (precise ok x y).mpr (h x y m) a b

/-- With joint readings use disagreement under ONE reading at both endpoints. -/
theorem correlated (a : I → Ans X G) (admissible : I → Prop)
    {D : X → Prop} {obs : X → O} {f : K → X → Bool} {S : Pairs X}
    (cut : robust D obs f S) (s : K → Prop) :
    (∀ i, admissible i → Agrees (fiber D (record obs f s)) (a i)) ↔
    ¬ ∃ x y i g, tested D (record obs f s) S x y ∧ admissible i ∧
       ¬(a i x g ↔ a i y g) := by
  constructor
  · rintro h ⟨x,y,i,g,m,z,r⟩
    exact r (by rw [h i z x y m.1])
  · intro h i m
    apply (reflect cut s (a i)).mp
    intro x y e
    funext g
    apply propext
    exact Classical.byContradiction fun ne => h ⟨x,y,i,g,e,m,ne⟩

/-- Each reading constant, but different readings disagree. Independent envelopes
would include a spurious change. -/
def shared (i : Bool) (_ : Bool) (_ : Unit) : Prop := i = true

theorem witness :
    (∀ x g, (∃ i : Bool, shared i x g) ∧ ¬(∀ i : Bool, shared i x g)) ∧
    (∀ i x y, shared i x = shared i y) ∧
    (∃ a : Ans Bool Unit, inside (fun _ _ => False) (fun _ _ => True) a ∧
      a false ≠ a true) := by
  refine ⟨fun _ _ => ⟨⟨true,rfl⟩,fun h => Bool.false_ne_true (h false)⟩,
    fun _ _ _ => rfl,fun x _ => x = true,fun _ _ => ⟨False.elim,fun _ => trivial⟩,?_⟩
  intro h
  have wrong : (false = true) = (true = true) := congrFun h ()
  exact Bool.false_ne_true (Eq.mpr wrong rfl)
end Envelope61
