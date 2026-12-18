namespace Cover19
variable {X I A V : Type}
def same (v : X → I → V) (S : I → Prop) (x y : X) :=
  ∀ i, S i → v x i = v y i
def enough (D : X → Prop) (v : X → I → V) (R : X → A → Prop) (S : I → Prop) :=
  ∀ x y, D x → D y → same v S x y → ∀ a, R x a ↔ R y a
def apart (R : X → A → Prop) (x y : X) := ∃ a, R x a ∧ ¬ R y a
def decode (D : X → Prop) (v : X → I → V) (R : X → A → Prop) (S : I → Prop)
    (z : I → V) (a : A) :=
  ∃ x, D x ∧ (∀ i, S i → v x i = z i) ∧ R x a

theorem exactDecode (D : X → Prop) (v : X → I → V) (R : X → A → Prop) (S : I → Prop) :
    enough D v R S ↔ ∀ y, D y → ∀ a, decode D v R S (v y) a ↔ R y a := by
  constructor
  · intro h y d a
    exact ⟨fun ⟨x,e,k,r⟩ => (h x y e d k a).mp r,fun r => ⟨y,d,fun _ _ => rfl,r⟩⟩
  · intro h x y d e k a
    exact ⟨fun r => (h y e a).mp ⟨x,d,k,r⟩,
      fun r => (h x d a).mp ⟨y,e,fun i w => (k i w).symm,r⟩⟩

theorem hit (D : X → Prop) (v : X → I → V) (R : X → A → Prop) (S : I → Prop) :
    enough D v R S ↔ ∀ x y, D x → D y → apart R x y →
      ∃ i, S i ∧ v x i ≠ v y i := by
  constructor
  · intro h x y d e r
    apply Classical.byContradiction
    intro no
    have eq : same v S x y := fun i w => Classical.byContradiction (fun n => no ⟨i,w,n⟩)
    obtain ⟨a,p,q⟩ := r
    exact q ((h x y d e eq a).mp p)
  · intro h x y d e k a
    constructor
    · intro p
      apply Classical.byContradiction
      intro q
      obtain ⟨i,w,n⟩ := h x y d e ⟨a,p,q⟩
      exact n (k i w)
    · intro p
      apply Classical.byContradiction
      intro q
      obtain ⟨i,w,n⟩ := h y x e d ⟨a,p,q⟩
      exact n (k i w).symm

theorem restrictDomain {D U : X → Prop} {v : X → I → V} {R : X → A → Prop} {S : I → Prop}
    (sub : ∀ x, D x → U x) (h : enough U v R S) : enough D v R S :=
  fun x y d e => h x y (sub x d) (sub y e)

theorem sandwich {W D U : X → Prop} {v : X → I → V} {R : X → A → Prop}
    (lo : ∀ x, W x → D x) (hi : ∀ x, D x → U x)
    (cost : (I → Prop) → Nat) (candidate : I → Prop)
    (bound : ∀ S, enough W v R S → cost candidate ≤ cost S)
    (ok : enough U v R candidate) :
    enough D v R candidate ∧ ∀ S, enough D v R S → cost candidate ≤ cost S :=
  ⟨restrictDomain hi ok,fun _ h => bound _ (restrictDomain lo h)⟩

-- A bad pair invisible even with all columns disproves every subset.
theorem impossible {D : X → Prop} {v : X → I → V} {R : X → A → Prop} {x y : X}
    (d : D x) (e : D y) (k : ∀ i, v x i = v y i) (a : apart R x y) :
    ∀ S, ¬ enough D v R S := by
  intro S h
  obtain ⟨i,_,n⟩ := (hit D v R S).mp h x y d e a
  exact n (k i)

-- E consists of permitted probes, e.g. one-bit moves inside a feasible fibre.
inductive Walk (E : X → X → Prop) (x : X) : X → Prop where
  | start : Walk E x x
  | next {y z} : Walk E x y → E y z → Walk E x z

theorem transport {E : X → X → Prop} {x y : X} {R : X → A → Prop}
    (step : ∀ u v, E u v → ∀ a, R u a ↔ R v a) (p : Walk E x y) :
    ∀ a, R x a ↔ R y a := by
  induction p with
  | start => exact fun _ => Iff.rfl
  | next _ e ih => exact fun a => (ih a).trans (step _ _ e a)

theorem localComplete (D : X → Prop) (v : X → I → V) (S : I → Prop)
    (E : X → X → Prop) (sym : ∀ x y, E x y → E y x) :
    (∀ R : X → Unit → Prop, (∀ u w, E u w → ∀ a, R u a ↔ R w a) → enough D v R S) ↔
    ∀ x y, D x → D y → same v S x y → Walk E x y := by
  constructor
  · intro all x y d e eq
    have step : ∀ u w, E u w → ∀ _ : Unit, Walk E x u ↔ Walk E x w :=
      fun u w p _ => ⟨fun a => .next a p,fun a => .next a (sym u w p)⟩
    exact (all (fun u _ => Walk E x u) step x y d e eq ()).mp .start
  · intro conn R step x y d e eq
    exact transport step (conn x y d e eq)
end Cover19

#print axioms Cover19.exactDecode
#print axioms Cover19.hit
#print axioms Cover19.restrictDomain
#print axioms Cover19.sandwich
#print axioms Cover19.impossible
#print axioms Cover19.transport
#print axioms Cover19.localComplete
