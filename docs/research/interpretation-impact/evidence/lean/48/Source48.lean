import Prior48
namespace Source48
open Separate47
variable {W H V Q B : Type} (D : W → Prop) (A : W → H → Prop) (v : W → V)
  (R : W → (Q → B) → Prop) (S : Q → Prop)

/-- One report is shared across the entire observation. -/
def valid (z : W × (Q → B)) := D z.1 ∧ R z.1 z.2
def reliable := exactAt (valid D R) (fun z => A z.1) (fun z => v z.1) Prod.snd S
def admits (x : W) (u : V) (r : Q → B) :=
  D x ∧ v x = u ∧ ∃ t, R x t ∧ ∀ q, S q → t q = r q
def may (u : V) (r : Q → B) (a : H) := ∃ x, admits D v R S x u r ∧ A x a
def must (u : V) (r : Q → B) (a : H) := ∀ x, admits D v R S x u r → A x a

theorem distinguish :
    reliable D A v R S ↔ ∀ x y, D x → D y → A x ≠ A y → v x = v y →
      ∀ t u, R x t → R y u → ∃ q, S q ∧ t q ≠ u q := by
  unfold reliable
  rw [separation]
  constructor
  · intro h x y dx dy ne eq t u l r
    exact h (x,t) (y,u) ⟨⟨dx,l⟩,⟨dy,r⟩,ne,eq⟩
  · rintro h ⟨x,t⟩ ⟨y,u⟩ ⟨⟨dx,l⟩,⟨dy,r⟩,ne,eq⟩
    exact h x y dx dy ne eq t u l r

theorem bracket {x : W} {u : V} {r : Q → B} (h : admits D v R S x u r) (a : H) :
    (must D A v R S u r a → A x a) ∧ (A x a → may D A v R S u r a) :=
  ⟨fun m => m x h,fun p => ⟨x,h,p⟩⟩

theorem exactBands :
    reliable D A v R S ↔ ∀ u r, (∃ x, admits D v R S x u r) →
       must D A v R S u r = may D A v R S u r := by
  constructor
  · rintro h u r ⟨x,hx⟩
    apply funext
    intro a
    apply propext
    constructor
    · exact fun ma => ⟨x,hx,ma x hx⟩
    · rintro ⟨y,⟨dy,vy,t,ht,et⟩,ya⟩ z ⟨dz,vz,s,hs,es⟩
      have e : A y = A z := h (y,t) (z,s) ⟨dy,ht⟩ ⟨dz,hs⟩
        ((sameKey _ _ _ _ _).mpr ⟨vy.trans vz.symm,
          fun q sq => (et q sq).trans (es q sq).symm⟩)
      exact e ▸ ya
  · rintro h ⟨x,t⟩ ⟨y,s⟩ ⟨dx,rt⟩ ⟨dy,rs⟩ keyEq
    obtain ⟨vx,tx⟩ := (sameKey _ _ _ _ _).mp keyEq
    have ax : admits D v R S x (v y) s := ⟨dx,vx,t,rt,tx⟩
    have ay : admits D v R S y (v y) s := ⟨dy,rfl,s,rs,fun _ _ => rfl⟩
    have he := h (v y) s ⟨x,ax⟩
    apply funext
    intro a
    apply propext
    have p := bracket D A v R S ax a
    have q := bracket D A v R S ay a
    rw [he] at p q
    exact ⟨fun u => q.1 (p.2 u),fun u => p.1 (q.2 u)⟩

/-- Product of the marginal ranges may contain infeasible transcripts. -/
def box (x : W) (t : Q → B) := ∀ q, ∃ s, R x s ∧ s q = t q

theorem relax (R' : W → (Q → B) → Prop) (sub : ∀ x t, R x t → R' x t)
    (ok : reliable D A v R' S) : reliable D A v R S :=
  fun x y dx dy => ok x y ⟨dx.1,sub _ _ dx.2⟩ ⟨dy.1,sub _ _ dy.2⟩

theorem marginalSafe (h : reliable D A v (box R) S) : reliable D A v R S :=
  relax D A v R S (box R) (fun _ s g _ => ⟨s,g,rfl⟩) h

/-- Collapsing to marginals preserves all exact transcript membership queries
precisely when each world already admits every recombination. -/
theorem rectangular :
    (∀ x t, box R x t → R x t) ↔ box R = R := by
  constructor
  · intro h
    exact funext fun x => funext fun t => propext ⟨h x t,fun g _ => ⟨t,g,rfl⟩⟩
  · intro e x t
    rw [e]
    exact id

def parity (x : Bool) (t : Bool → Bool) := (t false ^^ t true) = x
def one (x : Bool) (a : Bool) := a = x
def both (_ : Bool) := True
def zero (_ : Bool) := ()

theorem coupled :
    reliable both one zero parity both ∧ ¬reliable both one zero (box parity) both := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,s⟩ ⟨_,l⟩ ⟨_,r⟩ k
    have e : t = s := funext fun q => ((sameKey _ _ _ _ _).mp k).2 q trivial
    change (t false ^^ t true) = x at l
    change (s false ^^ s true) = y at r
    change one x = one y
    rw [← l,← r,e]
  · intro h
    let z := fun _ : Bool => false
    have p : box parity false z := fun _ => ⟨z,rfl,rfl⟩
    have q : box parity true z := by
      intro i
      cases i
      · exact ⟨id,rfl,rfl⟩
      · exact ⟨Bool.not,rfl,rfl⟩
    have ne : one false ≠ one true := by
      intro e
      have h' : one true false := e ▸ (show one false false from rfl)
      cases h'
    exact ne (h (false,z) (true,z) ⟨trivial,p⟩ ⟨trivial,q⟩ rfl)

theorem noSingleton (q : Bool) :
    ¬reliable both one zero parity (fun i => i = q) := by
  intro h
  let z := fun _ : Bool => false
  let t := fun i : Bool => i ^^ q
  have p : parity true t := by cases q <;> rfl
  have e : one false = one true :=
    h (false,z) (true,t) ⟨trivial,rfl⟩ ⟨trivial,p⟩
      ((sameKey _ _ _ _ _).mpr ⟨rfl,by
        intro i hi
        change i = q at hi
        subst i
        cases q <;> rfl⟩)
  have f : one true false := e ▸ (show one false false from rfl)
  cases f

/-- A common flip permits arbitrarily many internally agreeing copies. -/
def copied (x : Bool) (t : Q → Bool) := ∃ b : Bool, ∀ q, t q = (x ^^ b)

theorem noCopies (s : Q → Prop) : ¬reliable both one zero copied s := by
  intro h
  let t := fun _ : Q => false
  have e : one false = one true := h (false,t) (true,t)
    ⟨trivial,false,fun _ => rfl⟩ ⟨trivial,true,fun _ => rfl⟩ rfl
  have f : one true false := e ▸ (show one false false from rfl)
  cases f
end Source48

#print axioms Source48.distinguish
#print axioms Source48.bracket
#print axioms Source48.exactBands
#print axioms Source48.relax
#print axioms Source48.marginalSafe
#print axioms Source48.rectangular
#print axioms Source48.coupled
#print axioms Source48.noSingleton
#print axioms Source48.noCopies
