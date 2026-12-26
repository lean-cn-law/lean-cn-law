import Colour54
import Sources55
import Open56

namespace Gate56
open Basis50 Colour54 Groups48 Fault38 Sources55
variable {W P F Q B I R : Type} (ok : P → Prop) (uses : P → F → Prop)
  (D : W → Prop) (L : W → P → Prop) (f : W → Q → B) (dep : I → Q → Prop)
  (k : Nat) (reads : R → Q → Prop) (rs : List R)

def receives (x : W) (y : Q → B) := possible f (active reads rs) (masks dep k) x y
def pipeline (n : Nat) :=
  ∃ make : (Q → B) → Fin n → F → Prop,
    ∀ x, D x → ∀ y, receives f dep k reads rs x y → family ok uses (make y) = L x
def fitsAll (n : Nat) := ∀ x, D x →
  (∀ p, L x p → ok p) ∧ colours ok uses (L x) (Fin n)

theorem clean (x : W) : receives f dep k reads rs x (f x) :=
  ⟨hit dep [],⟨[],Nat.zero_le _,rfl⟩,fun _ _ _ => rfl⟩

-- The zero-fault run must be allowed. Unreachable reports constrain no deployment.
theorem separate (n : Nat) :
    pipeline ok uses D L f dep k reads rs n ↔
      fitsAll ok uses D L n ∧ good D L f dep k reads rs := by
  constructor
  · rintro ⟨make,a⟩
    constructor
    · intro x dx
      exact (Colour54.exact ok uses _ _).mp ⟨_,a x dx _ (clean f dep k reads rs x)⟩
    · intro x z y dx dz hx hz
      exact (a x dx y hx).symm.trans (a z dz y hz)
  · rintro ⟨b,g⟩
    have help (y : Q → B) : ∃ d : Fin n → F → Prop,
        ∀ x, D x → receives f dep k reads rs x y → family ok uses d = L x := by
      by_cases existsX : ∃ x, D x ∧ receives f dep k reads rs x y
      · obtain ⟨x,dx,hx⟩ := existsX
        obtain ⟨d,r⟩ := (Colour54.exact ok uses _ _).mpr (b x dx)
        exact ⟨d,fun z dz hz => r.trans (g x z y dx dz hx hz)⟩
      · exact ⟨fun _ _ => False,fun x dx hx => False.elim (existsX ⟨x,dx,hx⟩)⟩
    exact ⟨fun y => Classical.choose (help y),fun x dx y h => Classical.choose_spec (help y) x dx h⟩

theorem certificate (n : Nat) :
    pipeline ok uses D L f dep k reads rs n ↔
      fitsAll ok uses D L n ∧
        ∀ t : Test (I := I) D L k, ∃ r ∈ rs, survives D L f dep k reads t r := by
  rw [separate,transversal]

-- Universal minimum of both coordinates, not only Pareto minimality.
def bottom (n : Nat) :=
    pipeline ok uses D L f dep k reads rs n ∧
    ∀ ts m, pipeline ok uses D L f dep k reads ts m → n ≤ m ∧ rs.length ≤ ts.length

theorem minimum (n : Nat) :
    bottom ok uses D L f dep k reads rs n ↔
      (fitsAll ok uses D L n ∧ ∀ m, fitsAll ok uses D L m → n ≤ m) ∧
      Sources55.least D L f dep k reads rs := by
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨c,b⟩ := (separate ok uses D L f dep k reads rs n).mp h
    exact ⟨⟨c,fun m t => (a rs m ((separate _ _ _ _ _ _ _ _ _ _).mpr ⟨t,b⟩)).1⟩,
      b,fun ts t => (a ts n ((separate _ _ _ _ _ _ _ _ _ _).mpr ⟨c,t⟩)).2⟩
  · rintro ⟨⟨c,a⟩,b,r⟩
    refine ⟨(separate _ _ _ _ _ _ _ _ _ _).mpr ⟨c,b⟩,?_⟩
    intro ts m p
    obtain ⟨u,v⟩ := (separate ok uses D L f dep k reads ts m).mp p
    exact ⟨a m u,r ts v⟩

-- Use only realizable (world,report) pairs, never independent coordinate completions.
def Live := {z : W × (Q → B) // D z.1 ∧ receives f dep k reads rs z.1 z.2}
def view (z : Live D f dep k reads rs) := z.val.2
def target (z : Live D f dep k reads rs) := L z.val.1
def residual := Open56.gap (view D f dep k reads rs) (target D L f dep k reads rs)

theorem zero :
    good D L f dep k reads rs ↔ ∀ y p, ¬residual D L f dep k reads rs y p := by
  constructor
  · intro g y p h
    obtain ⟨x,z,hx,hz,t,v⟩ := (Open56.flipIff _ _ _ _).mp h
    have r : receives f dep k reads rs z.val.1 x.val.2 := by
      change x.val.2 = y at hx
      change z.val.2 = y at hz
      rw [hx,← hz]
      exact z.property.2
    have e := g x.val.1 z.val.1 x.val.2 x.property.1 z.property.1 x.property.2 r
    apply v
    change L z.val.1 p
    rw [← e]
    exact t
  · intro no x z y dx dz hx hz
    have incl (a b : W) (da : D a) (db : D b)
        (ra : receives f dep k reads rs a y) (rb : receives f dep k reads rs b y)
        (p : P) (u : L a p) : L b p := by
      apply Classical.byContradiction
      intro v
      exact no y p ((Open56.flipIff _ _ _ _).mpr
        ⟨⟨(a,y),da,ra⟩,⟨(b,y),db,rb⟩,rfl,rfl,u,v⟩)
    exact funext fun p => propext ⟨incl x z dx dz hx hz p,incl z x dz dx hz hx p⟩

theorem exactGate (n : Nat) :
    pipeline ok uses D L f dep k reads rs n ↔ fitsAll ok uses D L n ∧
      ∀ y p, ¬ residual D L f dep k reads rs y p := by
  rw [separate,zero]
end Gate56
#print axioms Gate56.clean
#print axioms Gate56.separate
#print axioms Gate56.certificate
#print axioms Gate56.minimum
#print axioms Gate56.zero
#print axioms Gate56.exactGate
