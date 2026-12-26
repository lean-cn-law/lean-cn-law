import Anchor50
import Source48
namespace Books51
open Text31 Anchor50 Source48 Separate47
variable {K J W V Q B : Type}

structure Claim (K : Type) where
  title : Head
  readings : Reading K → Prop
  valuation : K → Prop
structure Book (K J : Type) where
  rules : List (Rule K J)
  facts : J → Bool

def realizes (b : Book K J) (c : Claim K) (r : Rule K J) :=
  c.title = r.title ∧ Ground r c.readings c.valuation b.facts
structure Fit (law : Claim K → Prop) (b : Book K J) : Prop where
  forward : ∀ c, law c → ∃ r ∈ b.rules, realizes b c r
  backward : ∀ r ∈ b.rules, ∃ c, law c ∧ realizes b c r

def wanted (law : Claim K → Prop) (a : Head) :=
  ∃ c, law c ∧ meansAt c.title c.readings c.valuation a
def outputs (b : Book K J) := b.rules.flatMap fun r => run r b.facts
def emits (b : Book K J) (a : Head) := a ∈ outputs b

theorem clause (b : Book K J) (c : Claim K) (r : Rule K J) (m : realizes b c r) (a : Head) :
    a ∈ run r b.facts ↔ meansAt c.title c.readings c.valuation a := by
  rw [m.1]
  exact faithful _ _ _ _ m.2 a

theorem bookExact (law : Claim K → Prop) (b : Book K J) (g : Fit law b) :
    emits b = wanted law := by
  funext a
  apply propext
  constructor
  · intro h
    obtain ⟨r,m,v⟩ := List.mem_flatMap.mp h
    obtain ⟨c,l,f⟩ := g.backward r m
    exact ⟨c,l,(clause _ _ _ f a).mp v⟩
  · rintro ⟨c,l,w⟩
    obtain ⟨r,m,f⟩ := g.forward c l
    exact List.mem_flatMap.mpr ⟨r,m,(clause _ _ _ f a).mpr w⟩

variable (D : W → Prop) (law : W → Claim K → Prop) (b : W → Book K J)
  (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
def answer (x : W) := wanted (law x)
def compiled (x : W) := emits (b x)
def packet (z : W × (Q → B)) := key (fun x : W × (Q → B) => v x.1) Prod.snd S z

def candidate (u : V) (r : Q → B) (a : Head → Prop) :=
  ∃ x, admits D v R S x u r ∧ compiled b x = a

theorem familyExact (fit : ∀ x, D x → Fit (law x) (b x)) (u : V) (r : Q → B)
    (a : Head → Prop) :
    candidate D b v R S u r a ↔ ∃ x, admits D v R S x u r ∧ answer law x = a := by
  have f : ∀ x, D x → compiled b x = answer law x := fun x dx => bookExact _ _ (fit x dx)
  constructor
  · rintro ⟨x,m,e⟩
    exact ⟨x,m,(f x m.1).symm.trans e⟩
  · rintro ⟨x,m,e⟩
    exact ⟨x,m,(f x m.1).trans e⟩

/-- An empty fiber cannot pass even if the answer set itself is empty. -/
def release (u : V) (r : Q → B) (a : Head → Prop) :=
  candidate D b v R S u r a ∧ ∀ t, candidate D b v R S u r t → t = a

theorem single (fit : ∀ x, D x → Fit (law x) (b x)) (u : V) (r : Q → B)
    (a : Head → Prop) :
    release D b v R S u r a ↔
      (∃ x, admits D v R S x u r) ∧ ∀ x, admits D v R S x u r → answer law x = a := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,ax,_⟩ := (familyExact _ _ _ _ _ _ fit u r a).mp p
    exact ⟨⟨x,ax⟩,fun y ay => h _ ((familyExact _ _ _ _ _ _ fit u r _).mpr ⟨y,ay,rfl⟩)⟩
  · rintro ⟨⟨x,h⟩,g⟩
    refine ⟨(familyExact _ _ _ _ _ _ fit u r _).mpr ⟨x,h,g x h⟩,?_⟩
    intro t mt
    obtain ⟨y,ay,e⟩ := (familyExact _ _ _ _ _ _ fit u r _).mp mt
    exact e.symm.trans (g y ay)

theorem whole (fit : ∀ x, D x → Fit (law x) (b x)) :
    reliable D (answer law) v R S ↔
      ∀ u r, (∃ x, admits D v R S x u r) → ∃ a, release D b v R S u r a := by
  constructor
  · rintro h u r ⟨x,ax⟩
    refine ⟨answer law x,(single _ _ _ _ _ _ fit _ _ _).mpr ⟨⟨x,ax⟩,?_⟩⟩
    intro y ay
    obtain ⟨dx,vx,t,rt,et⟩ := ax
    obtain ⟨dy,vy,s,rs,es⟩ := ay
    exact h (y,s) (x,t) ⟨dy,rs⟩ ⟨dx,rt⟩ ((sameKey _ _ _ _ _).mpr
      ⟨vy.trans vx.symm,fun q sq => (es q sq).trans (et q sq).symm⟩)
  · rintro h ⟨x,t⟩ ⟨y,s⟩ ⟨dx,rt⟩ ⟨dy,rs⟩ eq
    obtain ⟨vx,tx⟩ := (sameKey _ _ _ _ _).mp eq
    have ax : admits D v R S x (v y) s := ⟨dx,vx,t,rt,tx⟩
    have ay : admits D v R S y (v y) s := ⟨dy,rfl,s,rs,fun _ _ => rfl⟩
    obtain ⟨a,p⟩ := h (v y) s ⟨x,ax⟩
    have g := ((single _ _ _ _ _ _ fit _ _ _).mp p).2
    exact (g x ax).trans (g y ay).symm

/-- Every sufficient deterministic decoder must agree on every compatible
observation. Existence says nothing about extracting an external authority. -/
theorem deterministic :
    reliable D (answer law) v R S ↔
    ∃ decoder : (V × ({q // S q} → B)) → Head → Prop,
      ∀ z, valid D R z → decoder (packet v S z) = answer law z.1 := by
  constructor
  · intro h
    refine ⟨fun k a => ∃ z, valid D R z ∧ packet v S z = k ∧ answer law z.1 a,?_⟩
    intro z hz
    funext a
    apply propext
    constructor
    · rintro ⟨y,m,e,t⟩
      exact (show answer law y.1 = answer law z.1 from h _ _ m hz e) ▸ t
    · exact fun a => ⟨z,hz,rfl,a⟩
  · intro h
    obtain ⟨f,g⟩ := h
    intro x y dx dy k
    exact (g _ dx).symm.trans ((congrArg f k).trans (g _ dy))
end Books51

#print axioms Books51.clause
#print axioms Books51.bookExact
#print axioms Books51.familyExact
#print axioms Books51.single
#print axioms Books51.whole
#print axioms Books51.deterministic
