import Init

/- A small consequence of the joint audit. No constants for a case, statute,
   industry, business key or price list enter this file. -/
namespace Joint637

abbrev Pick (Q : Type) := Q → Prop

/-- A plan must supply a witness against each active challenge. -/
structure Need (X Q : Type) where
  active : X → Prop
  hit : X → Q → Prop

variable {X Y Q I : Type}

namespace Need

variable (a : Need X Q) (b : Need Y Q)
def covers (s : Pick Q) := ∀ x, a.active x → ∃ q, s q ∧ a.hit x q
def missed (s : Pick Q) (x : X) := a.active x ∧ ∀ q, s q → ¬a.hit x q

theorem fails (s : Pick Q) : ¬ a.covers s ↔ ∃ x, a.missed s x := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro x h
    exact Classical.byContradiction fun m =>
      none ⟨x,h,fun q z k => m ⟨q,z,k⟩⟩
  · rintro ⟨x,h,m⟩ ok
    obtain ⟨q,v,w⟩ := ok x h
    exact m q v w

def joint : Need (Sum X Y) Q where
  active := Sum.elim a.active b.active
  hit := Sum.elim a.hit b.hit

theorem joint_iff (s : Pick Q) :
    (a.joint b).covers s ↔ a.covers s ∧ b.covers s := by
  constructor
  · exact fun h => ⟨fun x => h (.inl x), fun y => h (.inr y)⟩
  · rintro ⟨l,r⟩ (x|y)
    · exact l x
    · exact r y

/-- This order is relative to the admitted family, including non-monotone menus. -/
def implies (menu : Pick Q → Prop) := ∀ s, menu s → a.covers s → b.covers s
theorem constrained (menu : Pick Q → Prop) :
    a.implies b menu ↔ ¬∃ s, menu s ∧ a.covers s ∧ ∃ y, b.missed s y := by
  constructor
  · rintro h ⟨s,m,k,y,n⟩
    exact (b.fails s).mpr ⟨y,n⟩ (h s m k)
  · intro no s m k
    exact Classical.byContradiction fun n => no ⟨s,m,k,(b.fails s).mp n⟩

/-- Every admitted old success must hit the row. Its witness may differ by success. -/
def forces (menu : Pick Q → Prop) (row : Pick Q) :=
  ∀ s, menu s → a.covers s → ∃ q, s q ∧ row q
def residual (menu : Pick Q → Prop) : Need Y Q :=
  ⟨fun y => b.active y ∧ ¬a.forces menu (b.hit y), b.hit⟩

theorem residual_iff (menu : Pick Q → Prop) (s : Pick Q) (m : menu s) (h : a.covers s) :
    (a.residual b menu).covers s ↔ b.covers s := by
  constructor
  · intro k y p
    by_cases v : a.forces menu (b.hit y)
    · exact v s m h
    · exact k y ⟨p,v⟩
  · exact fun k y p => k y p.1

def optimal (menu : Pick Q → Prop) (fee : Pick Q → Nat) (s : Pick Q) :=
  menu s ∧ a.covers s ∧ ∀ t, menu t → a.covers t → fee s ≤ fee t

theorem optimal_iff (menu : Pick Q → Prop) (fee : Pick Q → Nat) (s : Pick Q) :
    a.optimal menu fee s ↔ menu s ∧ a.covers s ∧
      ∀ t, menu t → fee t < fee s → ∃ x, a.missed t x := by
  constructor
  · rintro ⟨m,c,h⟩
    exact ⟨m,c,fun t f p => (a.fails t).mp fun u => Nat.not_lt_of_le (h t f u) p⟩
  · rintro ⟨m,c,h⟩
    exact ⟨m,c,fun t f u => Nat.le_of_not_gt fun p => (a.fails t).mpr (h t f p) u⟩

/-- lo is a *necessary* test, hi a *sufficient* test. They need no common row type. -/
theorem sandwich {Z : Type} (hi : Need Z Q) (menu : Pick Q → Prop) (fee : Pick Q → Nat)
    (s : Pick Q) (lower : b.implies a menu) (upper : hi.implies b menu)
    (m : menu s) (u : hi.covers s)
    (cost : ∀ t, menu t → fee t < fee s → ∃ x, a.missed t x) :
    b.optimal menu fee s := by
  refine ⟨m,upper s m u,?_⟩
  intro t mt h
  exact Nat.le_of_not_gt fun lt => (a.fails t).mpr (cost t mt lt) (lower t mt h)

end Need

/-- D restricts admissible plans; target is full validation.
   One probe may represent several checks or a single Boolean test. -/
structure Screen (X I : Type) where
  D : X → Prop
  target : X → Prop
  probe : X → I → Prop

namespace Screen
variable (f : Screen X I) (s : Pick I)

def passes (x : X) := ∀ i, s i → f.probe x i
def exactOn := ∀ x, f.D x → (f.passes s x ↔ f.target x)
def harmless := ∀ x, f.D x → f.target x → f.passes s x
def counter : Need X I :=
  ⟨fun x => f.D x ∧ ¬f.target x,fun x i => ¬f.probe x i⟩

/-- A cheap test that rejects everything covers every failure. It is not
    an exact audit unless it also preserves every admitted success. -/
theorem transpose :
    f.exactOn s ↔ f.harmless s ∧ f.counter.covers s := by
  constructor
  · intro eq
    refine ⟨fun x d => (eq x d).mpr,?_⟩
    rintro x ⟨d,n⟩
    apply Classical.byContradiction
    intro miss
    apply n
    apply (eq x d).mp
    exact fun i k => Classical.byContradiction fun no => miss ⟨i,k,no⟩
  · rintro ⟨pos,neg⟩ x d
    refine ⟨?_,pos x d⟩
    intro checks
    apply Classical.byContradiction
    intro n
    obtain ⟨i,u,v⟩ := neg x ⟨d,n⟩
    exact v (checks i u)

/-- Exact rechecking includes the positive direction in the menu itself. -/
def least (allow : Pick I → Prop) (fee : Pick I → Nat) :=
  allow s ∧ f.exactOn s ∧ ∀ t, allow t → f.exactOn t → fee s ≤ fee t

theorem least_iff (allow : Pick I → Prop) (fee : Pick I → Nat) :
    f.least s allow fee ↔ f.counter.optimal (fun t => allow t ∧ f.harmless t) fee s := by
  constructor
  · rintro ⟨y,g,e⟩
    obtain ⟨h,c⟩ := (f.transpose s).mp g
    exact ⟨⟨y,h⟩,c,fun t a b => e t a.1 ((f.transpose t).mpr ⟨a.2,b⟩)⟩
  · rintro ⟨⟨y,h⟩,c,e⟩
    refine ⟨y,(f.transpose s).mpr ⟨h,c⟩,?_⟩
    intro t a g
    obtain ⟨u,v⟩ := (f.transpose t).mp g
    exact e t ⟨a,u⟩ v

theorem exact_of_sandwich {lo hi : X → Prop}
    (l : ∀ x, lo x → f.D x) (h : ∀ x, f.D x → hi x)
    (pos : ∀ x, hi x → f.target x → f.passes s x)
    (neg : ∀ x, hi x → ¬f.target x → ∃ i, s i ∧ ¬f.probe x i)
    (allow : Pick I → Prop) (fee : Pick I → Nat) (ok : allow s)
    (w : ∀ t, allow t → fee t < fee s →
      ∃ x, lo x ∧ ¬(f.passes t x ↔ f.target x)) :
    f.least s allow fee := by
  refine ⟨ok,(f.transpose s).mpr ⟨fun x d => pos x (h x d),
    fun x p => neg x (h x p.1) p.2⟩,?_⟩
  intro t a e
  apply Nat.le_of_not_gt
  intro cheaper
  obtain ⟨x,p,m⟩ := w t a cheaper
  exact m (e x (l x p))

def ready := (∃ x, f.D x) ∧ f.exactOn s

theorem scope_change (g : Screen X I) (target : ∀ x, g.D x → (f.target x ↔ g.target x))
    (seen : ∀ x, g.D x → (g.passes s x ↔ f.passes s x))
    (prev : f.exactOn s) :
    g.exactOn s ↔ ∀ x, g.D x → ¬f.D x → (g.passes s x ↔ g.target x) := by
  constructor
  · exact fun p x h _ => p x h
  · intro k x h
    by_cases d : f.D x
    · exact (seen x h).trans ((prev x d).trans (target x h))
    · exact k x h d

end Screen
end Joint637
