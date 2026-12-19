import Chain61
/-! An observation-independent test basis shared by every projection of a fixed binary vocabulary.
The allowed domain need not be a cube or a product. Edges are unordered. -/
namespace Basis61
open Chain61

variable {X K O : Type}

def record (o : X → O) (f : K → X → Bool) (s : K → Prop) (x : X) :=
  (o x, fun k : {i // s i} => f k.val x)

theorem same {o : X → O} {f : K → X → Bool} {s : K → Prop} {x y : X} :
    record o f s x = record o f s y ↔
    o x = o y ∧ ∀ i, s i → f i x = f i y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun i e =>
      congrFun (congrArg Prod.snd h) ⟨i,e⟩⟩
  · rintro ⟨h,e⟩
    exact Prod.ext h (funext fun k => e k.val k.property)

def between (f : K → X → Bool) (x y z : X) : Prop :=
  ∀ i, f i x = f i y → f i x = f i z

def required (D : X → Prop) (o : X → O) (f : K → X → Bool) (x y : X) : Prop :=
  fiber D o x y ∧ x ≠ y ∧
  ∀ z, D z → o x = o z → between f x y z → z = x ∨ z = y

def robust (D : X → Prop) (o : X → O) (f : K → X → Bool) (S : Pairs X) :=
  ∀ s, ExactFor (tested D (record o f s) S) (fiber D (record o f s)) Bool

/-- A two-point class forces a direct comparison. -/
theorem forced {D : X → Prop} {o : X → O} {f : K → X → Bool} {S : Pairs X}
    (h : robust D o f S) {x y : X} (m : required D o f x y) :
    S x y ∨ S y x := by
  classical
  apply Classical.byContradiction
  intro absent
  let s := fun i => f i x = f i y
  let a := fun z => decide (x = z)
  have link : ∀ p q, record o f s p = record o f s q → D q →
      (S p q ∨ S q p) → x = p → x = q := by
    intro p q eq dq step xp
    subst p
    obtain ⟨oo,sp⟩ := same.mp eq
    rcases m.2.2 q dq oo sp with e|e
    · exact e.symm
    · subst q
      exact False.elim (absent step)
  have localOK : Agrees (tested D (record o f s) S) a := by
    intro p q e
    have pq : x = p ↔ x = q :=
      ⟨link p q e.1.2.2 e.1.2.1 (.inl e.2), link q p e.1.2.2.symm e.1.1 (.inr e.2)⟩
    simp only [a,pq]
  have r : fiber D (record o f s) x y :=
    ⟨m.1.1,m.1.2.1,same.mpr ⟨m.1.2.2, fun _ e => e⟩⟩
  have contra := (h s a).mp localOK x y r
  simp [a,m.2.1] at contra

def dist (f : K → X → Bool) : List K → X → X → Nat
 | [],_,_ => 0
 | i::ks,x,y => dist f ks x y + (if f i x = f i y then 0 else 1)

theorem add_distance {f : K → X → Bool} (l : List K) {x y z : X}
    (h : between f x y z) : dist f l x y = dist f l x z + dist f l z y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have u := h i
    simp only [dist,ih]
    revert u
    cases f i x <;> cases f i y <;> cases f i z <;> simp <;> omega

theorem zero {f : K → X → Bool} {l : List K} {x y : X} (d : dist f l x y = 0) :
    ∀ i ∈ l, f i x = f i y := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [dist] at d
    have d0 : dist f l x y = 0 := by omega
    intro k hk
    rcases List.mem_cons.mp hk with e|e
    · subst k
      apply Classical.byContradiction
      intro ne
      simp [ne] at d
    · exact ih d0 _ e

/-- Injectivity within a base class suffices. No global independence of features. -/
def separated (D : X → Prop) (o : X → O) (f : K → X → Bool) (ks : List K) :=
  ∀ x y, fiber D o x y → (∀ i ∈ ks, f i x = f i y) → x = y

theorem enough {D : X → Prop} {o : X → O} {f : K → X → Bool} {S : Pairs X}
    {ks : List K} (inj : separated D o f ks)
    (has : ∀ x y, required D o f x y → S x y ∨ S y x) : robust D o f S := by
  intro s
  apply (fixed_iff _ _ _).mpr
  suffices all : ∀ n x y, dist f ks x y ≤ n → fiber D (record o f s) x y →
        Chain (tested D (record o f s) S) x y from fun x y q => all _ x y (Nat.le_refl _) q
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y le h
    obtain ⟨hx,hy,eq⟩ := h
    obtain ⟨oo,agree⟩ := same.mp eq
    by_cases xy : x = y
    · subst y; exact .stay x
    by_cases req : required D o f x y
    · rcases has x y req with a|a
      · exact .step ⟨⟨hx,hy,eq⟩,a⟩
      · exact .back (.step ⟨⟨hy,hx,eq.symm⟩,a⟩)
    have mid : ∃ z, D z ∧ o x = o z ∧ between f x y z ∧ z ≠ x ∧ z ≠ y := by
      classical
      apply Classical.byContradiction
      intro none
      apply req
      refine ⟨⟨hx,hy,oo⟩,xy,?_⟩
      intro z dz oz bz
      by_cases zx : z = x
      · exact .inl zx
      · exact .inr (Classical.byContradiction fun zy => none ⟨z,dz,oz,bz,zx,zy⟩)
    obtain ⟨z,dz,oz,bz,zx,zy⟩ := mid
    have xz : record o f s x = record o f s z :=
      same.mpr ⟨oz, fun k a => bz k (agree k a)⟩
    have left : dist f ks x z ≠ 0 :=
      fun h => zx (inj x z ⟨hx,dz,oz⟩ (zero h)).symm
    have right : dist f ks z y ≠ 0 :=
      fun h => zy (inj z y ⟨dz,hy,oz.symm.trans oo⟩ (zero h))
    have sum := add_distance ks bz
    exact .link
      (ih (dist f ks x z) (by omega) x z (Nat.le_refl _) ⟨hx,dz,xz⟩)
      (ih (dist f ks z y) (by omega) z y (Nat.le_refl _) ⟨dz,hy,xz.symm.trans eq⟩)

/-- Exact unique smallest unordered comparison set for simultaneous projection testing. -/
theorem basis_iff {D : X → Prop} {o : X → O} {f : K → X → Bool}
    {ks : List K} (inj : separated D o f ks) (S : Pairs X) :
    robust D o f S ↔ ∀ x y, required D o f x y → S x y ∨ S y x :=
  ⟨fun h _ _ r => forced h r, enough inj⟩

theorem itself {D : X → Prop} {o : X → O} {f : K → X → Bool}
    {ks : List K} (inj : separated D o f ks) :
    robust D o f (required D o f) := enough inj (fun _ _ h => .inl h)

theorem reflect {D : X → Prop} {o : X → O} {f : K → X → Bool}
    {S : Pairs X} (has : robust D o f S)
    (s : K → Prop) {A : Type} (a : X → A) :
    Agrees (tested D (record o f s) S) a ↔ Agrees (fiber D (record o f s)) a :=
  fixed_sound ((fixed_iff _ _ _).mp (has s)) a

end Basis61
