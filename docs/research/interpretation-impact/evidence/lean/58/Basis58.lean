import Std

namespace Basis58

universe u v
variable {A : Type u} {X : Type v} {k : Bool}

-- X already incorporates feasibility. No enumeration or equality test on X is required.
abbrev Reach (row : X → A → Bool) :=
  { w : A → Bool // ∃ x, row x = w }

def tag (row : X → A → Bool) (x : X) : Reach row :=
  ⟨row x, x, rfl⟩

-- Split only the current subdomain. An empty branch needs no witness.
theorem sample (row : X → A → Bool) (atoms : List A) (p : X → Prop) :
    ∃ xs : List X, ∀ x, p x → ∃ y ∈ xs, p y ∧ ∀ a ∈ atoms, row x a = row y a := by
  classical
  induction atoms generalizing p with
  | nil =>
    by_cases h : ∃ y, p y
    · obtain ⟨y, hy⟩ := h
      exact ⟨[y], fun _ _ => ⟨y, by simp, hy, by simp⟩⟩
    · exact ⟨[], fun x hx => (h ⟨x, hx⟩).elim⟩
  | cons a rest ih =>
    obtain ⟨ls, hl⟩ := ih (fun z => p z ∧ row z a = false)
    obtain ⟨rs, hr⟩ := ih (fun z => p z ∧ row z a = true)
    refine ⟨ls ++ rs, ?_⟩
    intro x hx
    have branch : ∃ y ∈ ls ++ rs, (p y ∧ row y a = row x a) ∧
        ∀ b ∈ rest, row x b = row y b := by
      cases e : row x a with
      | false =>
        obtain ⟨y, hy, h⟩ := hl x ⟨hx, e⟩
        exact ⟨y, List.mem_append.mpr (Or.inl hy), h⟩
      | true =>
        obtain ⟨y, hy, h⟩ := hr x ⟨hx, e⟩
        exact ⟨y, List.mem_append.mpr (Or.inr hy), h⟩
    obtain ⟨y, hy, ⟨py, ha⟩, tail⟩ := branch
    refine ⟨y, hy, py, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with e | h
    · subst b
      exact ha.symm
    · exact tail b h

theorem finiteReach (row : X → A → Bool) (atoms : List A) (full : ∀ a, a ∈ atoms) :
    ∃ vs : List (Reach row), ∀ w, w ∈ vs := by
  obtain ⟨vs, h⟩ := sample (fun w : Reach row => w.val) atoms (fun _ => True)
  refine ⟨vs, ?_⟩
  intro w
  obtain ⟨z, hz, _, he⟩ := h w trivial
  have eq : w = z := Subtype.ext (funext fun a => he a (full a))
  rw [eq]
  exact hz

-- k enables a primitive false constant. With k = false all leaves must be atoms.
inductive Form (A : Type u) (k : Bool) where
  | atom (a : A)
  | falsum (allowed : k = true)
  | neg (p : Form A k)
  | conj (p q : Form A k)
  | disj (p q : Form A k)

def eval (w : A → Bool) : Form A k → Bool
  | .atom a => w a
  | .falsum _ => false
  | .neg p => !(eval w p)
  | .conj p q => eval w p && eval w q
  | .disj p q => eval w p || eval w q

def bottom (seed : Form A k) : Form A k := .conj seed (.neg seed)

theorem evalBottom (seed : Form A k) (w : A → Bool) :
    eval w (bottom seed) = false := by
  simp only [bottom, eval]
  cases eval w seed <;> rfl

def signed (p : Form A k) (b : Bool) : Form A k :=
  if b then p else .neg p

theorem evalSigned (w : A → Bool) (p : Form A k) (b : Bool) :
    eval w (signed p b) = true ↔ eval w p = b := by
  cases b <;> simp [signed, eval]

-- For an atomic seed the final literal repeats one coordinate and needs no constant.
def clause (seed : Form A k) (z : A → Bool) : List A → Form A k
  | [] => signed seed (eval z seed)
  | a :: rest => .conj (signed (.atom a) (z a)) (clause seed z rest)

theorem evalClause (seed : Form A k) (z w : A → Bool) (atoms : List A) :
    eval w (clause seed z atoms) = true ↔
      (∀ a ∈ atoms, w a = z a) ∧ eval w seed = eval z seed := by
  induction atoms with
  | nil => simp [clause, evalSigned]
  | cons a rest ih => simp [clause, eval, evalSigned, ih, and_assoc]

variable {row : X → A → Bool}

theorem isolate (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (z w : Reach row) : eval w.val (clause seed z.val atoms) = true ↔ w = z := by
  rw [evalClause]
  constructor
  · intro h
    exact Subtype.ext (funext fun a => h.1 a (full a))
  · intro h
    subst w
    exact ⟨fun _ _ => rfl, rfl⟩

def dnf (seed : Form A k) (atoms : List A) : List (Reach row) → Form A k
  | [] => bottom seed
  | z :: rest => .disj (clause seed z.val atoms) (dnf seed atoms rest)

theorem evalDnf (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (vs : List (Reach row)) (w : Reach row) :
    eval w.val (dnf seed atoms vs) = true ↔ w ∈ vs := by
  induction vs with
  | nil => simp [dnf, evalBottom]
  | cons z rest ih =>
    simp only [dnf, eval, Bool.or_eq_true, isolate seed atoms full z w, ih, List.mem_cons]

theorem synthesis (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (g : Reach row → Bool) : ∃ p : Form A k, ∀ w : Reach row, eval w.val p = g w := by
  obtain ⟨vs, hv⟩ := finiteReach row atoms full
  refine ⟨dnf seed atoms (vs.filter g), ?_⟩
  intro w
  have extBool : ∀ b d : Bool, (b = true ↔ d = true) → b = d := by
    intro b d
    cases b <;> cases d <;> simp
  apply extBool
  rw [evalDnf seed atoms full, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hv w, h⟩⟩

def Stable (row : X → A → Bool) (q : X → Bool) : Prop :=
  ∀ x y, row x = row y → q x = q y

def Expressible (k : Bool) (row : X → A → Bool) (q : X → Bool) : Prop :=
  ∃ p : Form A k, ∀ x, eval (row x) p = q x

noncomputable def rep (w : Reach row) : X := Classical.choose w.property

theorem repRow (w : Reach row) : row (rep w) = w.val :=
  Classical.choose_spec w.property

theorem expressibleIff (row : X → A → Bool) (seed : Form A k)
    (atoms : List A) (full : ∀ a, a ∈ atoms) (q : X → Bool) :
    Expressible k row q ↔ Stable row q := by
  constructor
  · rintro ⟨p, hp⟩ x y e
    rw [← hp x, ← hp y, e]
  · intro h
    obtain ⟨p, hp⟩ := synthesis seed atoms full (fun w : Reach row => q (rep w))
    refine ⟨p, fun x => ?_⟩
    exact (hp (tag row x)).trans (h (rep (tag row x)) x (repRow (tag row x)))

theorem atomBasis (row : X → A → Bool) (a : A) (atoms : List A)
    (full : ∀ b, b ∈ atoms) (q : X → Bool) :
    Expressible false row q ↔ Stable row q :=
  expressibleIff row (Form.atom (k := false) a) atoms full q

-- Count functions on feasible facts, identifying all expressions with the same behavior.
abbrev Behavior (k : Bool) (row : X → A → Bool) :=
  { q : X → Bool // Expressible k row q }

noncomputable def toTable (b : Behavior k row) (w : Reach row) : Bool :=
  b.val (rep w)

def fromTable (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (g : Reach row → Bool) : Behavior k row :=
  ⟨fun x => g (tag row x), (expressibleIff row seed atoms full (fun x => g (tag row x))).mpr (by
    intro x y he
    have eq : tag row x = tag row y := Subtype.ext he
    exact congrArg g eq)⟩

theorem toFrom (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (g : Reach row → Bool) : toTable (fromTable seed atoms full g) = g := by
  funext w
  change g (tag row (rep w)) = g w
  have eq : tag row (rep w) = w := Subtype.ext (repRow w)
  exact congrArg g eq

theorem fromTo (seed : Form A k) (atoms : List A) (full : ∀ a, a ∈ atoms)
    (b : Behavior k row) : fromTable seed atoms full (toTable b) = b := by
  apply Subtype.ext
  funext x
  have h := (expressibleIff row seed atoms full b.val).mp b.property
  exact h (rep (tag row x)) x (repRow (tag row x))

def Covers (row : X → A → Bool) (test : X → Prop) : Prop :=
  ∀ w : Reach row, ∃ y, test y ∧ tag row y = w

def Separates (k : Bool) (row : X → A → Bool) (test : X → Prop) : Prop :=
  ∀ p q : Form A k, ∀ x, eval (row x) p ≠ eval (row x) q →
    ∃ y, test y ∧ eval (row y) p ≠ eval (row y) q

theorem testIff (row : X → A → Bool) (seed : Form A k) (atoms : List A)
    (full : ∀ a, a ∈ atoms) (test : X → Prop) :
    Separates k row test ↔ Covers row test := by
  constructor
  · intro hs w
    obtain ⟨x, hx⟩ := w.property
    have diff : eval (row x) (clause seed w.val atoms) ≠ eval (row x) (bottom seed) := by
      rw [hx, (isolate seed atoms full w w).mpr rfl, evalBottom]
      intro h
      cases h
    obtain ⟨y, hy, hd⟩ := hs _ _ x diff
    rw [evalBottom] at hd
    refine ⟨y, hy, (isolate seed atoms full w (tag row y)).mp ?_⟩
    change eval (row y) (clause seed w.val atoms) = true
    cases e : eval (row y) (clause seed w.val atoms) with
    | false => exact (hd e).elim
    | true => rfl
  · intro cover p q x h
    obtain ⟨y, hy, he⟩ := cover (tag row x)
    refine ⟨y, hy, ?_⟩
    change eval (tag row y).val p ≠ eval (tag row y).val q
    rw [he]
    exact h

theorem emptyNoConst (p : Form Empty false) : False := by
  induction p with
  | atom a => cases a
  | falsum h => cases h
  | neg _ ih => exact ih
  | conj _ _ ih _ => exact ih
  | disj _ _ ih _ => exact ih

theorem emptyWithConst (row : X → Empty → Bool) (q : X → Bool) :
    Expressible true row q ↔ ∀ x y, q x = q y := by
  rw [expressibleIff row (Form.falsum (k := true) rfl) [] (fun a => nomatch a) q]
  constructor
  · intro h x y
    exact h x y (funext fun a => nomatch a)
  · intro h x y _
    exact h x y

end Basis58

#print axioms Basis58.sample
#print axioms Basis58.finiteReach
#print axioms Basis58.evalBottom
#print axioms Basis58.evalSigned
#print axioms Basis58.evalClause
#print axioms Basis58.isolate
#print axioms Basis58.evalDnf
#print axioms Basis58.synthesis
#print axioms Basis58.repRow
#print axioms Basis58.expressibleIff
#print axioms Basis58.atomBasis
#print axioms Basis58.toFrom
#print axioms Basis58.fromTo
#print axioms Basis58.testIff
#print axioms Basis58.emptyNoConst
#print axioms Basis58.emptyWithConst
