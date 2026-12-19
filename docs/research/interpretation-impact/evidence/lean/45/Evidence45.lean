import Synthesis44
namespace Evidence45
open Hull44 Source42 Back42 Forward43 Bridge42 Synthesis44 Link41 Source40 Cert40 Text31 Env41
variable {A K X W Q T J : Type}

theorem freeChoice (t i : A → Prop) :
    Nonempty (Derivation t i) ↔ ∀ x, t x → i x := by
  constructor
  · rintro ⟨d⟩
    exact reachSafe d
  · intro h
    exact ⟨⟨t,fun _ _ => False,fun _ e => .base e,h,fun _ _ v _ => v.elim⟩⟩

variable [DecidableEq K]
structure File (A K : Type) where
  key : A → K
  rows : List (A × Bool)

variable (d : File A K)
def seen (b : Bool) (x : A) :=
  d.rows.any (fun y => (d.key x == d.key y.1) && (y.2 == b))
def low (x : A) := seen d true x
def high (x : A) := !seen d false x
def matchesFile (t : A → Prop) :=
  (∀ x y, d.key x = d.key y → (t x ↔ t y)) ∧
  ∀ y ∈ d.rows, t y.1 ↔ y.2 = true

theorem seenIff (b : Bool) (x : A) :
    seen d b x = true ↔ ∃ y ∈ d.rows, d.key x = d.key y.1 ∧ y.2 = b := by
  simp [seen]
theorem label {t : A → Prop} (h : matchesFile d t) (b : Bool) (x : A)
    (e : seen d b x = true) : t x ↔ b = true := by
  obtain ⟨y,m,k,rfl⟩ := (seenIff d b x).mp e
  exact (h.1 _ _ k).trans (h.2 y m)

def posProof {t : A → Prop} (h : matchesFile d t) :
    Derivation t (fun x => high d x = true) where
  seed x := seen d false x = false
  step _ _ := False
  accounts x p := by
    apply R41A.Reach.base
    cases e : seen d false x with
    | false => rfl
    | true => exact (Bool.false_ne_true ((label d h false x e).mp p)).elim
  starts x e := by simp [high,e]
  extendsHere _ _ bad _ := bad.elim

def negProof {t : A → Prop} (h : matchesFile d t) :
    Derivation (fun x => ¬t x) (fun x => low d x = false) where
  seed x := seen d true x = false
  step _ _ := False
  accounts x n := by
    apply R41A.Reach.base
    cases e : seen d true x with
    | false => rfl
    | true => exact (n ((label d h true x e).mpr rfl)).elim
  starts _ e := e
  extendsHere _ _ bad _ := bad.elim

theorem bounds {t : A → Prop} (h : matchesFile d t) :
    Between (fun x => low d x = true) (fun x => high d x = true) t :=
  anchored _ _ (posProof d h) (negProof d h)
theorem extrema {t : A → Prop} (h : matchesFile d t) :
    matchesFile d (fun x => low d x = true) ∧ matchesFile d (fun x => high d x = true) := by
  constructor
  · constructor
    · intro x y e; simp only [low,seen,e]
    · intro y m
      exact ⟨fun z => (h.2 y m).mp ((bounds d h).1 _ z),
        fun z => (seenIff d true _).mpr ⟨y,m,rfl,z⟩⟩
  · constructor
    · intro x y e; simp only [high,seen,e]
    · intro y m
      constructor
      · intro q
        cases e : y.2 with
        | true => rfl
        | false =>
          have k := (seenIff d false y.1).mpr ⟨y,m,rfl,e⟩
          simp [high,k] at q
      · exact fun z => (bounds d h).2 _ ((h.2 y m).mpr z)

theorem exactO5 {t : A → Prop} (h : matchesFile d t) (report : A → Prop) :
    (∀ u, matchesFile d u → ∀ x, u x → report x) ↔
      ∀ x, ¬ report x → seen d false x = true := by
  constructor
  · intro k x n
    cases e : seen d false x with
    | true => rfl
    | false => exact (n (k _ (extrema d h).2 x (by simp [high,e]))).elim
  · intro k u z x a
    apply Classical.byContradiction
    intro n
    exact Bool.false_ne_true ((label d z false x (k x n)).mp a)

theorem exactO6 {t : A → Prop} (h : matchesFile d t) (permit : A → Prop) :
    (∀ u, matchesFile d u → ∀ x, permit x → u x) ↔
      ∀ x, permit x → seen d true x = true :=
  ⟨fun k => k _ (extrema d h).1,fun k _ z x p => (label d z true x (k x p)).mpr rfl⟩

theorem dualCompletion {t : A → Prop} (h : matchesFile d t) (x : A)
    (a : seen d true x = false) (b : seen d false x = false) :
    ∃ u v, matchesFile d u ∧ matchesFile d v ∧ u x ∧ ¬v x :=
  ⟨_,_,(extrema d h).2,(extrema d h).1,by simp [high,b],by simp [low,a]⟩

theorem consistentIff :
    (∃ t, matchesFile d t) ↔ ∀ x, seen d true x = true → seen d false x = false := by
  constructor
  · rintro ⟨t,h⟩ x y
    have q := (bounds d h).2 x ((bounds d h).1 x y)
    simpa [high] using q
  · intro k
    refine ⟨fun x => low d x = true,?_,?_⟩
    · intro x y e; simp only [low,seen,e]
    · intro y m
      constructor
      · intro a
        cases e : y.2 with
        | true => rfl
        | false =>
          exact (Bool.false_ne_true ((k _ a).symm.trans ((seenIff d false _).mpr ⟨y,m,rfl,e⟩))).elim
      · exact fun z => (seenIff d true _).mpr ⟨y,m,rfl,z⟩
end Evidence45

#print axioms Evidence45.freeChoice
#print axioms Evidence45.seenIff
#print axioms Evidence45.label
#print axioms Evidence45.bounds
#print axioms Evidence45.extrema
#print axioms Evidence45.exactO5
#print axioms Evidence45.exactO6
#print axioms Evidence45.dualCompletion
#print axioms Evidence45.consistentIff
