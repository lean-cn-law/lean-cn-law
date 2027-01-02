import Trees62
/-!
Construct local tests without trying to recover an entire interpretation space.
For each set of positive demands use downward-cofinal legal representatives.
No arbitrary intersection of legal completions is assumed feasible.
-/
namespace Small62
open Release62 PeerB62
variable {A I : Type}
abbrev State (A : Type) := A → Bool
def Below (x y : State A) := ∀ a, x a = true → y a = true
def Need (p : A → Prop) (x : State A) := ∀ a, p a → x a = true

/-- A table returns candidate worlds per positive demand. Only the demands
used below need construction. A product assumption is not required. -/
def Reps (D : State A → Prop) (r : (A → Prop) → State A → Prop) (p : A → Prop) :=
  (∀ y, r p y → D y) ∧
  (∀ x, D x → Need p x → ∃ y, r p y ∧ Need p y ∧ Below y x)

def Body (b : A × Bool → Prop) (x : State A) := ∀ l, b l → x l.1 = l.2
def pos (b : A × Bool → Prop) (a : A) := b (a,true)

theorem shrink {x y : State A} {b : A × Bool → Prop}
    (h : Body b x) (le : Below y x) (n : Need (pos b) y) : Body b y := by
  rintro ⟨a,_|_⟩ l
  · have hx : x a = false := h _ l
    show y a = false
    cases t : y a with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hx.symm.trans (le a t)))
  · exact n a l

variable {D : State A → Prop} {r : (A → Prop) → State A → Prop}
theorem small {b : A × Bool → Prop} (cover : Reps D r (pos b)) :
    (∃ x, D x ∧ Body b x) ↔ ∃ y, r (pos b) y ∧ Body b y := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,n,lt⟩ := cover.2 x hx (fun a ha => h (a,true) ha)
    exact ⟨y,hy,shrink h lt n⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,cover.1 y hy,h⟩

/-- Exact gain tests over only the positive facts of the chosen branch. -/
theorem gain (R : I → A × Bool → Prop) (cover : ∀ i, Reps D r (pos (R i))) :
    (∃ x, D x ∧ Answer R x) ↔ ∃ i y, r (pos (R i)) y ∧ Body (R i) y := by
  constructor
  · rintro ⟨x,hx,i,h⟩
    exact ⟨i,(small (cover i)).mp ⟨x,hx,h⟩⟩
  · rintro ⟨i,y,hy,h⟩
    exact ⟨y,(cover i).1 y hy,i,h⟩

def flipped (s : I → A × Bool) (l : A × Bool) :=
  ∃ i, l = ((s i).1, need (s i))
theorem reverse_body (s : I → A × Bool) (x : State A) :
    Body (flipped s) x ↔ Blocks s x := by
  constructor
  · exact fun h i => h _ ⟨i,rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact h i

def Choice (R : I → A × Bool → Prop) (s : I → A × Bool) := ∀ i, R i (s i)

/-- Only simultaneous blockers can erase a previously available answer. -/
theorem loss (R : I → A × Bool → Prop) (z : State A) (old : Answer R z)
    (cover : ∀ s, Choice R s → Reps D r (pos (flipped s))) :
    Lost R D z ↔ ∃ s, Choice R s ∧
      ∃ y, r (pos (flipped s)) y ∧ Blocks s y := by
  rw [loss_iff R D z old]
  constructor
  · rintro ⟨s,hs,x,hx,k⟩
    obtain ⟨y,hy,h⟩ := (small (cover s hs)).mp ⟨x,hx,(reverse_body _ _).mpr k⟩
    exact ⟨s,hs,y,hy,(reverse_body _ _).mp h⟩
  · rintro ⟨s,hs,y,hy,k⟩
    exact ⟨s,hs,y,(cover s hs).1 _ hy,k⟩

/-- Local completeness of an arbitrary family of signed derivations. The
comparison is with the entire old answer, never with the same branch alone. -/
theorem stable (R : I → A × Bool → Prop) (z : State A)
    (plus : ∀ i, Reps D r (pos (R i)))
    (minus : ∀ s, Choice R s → Reps D r (pos (flipped s))) :
    (∀ x, D x → (Answer R z ↔ Answer R x)) ↔
      (∀ i y, r (pos (R i)) y → Body (R i) y → Answer R z) ∧
      (Answer R z → ¬∃ s, Choice R s ∧ ∃ y, r (pos (flipped s)) y ∧ Blocks s y) := by
  constructor
  · intro h
    refine ⟨fun i y a b => (h y ((plus i).1 y a)).mpr ⟨i,b⟩, ?_⟩
    intro hz e
    obtain ⟨_,x,hx,n⟩ := (loss R z hz minus).mpr e
    exact n ((h x hx).mp hz)
  · rintro ⟨up,down⟩ x hx
    constructor
    · intro hz
      exact Classical.byContradiction (fun n => down hz
        ((loss R z hz minus).mp ⟨hz,x,hx,n⟩))
    · intro yes
      obtain ⟨i,y,hy,b⟩ := (gain R plus).mp ⟨x,hx,yes⟩
      exact up i y hy b

/-- The canonical extension in an interval-closed domain. -/
noncomputable def add (a : State A) (p : A → Prop) (k : A) : Bool := by
  classical
  exact decide (a k = true ∨ p k)

theorem add_iff (a : State A) (p : A → Prop) (k : A) :
    add a p k = true ↔ a k = true ∨ p k := by
  classical
  simp [add]

def singleton (a : State A) (D : State A → Prop) (p : A → Prop) (y : State A) :=
  y = add a p ∧ D y

theorem interval (a : State A) (base : ∀ x, D x → Below a x)
    (down : ∀ x y, D x → Below a y → Below y x → D y) (p : A → Prop) :
    Reps D (singleton a D) p := by
  refine ⟨fun _ h => h.2,?_⟩
  intro x hx n
  have up : Below a (add a p) := fun k h => (add_iff a p k).mpr (.inl h)
  have low : Below (add a p) x := fun k hk =>
    ((add_iff _ _ k).mp hk).elim (base _ hx k) (n k)
  exact ⟨add a p,⟨rfl,down x _ hx up low⟩,
    fun k h => (add_iff _ _ k).mpr (.inr h),low⟩

/-- Intermediate records need not be legal. A least legal extension suffices. -/
def least (D : State A → Prop) (p : A → Prop) (y : State A) :=
  D y ∧ Need p y ∧ ∀ x, D x → Need p x → Below y x

theorem closure (p : A → Prop)
    (h : (∃ x, D x ∧ Need p x) → ∃ y, least D p y) :
    Reps D (least D) p := by
  refine ⟨fun _ v => v.1,fun x hx hp => ?_⟩
  obtain ⟨y,hy⟩ := h ⟨x,hx,hp⟩
  exact ⟨y,hy,hy.2.1,hy.2.2 x hx hp⟩

end Small62
