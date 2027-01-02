import Origin47
namespace Separate47
open Origin47
variable {W H V Q B : Type} (D : W → Prop) (A : W → H → Prop) (v : W → V)
    (test : W → Q → B) (S : Q → Prop)

def key (x : W) := (v x, fun q : {q // S q} => test x q.val)
def exactAt := ∀ x y, D x → D y → key v test S x = key v test S y → A x = A y
def covers := ∀ x y, conflict D A v x y → ∃ q, S q ∧ test x q ≠ test y q

theorem sameKey (x y : W) :
    key v test S x = key v test S y ↔ v x = v y ∧ Cover19.same test S x y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,fun q hq => congrFun (congrArg Prod.snd h) ⟨q,hq⟩⟩
  · rintro ⟨e,g⟩
    exact Prod.ext e (funext fun q => g q.val q.property)

def fiber (z : V) := fun x => D x ∧ v x = z
theorem byFiber :
    exactAt D A v test S ↔ ∀ z, Cover19.enough (fiber D v z) test A S := by
  constructor
  · rintro e z x y ⟨dx,hx⟩ ⟨dy,hy⟩ eq a
    have := e x y dx dy ((sameKey v test S x y).mpr ⟨hx.trans hy.symm,eq⟩)
    rw [this]
  · intro e x y dx dy k
    obtain ⟨h,s⟩ := (sameKey v test S x y).mp k
    exact funext fun a => propext (e _ x y ⟨dx,h⟩ ⟨dy,rfl⟩ s a)

theorem readBack :
    exactAt D A v test S ↔ ∀ x, D x → ∀ a,
      Cover19.decode (fiber D v (v x)) test A S (test x) a ↔ A x a := by
  rw [byFiber]
  constructor
  · intro h x d
    exact (Cover19.exactDecode _ _ _ _).mp (h (v x)) x ⟨d,rfl⟩
  · intro h z
    apply (Cover19.exactDecode _ _ _ _).mpr
    rintro x ⟨d,rfl⟩
    exact h x d

theorem separation : exactAt D A v test S ↔ covers D A v test S := by
  rw [byFiber]
  have first (e : ∀ z, Cover19.enough (fiber D v z) test A S) (x y : W)
      (dx : D x) (dy : D y) (eq : v x = v y) (a : Cover19.apart A x y) :
      ∃ q, S q ∧ test x q ≠ test y q :=
    (Cover19.hit _ _ _ _).mp (e (v y)) x y ⟨dx,eq⟩ ⟨dy,rfl⟩ a
  constructor
  · rintro e x y ⟨dx,dy,ne,eq⟩
    by_cases h : Cover19.apart A x y
    · exact first e x y dx dy eq h
    · by_cases g : Cover19.apart A y x
      · obtain ⟨q,k,l⟩ := first e y x dy dx eq.symm g
        exact ⟨q,k,Ne.symm l⟩
      · exact (ne (funext fun a => propext
          ⟨fun b => Classical.byContradiction fun c => h ⟨a,b,c⟩,
           fun b => Classical.byContradiction fun c => g ⟨a,b,c⟩⟩)).elim
  · intro h z
    apply (Cover19.hit _ _ _ _).mpr
    rintro x y ⟨dx,hx⟩ ⟨dy,hy⟩ ⟨a,w,n⟩
    exact h x y ⟨dx,dy,fun r => n (r ▸ w),hx.trans hy.symm⟩

theorem blocked :
    ¬ exactAt D A v test S ↔
      ∃ x y, conflict D A v x y ∧ Cover19.same test S x y := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    intro x y dx dy k
    obtain ⟨h,e⟩ := (sameKey v test S x y).mp k
    exact Classical.byContradiction fun neq => no ⟨x,y,⟨dx,dy,neq,h⟩,e⟩
  · rintro ⟨x,y,b,h⟩ g
    exact b.2.2.1 (g x y b.1 b.2.1 ((sameKey v test S x y).mpr ⟨b.2.2.2,h⟩))

theorem pointwise :
    exactAt D A v test S ↔
    ∀ x, D x → Minimum.Valid (fiber D v (v x)) test A x S := by
  constructor
  · exact fun h x d => ⟨⟨d,rfl⟩, fun y e k => h x y d e.1 ((sameKey v test S x y).mpr ⟨e.2.symm,k⟩)⟩
  · intro h x y dx dy k
    obtain ⟨e,m⟩ := (sameKey v test S x y).mp k
    exact (h x dx).2 y ⟨dy,e.symm⟩ m

theorem noTool (allowed : Q → Prop) :
    (∀ T, (∀ q, T q → allowed q) → ¬ exactAt D A v test T) ↔
    ∃ x y, conflict D A v x y ∧ Cover19.same test allowed x y := by
  constructor
  · exact fun h => (blocked D A v test allowed).mp (h allowed fun _ a => a)
  · rintro ⟨x,y,h,m⟩ T sub
    exact (blocked D A v test T).mpr ⟨x,y,h,fun i t => m i (sub i t)⟩

theorem located (st : Nat → W → V) (n : Nat) (path : chain D st n) :
    exactAt D A (st n) test S ↔ ∀ i, i ≤ n → ∀ x y, born D A st x y i →
      ∃ q, S q ∧ test x q ≠ test y q := by
  rw [separation]
  constructor
  · intro h i le x y b
    exact h x y ((findOrigin D A st n path x y).mpr ⟨i,le,b⟩)
  · intro h x y c
    obtain ⟨i,le,b⟩ := (findOrigin D A st n path x y).mp c
    exact h i le x y b

/-- Available external responses may distinguish internal losses too. -/
theorem independence {U : Type} (raw : W → U)
    (factors : ∀ x y, D x → D y → raw x = raw y → v x = v y) :
    exactAt D A raw test S ↔ ∃ repair : U → U,
      exactAt D A (fun x => (v x,repair (raw x))) test S := by
  constructor
  · refine fun h => ⟨id,?_⟩
    intro x y dx dy k
    obtain ⟨a,b⟩ := (sameKey _ _ _ _ _).mp k
    exact h x y dx dy ((sameKey _ _ _ _ _).mpr ⟨congrArg Prod.snd a,b⟩)
  · rintro ⟨f,h⟩ x y dx dy k
    obtain ⟨a,b⟩ := (sameKey _ _ _ _ _).mp k
    exact h x y dx dy ((sameKey _ _ _ _ _).mpr
      ⟨Prod.ext (factors x y dx dy a) (congrArg f a),b⟩)
end Separate47

#print axioms Separate47.sameKey
#print axioms Separate47.byFiber
#print axioms Separate47.readBack
#print axioms Separate47.separation
#print axioms Separate47.blocked
#print axioms Separate47.pointwise
#print axioms Separate47.noTool
#print axioms Separate47.located
#print axioms Separate47.independence
