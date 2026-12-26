import Std

namespace Hidden55
variable {W H G Q B I R : Type} (D : W → G → Prop) (A : W → H → Prop)
  (f : W → Q → B) (dep : G → I → Q → Prop) (k : Nat) (reads : R → Q → Prop)

def hit (g : G) (u : List I) (q : Q) := ∃ i ∈ u, dep g i q

-- One graph for the whole report. Unread coordinates are unconstrained.
def live (rs : List R) (x : W) (y : Q → B) :=
  ∃ g, D x g ∧ ∃ u : List I, u.length ≤ k ∧
    ∀ r ∈ rs, ∀ q, reads r q → ¬hit dep g u q → y q = f x q

def good (rs : List R) :=
  ∃ decode : (Q → B) → H → Prop, ∀ x y, live D f dep k reads rs x y → decode y = A x

structure Test where
  x : W
  z : W
  g : G
  h : G
  dx : D x g
  dz : D z h
  diff : A x ≠ A z
  u : List I
  v : List I
  bu : u.length ≤ k
  bv : v.length ≤ k

def survives (t : Test (I := I) D A k) (r : R) :=
  ∃ q, reads r q ∧ f t.x q ≠ f t.z q ∧ ¬hit dep t.g t.u q ∧ ¬hit dep t.h t.v q

theorem transversal (rs : List R) :
    good D A f dep k reads rs ↔
      ∀ t : Test (I := I) D A k, ∃ r ∈ rs, survives D A f dep k reads t r := by
  classical
  constructor
  · rintro ⟨d,hd⟩ t
    apply Classical.byContradiction
    intro miss
    let y := fun q => if hit dep t.g t.u q then f t.z q else f t.x q
    have left : live D f dep k reads rs t.x y := by
      refine ⟨t.g,t.dx,t.u,t.bu,?_⟩
      intro r m q a n
      simp only [y, ite_eq_right n]
    have right : live D f dep k reads rs t.z y := by
      refine ⟨t.h,t.dz,t.v,t.bv,?_⟩
      intro r m q a n
      by_cases b : hit dep t.g t.u q
      · simp only [y, ite_eq_left b]
      · simp only [y, ite_eq_right b]
        exact Classical.byContradiction fun ne => miss ⟨r,m,q,a,ne,b,n⟩
    exact t.diff ((hd t.x y left).symm.trans (hd t.z y right))
  · intro cover
    refine ⟨fun y p => ∃ z, live D f dep k reads rs z y ∧ A z p, ?_⟩
    intro x y hx
    apply funext
    intro p
    apply propext
    constructor
    · rintro ⟨z,hz,hp⟩
      have e : A x = A z := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨g,dx,u,bu,l⟩ := hx
        obtain ⟨h,dz,v,bv,s⟩ := hz
        obtain ⟨r,m,q,a,b,n,o⟩ := cover ⟨x,z,g,h,dx,dz,ne,u,v,bu,bv⟩
        exact b ((l r m q a n).symm.trans (s r m q a o))
      rw [e]
      exact hp
    · exact fun hp => ⟨x,hx,hp⟩

def least (rs : List R) := good D A f dep k reads rs ∧
  ∀ ts, good D A f dep k reads ts → rs.length ≤ ts.length

theorem minimum (rs : List R) :
    least D A f dep k reads rs ↔
      (∀ t : Test (I := I) D A k, ∃ r ∈ rs, survives D A f dep k reads t r) ∧
      ∀ ts : List R, ts.length < rs.length →
        ∃ t : Test (I := I) D A k, ∀ r ∈ ts, ¬survives D A f dep k reads t r := by
  constructor
  · rintro ⟨g,l⟩
    refine ⟨(transversal D A f dep k reads rs).mp g, ?_⟩
    intro ts lt
    apply Classical.byContradiction
    intro no
    refine Nat.not_le.mpr lt (l ts ?_)
    apply (transversal D A f dep k reads ts).mpr
    intro t
    exact Classical.byContradiction fun n => no ⟨t,fun r m a => n ⟨r,m,a⟩⟩
  · rintro ⟨c,l⟩
    refine ⟨(transversal D A f dep k reads rs).mpr c, ?_⟩
    intro ts h
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨t,n⟩ := l ts lt
    obtain ⟨r,m,s⟩ := (transversal D A f dep k reads ts).mp h t
    exact n r m s

def joined (_ : G) (i : I) (q : Q) := ∃ g, dep g i q

theorem unionSuffices (rs : List R) :
    good D A f (joined dep) k reads rs → good D A f dep k reads rs := by
  rintro ⟨d,a⟩
  refine ⟨d,?_⟩
  rintro x y ⟨g,dx,u,b,l⟩
  apply a x y
  refine ⟨g,dx,u,b,?_⟩
  intro r m q s n
  apply l r m q s
  rintro ⟨i,mi,e⟩
  exact n ⟨i,mi,g,e⟩

namespace Toy
def ans (x p : Bool) := p = x
def bit (x : Bool) (_ : Q) := x
def diag (g : Q) (_ : Unit) (q : Q) := q = g
def works (ok : Bool → Q → Prop) (edges : Q → Unit → Q → Prop) (rs : List Q) :=
  good ok ans bit edges 1 Eq rs

theorem apart : ans false ≠ ans true := by
  intro e
  have h : ans true false := Eq.mp (congrFun e false) (show ans false false from rfl)
  change false = true at h
  cases h

-- The same two roots work with either disclosed graph. Without its identity
-- even reading the entire catalogue cannot separate the two worlds.
theorem hidden :
    (∀ g₀ : Bool, works (fun _ g => g = g₀) diag [false,true]) ∧
    (∀ rs : List Bool, ¬works (fun _ _ => True) diag rs) := by
  constructor
  · intro g
    refine ⟨fun y => ans (y (!g)),?_⟩
    rintro x y ⟨h,e,u,_,a⟩
    change h = g at e
    subst h
    have m : (!g) ∈ [false,true] := by cases g <;> decide
    have n : ¬hit diag g u (!g) := by
      rintro ⟨_,_,b⟩
      change (!g) = g at b
      cases g <;> cases b
    exact congrArg ans (a (!g) m (!g) rfl n)
  · rintro rs ⟨d,a⟩
    let y := fun q : Bool => !q
    have same (x : Bool) : live (fun _ _ => True) bit diag 1 Eq rs x y := by
      refine ⟨x,trivial,[()],by decide,?_⟩
      intro _ _ q _ n
      have ne : q ≠ x := fun e => n ⟨(),by simp,e⟩
      cases q <;> cases x <;> first | rfl | exact False.elim (ne rfl)
    exact apart ((a false y (same false)).symm.trans (a true y (same true)))

def cols : List (Fin 3) := [0,1,2]

theorem unionStrict :
    works (fun _ _ => True) diag cols ∧ ¬works (fun _ _ => True) (joined diag) cols := by
  constructor
  · apply (transversal (fun _ _ => True) ans bit diag 1 Eq cols).mpr
    intro t
    have fresh : ∃ q ∈ cols, q ≠ t.g ∧ q ≠ t.h := by
      apply Classical.byContradiction
      intro no
      have sub : cols ⊆ [t.g,t.h] := by
        intro q m
        apply Classical.byContradiction
        intro n
        exact no ⟨q,m,fun e => n (by simp [e]),fun e => n (by simp [e])⟩
      have nd : cols.Nodup := by decide
      exact Nat.not_succ_le_self 2 (nd.length_le_of_subset sub)
    obtain ⟨q,m,b,c⟩ := fresh
    refine ⟨q,m,q,rfl,fun e => t.diff (congrArg ans e),?_,?_⟩
    · rintro ⟨_,_,e⟩
      exact b e
    · rintro ⟨_,_,e⟩
      exact c e
  · rintro ⟨d,a⟩
    have same (x : Bool) :
        live (fun _ _ => True) bit (joined diag) 1 Eq cols x (fun _ => false) := by
      refine ⟨0,trivial,[()],by decide,?_⟩
      intro _ _ q _ n
      exact False.elim (n ⟨(),by simp,q,rfl⟩)
    exact apart ((a false _ (same false)).symm.trans (a true _ (same true)))
end Toy
end Hidden55

#print axioms Hidden55.transversal
#print axioms Hidden55.minimum
#print axioms Hidden55.unionSuffices
#print axioms Hidden55.Toy.apart
#print axioms Hidden55.Toy.hidden
#print axioms Hidden55.Toy.unionStrict
