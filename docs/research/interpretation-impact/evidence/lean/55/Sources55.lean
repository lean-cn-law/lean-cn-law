import Groups48

namespace Sources55
open Groups48
variable {W H Q B I R : Type} (D : W → Prop) (A : W → H → Prop)
  (f : W → Q → B) (dep : I → Q → Prop) (k : Nat) (reads : R → Q → Prop)

def active (rs : List R) (q : Q) := ∃ r ∈ rs, reads r q
def good (rs : List R) := robust D A f (active reads rs) dep k
def least (rs : List R) := good D A f dep k reads rs ∧
  ∀ ts, good D A f dep k reads ts → rs.length ≤ ts.length

structure Test where
  x : W
  y : W
  dx : D x
  dy : D y
  diff : A x ≠ A y
  faults : List I
  bound : faults.length ≤ 2*k

def survives (t : Test (I := I) D A k) (r : R) :=
  ∃ q, reads r q ∧ f t.x q ≠ f t.y q ∧ ¬ hit dep t.faults q

theorem transversal (rs : List R) :
    good D A f dep k reads rs ↔
      ∀ t : Test (I := I) D A k, ∃ r ∈ rs, survives D A f dep k reads t r := by
  unfold good
  rw [correction]
  constructor
  · intro h t
    apply Classical.byContradiction
    intro no
    apply h t.x t.y t.dx t.dy t.diff t.faults t.bound
    rintro q ⟨r,m,a⟩ ne
    exact Classical.byContradiction fun nh => no ⟨r,m,q,a,ne,nh⟩
  · intro h x y dx dy ne xs le cv
    obtain ⟨r,m,q,a,d,n⟩ := h ⟨x,y,dx,dy,ne,xs,le⟩
    exact n (cv q ⟨r,m,a⟩ d)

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
  · rintro ⟨g,l⟩
    refine ⟨(transversal D A f dep k reads rs).mpr g, ?_⟩
    intro ts h
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨t,n⟩ := l ts lt
    obtain ⟨r,m,s⟩ := (transversal D A f dep k reads ts).mp h t
    exact n r m s

theorem impossible (t : Test (I := I) D A k)
    (noneLeft : ∀ r, ¬survives D A f dep k reads t r) (rs : List R) :
    ¬good D A f dep k reads rs := by
  intro g
  obtain ⟨r,_,s⟩ := (transversal D A f dep k reads rs).mp g t
  exact noneLeft r s

/-- On one hard pair, each purchased root has a single point of failure.
Even a list with repeated labels must use more than 2k distinct labels. -/
theorem labelBound (owner : R → I) (x y : W) (dx : D x) (dy : D y) (ne : A x ≠ A y)
    (weak : ∀ r q, reads r q → f x q ≠ f y q → dep (owner r) q)
    (rs : List R) (ok : good D A f dep k reads rs)
    (labels : List I) (allIn : ∀ r ∈ rs, owner r ∈ labels) :
    2*k < labels.length := by
  apply Nat.lt_of_not_ge
  intro le
  apply (correction D A f (active reads rs) dep k).mp ok x y dx dy ne labels le
  rintro q ⟨r,m,a⟩ df
  exact ⟨owner r,allIn r m,weak r q a df⟩

theorem attainable (owner : R → I) (rs : List R)
    (nd : (rs.map owner).Nodup) (size : 2*k < rs.length)
    (strong : ∀ x y, D x → D y → A x ≠ A y → ∀ r ∈ rs,
      ∃ q, reads r q ∧ f x q ≠ f y q ∧ ∀ i, dep i q → i = owner r) :
    good D A f dep k reads rs := by
  apply (correction D A f (active reads rs) dep k).mpr
  intro x y dx dy ne xs le cv
  have sub : rs.map owner ⊆ xs := by
    intro i m
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,a,d,u⟩ := strong x y dx dy ne r mr
    obtain ⟨j,mj,b⟩ := cv q ⟨r,mr,a⟩ d
    exact (u j b) ▸ mj
  have h := nd.length_le_of_subset sub
  rw [List.length_map] at h
  omega

theorem sharp (owner : R → I) (x y : W) (dx : D x) (dy : D y) (ne : A x ≠ A y)
    (weak : ∀ r q, reads r q → f x q ≠ f y q → dep (owner r) q)
    (rs : List R) (nd : (rs.map owner).Nodup) (size : rs.length = 2*k+1)
    (strong : ∀ a b, D a → D b → A a ≠ A b → ∀ r ∈ rs,
      ∃ q, reads r q ∧ f a q ≠ f b q ∧ ∀ i, dep i q → i = owner r) :
    least D A f dep k reads rs := by
  refine ⟨attainable D A f dep k reads owner rs nd (by omega) strong, ?_⟩
  intro ts h
  have bound := labelBound D A f dep k reads owner x y dx dy ne weak ts h
    (ts.map owner) (fun r m => List.mem_map.mpr ⟨r,m,rfl⟩)
  rw [List.length_map] at bound
  omega

end Sources55

#print axioms Sources55.transversal
#print axioms Sources55.minimum
#print axioms Sources55.impossible
#print axioms Sources55.labelBound
#print axioms Sources55.attainable
#print axioms Sources55.sharp
