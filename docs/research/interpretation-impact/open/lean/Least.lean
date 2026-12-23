import Boundary

namespace OpenExt
variable {X : Type}
def Minimal (D : State X → Prop) (s : List X) (v : State X) :=
  D v ∧ inside (fromList s) v ∧
  ∀ u, D u → inside (fromList s) u → inside u v → inside v u
def Required (D : State X → Prop) (n : Nat) (v : State X) :=
  ∃ l : List X, l.length ≤ n ∧ Minimal D l v
def Descent (D : State X → Prop) (rank : State X → Nat) :=
  ∀ v, D v → ∀ u, D u → inside u v → ¬ inside v u → rank u < rank v

theorem minimal_below {D : State X → Prop} {rank : State X → Nat}
    (h : Descent D rank) {w : State X} (hw : D w) {s : List X}
    (hs : inside (fromList s) w) : ∃ v, Minimal D s v ∧ inside v w := by
  suffices all : ∀ n : Nat, ∀ t, D t → inside (fromList s) t → rank t ≤ n →
      ∃ v, Minimal D s v ∧ inside v t from all _ w hw hs (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht st le
    by_cases smaller : ∃ u, D u ∧ inside (fromList s) u ∧ inside u t ∧ ¬ inside t u
    · obtain ⟨u,hu,su,ut,nu⟩ := smaller
      obtain ⟨v,hv,vu⟩ := ih (rank u) (Nat.lt_of_lt_of_le (h t ht u hu ut nu) le)
        u hu su (Nat.le_refl _)
      exact ⟨v,hv,fun i hi => ut i (vu i hi)⟩
    · refine ⟨t,⟨ht,st,?_⟩,fun _ hi => hi⟩
      intro u hu su ut
      exact Classical.byContradiction (fun nu => smaller ⟨u,hu,su,ut,nu⟩)

theorem required_in_every {D : State X → Prop} {n : Nat} {P : State X → Prop}
    (test : Basis D n P) {v : State X} (need : Required D n v) : P v := by
  obtain ⟨s,len,hv,has,minimal⟩ := need
  obtain ⟨u,hu,hit,uv,pu⟩ := test v hv s len has
  have vu := minimal u hu hit uv
  have e : u = v := funext (fun x => propext ⟨uv x,vu x⟩)
  exact e ▸ pu

theorem required_complete {D : State X → Prop} {rank : State X → Nat}
    (h : Descent D rank) (n : Nat) : Basis D n (Required D n) := by
  intro w hw l len sub
  obtain ⟨v,hv,vw⟩ := minimal_below h hw sub
  exact ⟨v,hv.1,hv.2.1,vw,l,len,hv⟩

/-- Unique least sufficient family under inclusion, for these entire classes of
    rulebooks. The underlying representative domain may itself still be infinite. -/
theorem least_tests {D : State X → Prop} {rank : State X → Nat}
    (h : Descent D rank) (d b : Nat) (P : State X → Prop) :
    (∀ S T : Rules X Unit, Width S d → BlockBound T b →
      (Test D S T P → Covers D S T)) ↔ ∀ v, Required D (d+b) v → P v := by
  rw [tests_iff]
  constructor
  · exact fun base _ need => required_in_every base need
  · intro includeAll w hw s len sub
    obtain ⟨v,hv,hit,vw,need⟩ := required_complete h (d+b) w hw s len sub
    exact ⟨v,hv,hit,vw,includeAll v need⟩

/-- A direct use with a fixed pair of rulebooks and structured answers. -/
theorem release {A : Type} {D : State X → Prop} {rank : State X → Nat}
    (h : Descent D rank) {d b : Nat} {S T : Rules X A}
    (src : Width S d) (dst : BlockBound T b) :
    Covers D S T ↔ Test D S T (Required D (d+b)) :=
  catalogue src dst (required_complete h _)

/-- Even when the space is not well-founded, the set of all required tests
    is necessary. It need not itself suffice: every nonempty upper tail
    of the naturals has a smaller tail. -/
def tails (v : State Nat) := ∃ k : Nat, v = fun j => k ≤ j

theorem no_minima : (∀ v, ¬ Required tails 0 v) ∧ ¬ Basis tails 0 (Required tails 0) := by
  have none : ∀ v, ¬ Required tails 0 v := by
    rintro v ⟨s,sz,⟨k,rfl⟩,_,minim⟩
    have e : s = [] := by simpa using sz
    subst s
    have sub := minim (fun j => k+1 ≤ j) ⟨k+1,rfl⟩ (by simp [inside,fromList])
      (fun _ hi => Nat.le_trans (Nat.le_succ _) hi)
    exact (Nat.not_succ_le_self k) (sub k (Nat.le_refl _))
  refine ⟨none,?_⟩
  intro base
  obtain ⟨v,_,_,_,need⟩ := base (fun j => 0 ≤ j) ⟨0,rfl⟩ []
    (Nat.le_refl _) (by simp [inside,fromList])
  exact none v need
end OpenExt
