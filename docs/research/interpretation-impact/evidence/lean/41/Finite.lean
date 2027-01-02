import Three
import Order
namespace Pool41
variable {X P : Type}

theorem obstruction (r : P → X → Prop) (ps : List P)
    (miss : ∀ p ∈ ps, ∃ x, ¬r p x) :
    ∃ xs : List X, xs.length ≤ ps.length ∧ ∀ p ∈ ps, ∃ x ∈ xs, ¬r p x := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,n⟩ := miss p List.mem_cons_self
    obtain ⟨xs,k,tail⟩ := ih (fun q h => miss q (List.mem_cons_of_mem _ h))
    refine ⟨x::xs,Nat.succ_le_succ k,?_⟩
    intro q a
    rcases List.mem_cons.mp a with e|h
    · exact ⟨x,List.mem_cons_self,e.symm ▸ n⟩
    · obtain ⟨z,m,b⟩ := tail q h
      exact ⟨z,List.mem_cons_of_mem _ m,b⟩

/-- Only behavioural domination is needed, not a finite population of candidates. -/
theorem finiteIndex (r : P → X → Prop) (ps : List P)
    (dom : ∀ p, ∃ q ∈ ps, ∀ x, r p x → r q x) :
    (∃ p, ∀ x, r p x) ↔
      ∀ xs : List X, xs.length ≤ ps.length → ∃ p, ∀ x ∈ xs, r p x := by
  constructor
  · rintro ⟨p,h⟩ _ _
    exact ⟨p,fun x _ => h x⟩
  · intro test
    apply Classical.byContradiction
    intro no
    have miss : ∀ p ∈ ps, ∃ x, ¬r p x := by
      intro p _
      exact Classical.not_forall.mp (fun h => no ⟨p,h⟩)
    obtain ⟨xs,k,h⟩ := obstruction r ps miss
    obtain ⟨p,a⟩ := test xs k
    obtain ⟨q,m,u⟩ := dom p
    obtain ⟨x,e,n⟩ := h q m
    exact n (u x (a x e))

theorem dominatedCompact (r : P → X → Prop) (ps : List P)
    (dom : ∀ p, ∃ q ∈ ps, ∀ x, r p x → r q x) :
    R41B.FailureCompact r := by
  intro no
  obtain ⟨xs,_,fail⟩ := obstruction r ps fun p _ => no p
  refine ⟨xs,?_⟩
  intro p
  obtain ⟨q,m,u⟩ := dom p
  obtain ⟨x,e,n⟩ := fail q m
  exact ⟨x,e,fun h => n (u x h)⟩

theorem finiteEscape (ps : List Nat) : ∃ w, ∀ c ∈ ps, ¬w ≤ c := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,m⟩ := ih
    refine ⟨x+p+1,?_⟩
    intro c h
    rcases List.mem_cons.mp h with e|a
    · omega
    · have t := m c a
      omega

/-- If all allowed configurations collectively cover every atom, one configuration
    may still fail. Two answers require incompatible choices. -/
theorem mismatch :
    (∀ x : Bool, ∃ p : Bool, p = x) ∧ ¬(∃ p : Bool, ∀ x : Bool, p = x) := by
  exact ⟨fun x => ⟨x,rfl⟩,fun ⟨_,h⟩ => Bool.false_ne_true ((h false).symm.trans (h true))⟩

open Order41
/-- Upper cut points, not necessarily maximum elements of the infinite universe. -/
theorem finiteFrame (f : Frame X) (r : X → Prop) (qs : List X)
    (exhaust : ∀ x, hole f r x → x ∈ qs) :
    ∀ x, hole f r x → ∃ y, top f r y ∧ f.le x y := by
  classical
  let row := fun x => qs.filter fun z => decide (f.le x z)
  refine ranked f r (fun x => (row x).length) ?_
  intro x y dx dy e n
  have eq : row y = (row x).filter (fun z => decide (f.le y z)) := by
    unfold row
    rw [List.filter_filter]
    congr 1
    funext z
    by_cases h : f.le y z
    · simp [h,f.trans e h]
    · simp [h]
  rw [eq,List.length_filter_lt_length_iff_exists]
  exact ⟨x,List.mem_filter.mpr ⟨exhaust _ dx,decide_eq_true (f.refl x)⟩,by simp [n]⟩

theorem finiteCriterion (f : Frame X) (r : X → Prop) (qs : List X)
    (exhaust : ∀ x, hole f r x → x ∈ qs) (q : X → Prop) :
    decides f r q ↔ ¬good r f.low ∨
      ∀ y, top f r y → ∃ z, q z ∧ f.le y z ∧ f.le z y := by
  rw [Order41.exact,topIff f r q (finiteFrame f r qs exhaust)]
end Pool41

#print axioms Pool41.obstruction
#print axioms Pool41.finiteIndex
#print axioms Pool41.dominatedCompact
#print axioms Pool41.finiteEscape
#print axioms Pool41.mismatch
#print axioms Pool41.finiteFrame
#print axioms Pool41.finiteCriterion
