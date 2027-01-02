import Scope637

namespace Joint637.Scope
open S7
variable {E : Type} (a b z : System E) (u v : Pick E)

def sub (lo hi : Pick E) := ∀ i, lo i → hi i
def rowsIn (p q : System E) := ∀ r, p.row r → q.row r

theorem shrink (h : sub u v) (g : good a b z v) : good a b z u :=
  fun p m t => g p (fun i j => h i (m i j)) t

/-- All inventories between two bounds are allowed, including both endpoints.
    The larger least test is sufficient on the interval. Its minimum is the
    robust minimum. The smaller test works throughout iff their semantic rows
    coincide. Physical duplicates and order are irrelevant. -/
theorem robust (lo hi : System E) (h : sub u v)
    (p : least a b lo u) (q : least a b hi v) :
    rowsIn lo hi ∧
    ((∀ w, sub u w → sub w v → good a b lo w) ↔ lo = hi) ∧
    (∀ w, sub u w → sub w v → good a b hi w) ∧
    ∀ c : System E, rowsIn c b → (∀ w, sub u w → sub w v → good a b c w) → rowsIn hi c := by
  have inc : rowsIn lo hi := p.2.2 hi q.1 (shrink a b hi u v h q.2.1)
  have works := fun w (_ : sub u w) (t : sub w v) => shrink a b hi w v t q.2.1
  refine ⟨inc,⟨?_,fun e => e.symm ▸ works⟩,works,
    fun c k d => q.2.2 c k (d v h (fun _ x => x))⟩
  intro x
  have dec : rowsIn hi lo := q.2.2 lo p.1 (x v h (fun _ y => y))
  have eq : lo.row = hi.row := funext fun r => propext ⟨inc r,dec r⟩
  exact congrArg System.mk eq

/-- An old row implies the new row after restriction iff every name
    of that old row outside this new row can be excluded. -/
theorem explains (retired : Pick E) (r : Pick E) :
    (project a (fun i => ¬retired i)).inherited r ↔
      ∃ q, a.row q ∧ ∀ i, q i → ¬r i → retired i := by
  constructor
  · rintro ⟨_,⟨q,h,rfl⟩,d⟩
    exact ⟨q,h,fun i x n => Classical.byContradiction fun m => n (d i ⟨x,m⟩)⟩
  · rintro ⟨q,h,d⟩
    exact ⟨_,⟨q,h,rfl⟩,fun i x => Classical.byContradiction fun n => x.2 (d i x.1 n)⟩

def certificate (retired : Pick E) :=
  ∀ r, b.row r → ¬z.inherited r → ∃ q, a.row q ∧ ∀ i, q i → ¬r i → retired i

/-- Complete criterion for skipping checks, given only exclusions of
    named evidence. No finite catalogue and no downward chain condition.
    The rows, semantics and common identifier universe must already be sound. -/
theorem certificate_iff (retired : Pick E) (part : rowsIn z b)
    (fit : inside b (fun i => ¬retired i)) :
    good a b z (fun i => ¬retired i) ↔ certificate a b z retired := by
  rw [restrictScope a b z _ part fit,System.residual]
  constructor
  · intro cov r h n
    apply (explains a retired r).mp
    exact Classical.byContradiction fun no => n (cov r ⟨h,no⟩)
  · intro cert r e
    exact Classical.byContradiction fun n =>
      e.2 ((explains a retired r).mpr (cert r e.1 n))

/-- If the retirement justification fails, the whole complement of the
    unsupported row, clipped by proved exclusions, is an explicit old pass
    accepted by the shortcut and rejected by the new system. -/
theorem expose (retired : Pick E) (r : Pick E) (new : b.row r)
    (notChecked : ¬z.inherited r)
    (missing : ¬ ∃ q, a.row q ∧ ∀ i, q i → ¬r i → retired i)
    (part : rowsIn z b) (fit : inside b (fun i => ¬retired i)) :
    let p := fun i => ¬r i ∧ ¬retired i
    a.safe p ∧ z.safe p ∧ ¬b.safe p := by
  have no := fun h => missing ((explains a retired r).mp h)
  have x := b.fresh (project a (fun i => ¬retired i)) r ⟨new,no⟩
  have y := b.fresh z r ⟨new,notChecked⟩
  refine ⟨(exchange a _ _).mp x.1,?_,fun v => x.2 (b.mono _ (fun _ e => e.1) v)⟩
  intro q h
  obtain ⟨i,p,k⟩ := y.1 q h
  exact ⟨i,⟨p,fit _ (part _ h) i k⟩,k⟩

/-- An unchecked old pass that fails the full target is a challenge.
    Each such pass must contain at least one independently excluded name. -/
def gap : Need (Pick E) E :=
  ⟨fun p => a.safe p ∧ z.safe p ∧ ¬b.safe p,fun p i => p i⟩

theorem hit_iff (retired : Pick E) (part : rowsIn z b) :
    (gap a b z).covers retired ↔ good a b z (fun i => ¬retired i) := by
  constructor
  · intro h p named passed
    refine ⟨fun t => Classical.byContradiction fun no => ?_,fun g q j => g q (part q j)⟩
    obtain ⟨i,dead,mem⟩ := h p ⟨passed,t,no⟩
    exact named i mem dead
  · intro g p v
    exact Classical.byContradiction fun m =>
      v.2.2 ((g p (fun i h k => m ⟨i,k,h⟩) v.1).mp v.2.1)

/-- The price of proving exclusions is distinct from the number of skipped
    probes. Every cheaper admissible competitor needs a concrete counterplan. -/
theorem fee_iff (allow : Pick E → Prop) (price : Pick E → Nat) (retired : Pick E)
    (part : rowsIn z b) (fit : inside b (fun i => ¬retired i)) :
    (gap a b z).optimal allow price retired ↔
      allow retired ∧ certificate a b z retired ∧
      ∀ t, allow t → price t < price retired → ∃ p, (gap a b z).missed t p := by
  rw [Need.optimal_iff,hit_iff _ _ _ _ part,certificate_iff _ _ _ _ part fit]

end Joint637.Scope
