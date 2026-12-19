import Boundary63
import Plan63

/-! The minimum catalogue for the SET of output pairs (readings unlabelled).
Not inferred merely by taking the union of per-reading lower bounds. -/
namespace Spectrum63
open Cards63 Merits63 Essential63 Plan63 Boundary63

def catalogue (s l : Bool) : List Fact :=
  plan s ⟨false,.parallel⟩ .block ++
    (if s then [.defect] else []) ++ (if l then [.through] else [])

theorem contains (s l r g k) (m : Menu l r) (a : k ∈ plan s r g) :
    k ∈ catalogue s l := by
  have q : (plan s r g).all (fun i => (catalogue s l).contains i) = true := by
    clear a
    revert m
    unfold Menu
    rcases r with ⟨u,v⟩
    cases s <;> cases l <;> cases u <;> cases v <;> cases g <;> decide +kernel
  simpa using List.all_eq_true.mp q k a

theorem point {x y : Facts} {s l : Bool} (a : D s x) (b : D s y)
    (h : Agree (catalogue s l) x y) (r) (m : Menu l r) : joint x r = joint y r := by
  have eq (g) := upper s r g x y a b fun k p => h k (contains s l r g k m p)
  exact Prod.ext (eq .configure) (eq .block)

theorem enough (s l) :
    FitsTarget (D s) (fun x => feasible x l) (catalogue s l) := by
  intro x y a b h
  funext z
  apply Bool.eq_iff_iff.mpr
  change feasible x l z = true ↔ feasible y l z = true
  rw [envelope a.1,envelope b.1]
  exact ⟨fun ⟨r,m,p⟩ => ⟨r,m,(point a b h r m).symm.trans p⟩,
    fun ⟨r,m,p⟩ => ⟨r,m,(point a b h r m).trans p⟩⟩

def distinguishes : Fact → Pair
  | .shownDefect => (false,false)
  | .active => (true,false)
  | _ => (true,true)

theorem pivots (s l : Bool) (k) (a : k ∈ catalogue s l) :
    keep s true k = true ∧
    feasible (witness true k false) l (distinguishes k) ≠
    feasible (witness true k true) l (distinguishes k) := by
  revert a
  cases s <;> cases l <;> cases k <;> decide +kernel

theorem need (s l) : ∀ k ∈ catalogue s l, Pivot (D s) (fun x => feasible x l) k := by
  intro k a
  obtain ⟨v,d⟩ := pivots s l k a
  exact ⟨_,_,valid s true k false v,valid s true k true v,alone _ _ _ _,
    fun h => d (congrFun h _)⟩

def costOf (s l : Bool) := (if s then 12 else 13) + (if l then 1 else 0)

theorem count_exact (s l) : (catalogue s l).Nodup ∧ (catalogue s l).length = costOf s l := by
  cases s <;> cases l <;> decide +kernel

theorem tight (s l) (t : List Fact) :
    (FitsTarget (D s) (fun x => feasible x l) t ↔ catalogue s l ⊆ t) ∧
    (FitsTarget (D s) (fun x => feasible x l) t → costOf s l ≤ t.length) := by
  refine ⟨min_iff (enough s l) (need s l) t,?_⟩
  intro a
  rw [← (count_exact s l).2]
  exact cost (count_exact s l).1 (need s l) a

/-- The selected key list suffices for arbitrary fixed restrictions on the
reading set. It need not be minimal for those subfamilies. -/
theorem subfamily (s l : Bool) (M : Scheme → Prop) (sub : ∀ r, M r → Menu l r) :
    FitsTarget (D s) (fun x => May x M) (catalogue s l) := by
  intro x y a b h
  funext z
  exact propext ⟨fun ⟨r,m,p⟩ => ⟨r,m,(point a b h r (sub r m)).symm.trans p⟩,
    fun ⟨r,m,p⟩ => ⟨r,m,(point a b h r (sub r m)).trans p⟩⟩
end Spectrum63
