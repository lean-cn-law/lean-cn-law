import Std
namespace Policy60
-- Alternative readings of a cross-reference. The principal outputs are permissions and
-- one specific obstacle, never a pair of judgments that a duty has been fulfilled.
inductive Reading where
  | lane | both | either
  deriving BEq, DecidableEq, Repr
open Reading
structure Input where
  network : Bool
  sole : Bool
  request : Bool
  notice : Bool
  explain : Bool
  aligned : Bool
  deriving DecidableEq, Repr

abbrev Pair := Bool × Bool
abbrev Vector := Pair × Pair
def permits (x : Input) : Pair :=
  (x.aligned && x.notice,x.aligned && x.request && x.explain)
def route (x : Input) := x.network && x.sole
def gate (r : Reading) (n e : Bool) : Pair :=
  match r with
  | lane => (n,e)
  | both => (n && e,n && e)
  | either => (n || e,n || e)
def obstacle (b : Bool) (p : Pair) : Pair := (b && !p.1,b && !p.2)
def out (b n e : Bool) (r : Reading) : Vector :=
  ((n,e),obstacle b (gate r n e))
def eval (x : Input) := out (route x) (permits x).1 (permits x).2
def pivot (x : Input) := route x = true ∧ (permits x).1 ≠ (permits x).2

theorem same (b n e : Bool) (r s : Reading) : out b n e r = out b n e s ↔
    r = s ∨ ¬ (b = true ∧ n ≠ e) := by
  cases b <;> cases n <;> cases e <;> cases r <;> cases s <;> decide

theorem separates (x : Input) (r s : Reading) :
    eval x r ≠ eval x s ↔ r ≠ s ∧ pivot x := by
  have h : eval x r = eval x s ↔ r = s ∨ ¬pivot x := same _ _ _ _ _
  rw [ne_eq,h]
  exact ⟨fun z => ⟨fun e => z (Or.inl e),Classical.byContradiction (fun q => z (Or.inr q))⟩,
    fun ⟨u,v⟩ p => p.elim u (fun k => k v)⟩

theorem actualPivot (x : Input) :
    pivot x ↔ x.network = true ∧ x.sole = true ∧ x.aligned = true ∧
      x.notice ≠ (x.request && x.explain) := by
  cases x with
  | mk net sole req n e a =>
    cases a <;> simp [pivot,route,permits,and_assoc]

def tests (feasible : Input → Prop) (xs : List Input) :=
  (∀ x ∈ xs, feasible x) ∧ ∀ r s, (∀ x ∈ xs, eval x r = eval x s) → r = s
theorem completeTests (feasible : Input → Prop) (xs : List Input) :
    tests feasible xs ↔ (∀ x ∈ xs, feasible x) ∧ ∃ x ∈ xs, pivot x := by
  constructor
  · intro h
    refine ⟨h.1,Classical.byContradiction (fun bad => ?_)⟩
    have e := h.2 lane both (fun x mem => (same _ _ _ _ _).mpr (Or.inr (fun p => bad ⟨x,mem,p⟩)))
    cases e
  · rintro ⟨m,x,h,p⟩
    exact ⟨m,fun r s hs => ((same _ _ _ _ _).mp (hs x h)).resolve_right (fun k => k p)⟩

theorem oneOrImpossible (feasible : Input → Prop) :
    ((∃ x, tests feasible [x]) ∧ (∀ xs, tests feasible xs → 1 ≤ xs.length)) ∨
    ((∀ xs, ¬tests feasible xs) ∧ ∀ x, feasible x → ∀ r s, eval x r = eval x s) := by
  by_cases h : ∃ x, feasible x ∧ pivot x
  · obtain ⟨x,f,p⟩ := h
    refine Or.inl ⟨⟨x,(completeTests _ _).mpr ⟨by simpa using f, x,by simp,p⟩⟩,?_⟩
    intro xs w
    obtain ⟨_,u,k,_⟩ := (completeTests _ _).mp w
    exact List.length_pos_of_mem k
  · right
    constructor
    · intro xs w
      obtain ⟨m,x,k,p⟩ := (completeTests _ _).mp w
      exact h ⟨x,m x k,p⟩
    · exact fun x f r s => (same _ _ _ _ _).mpr (Or.inr (fun p => h ⟨x,f,p⟩))

-- Restricted hypotheses can be observationally identical on a coarse target.
theorem equalUnordered (b n e : Bool) :
    (out b n e lane).2.1 = (out b n e both).2.1 ∨
    (out b n e lane).2.1 = (out b n e either).2.1 := by
  cases b <;> cases n <;> cases e <;> decide

def positive : Input := ⟨true,true,true,true,false,true⟩
def reverse : Input := ⟨true,true,true,false,true,true⟩
def onlyNotice (x : Input) (r : Reading) := (eval x r).2.1
theorem oneBitInsufficient (x : Input) : ∃ r s, r ≠ s ∧ onlyNotice x r = onlyNotice x s := by
  rcases equalUnordered (route x) (permits x).1 (permits x).2 with h|h
  · exact ⟨lane,both,by decide,h⟩
  · exact ⟨lane,either,by decide,h⟩
theorem twoNoticeSuffice (r s : Reading) (p : onlyNotice positive r = onlyNotice positive s)
    (q : onlyNotice reverse r = onlyNotice reverse s) : r = s := by
  cases r <;> cases s <;> first | rfl | contradiction | (exfalso; revert p q; decide)

-- Failure to establish this obstacle cannot entail a positive fact-finding.
def consistent (permitted denied found : Bool) :=
  (found = true → permitted = true) ∧ (denied = true → found = false)
theorem noConverse :
    consistent true false false ∧ consistent true false true := by simp [consistent]
theorem historyIndependent (x : Input) (r s : Reading) : (eval x r).1 = (eval x s).1 := rfl
end Policy60

#print axioms Policy60.same
#print axioms Policy60.separates
#print axioms Policy60.actualPivot
#print axioms Policy60.completeTests
#print axioms Policy60.oneOrImpossible
#print axioms Policy60.equalUnordered
#print axioms Policy60.oneBitInsufficient
#print axioms Policy60.twoNoticeSuffice
#print axioms Policy60.noConverse
#print axioms Policy60.historyIndependent
