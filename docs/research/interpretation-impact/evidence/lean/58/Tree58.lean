import Std
namespace Tree58
variable {N F : Type}
structure Rule (N F : Type) where
  head : N
  needs : List N
  marks : List F
  deriving Repr

abbrev Grammar (N F : Type) := List (Rule N F)
inductive Derives (d : Grammar N F) : N → Prop where
  | node (r : Rule N F) (hr : r ∈ d) (children : ∀ a ∈ r.needs, Derives d a) : Derives d r.head

def Closed (d : Grammar N F) (l : List N) :=
  ∀ r ∈ d, (∀ a ∈ r.needs, a ∈ l) → r.head ∈ l

theorem least {d : Grammar N F} {l : List N} (cl : Closed d l) {x : N} (h : Derives d x) :
    x ∈ l := by
  induction h with
  | node r hr _ ih => exact cl r hr ih

variable [DecidableEq N]

def ready (l : List N) (r : Rule N F) := r.needs.all fun x => decide (x ∈ l)
def step (d : Grammar N F) (l : List N) :=
  l ++ ((d.filter (ready l)).map Rule.head).filter (fun x => decide (x ∉ l))

-- Count still unmet potential heads with multiplicity. No linearity assumption.
def left (l : List N) : List N → Nat
  | [] => 0
  | x::xs => (if x ∈ l then 0 else 1) + left l xs

theorem stepIff {x : N} {d : Grammar N F} {l : List N} :
    x ∈ step d l ↔ x ∈ l ∨ ∃ r ∈ d, r.head = x ∧ ∀ a ∈ r.needs, a ∈ l := by
  by_cases h : x ∈ l
  · simp [step,h]
  · simp [step,h,List.mem_map,ready,and_left_comm,and_comm]

theorem smaller {l m : List N} (sub : ∀ x ∈ l, x ∈ m) (ns : List N) :
    left m ns ≤ left l ns ∧ (∀ x ∈ ns, x ∉ l → x ∈ m → left m ns < left l ns) := by
  induction ns with
  | nil => simp [left]
  | cons a t ih =>
    rw [left,left]
    have first : (if a ∈ m then 0 else 1) ≤ (if a ∈ l then 0 else 1) := by
      by_cases h : a ∈ l
      · simp [h,sub a h]
      · by_cases j : a ∈ m <;> simp [h,j]
    refine ⟨Nat.add_le_add first ih.1,?_⟩
    intro x hx xn xm
    rcases List.mem_cons.mp hx with e | e
    · subst x
      simp only [ite_eq_left xm,ite_eq_right xn]
      have := ih.1
      omega
    · exact Nat.add_lt_add_of_le_of_lt first (ih.2 x e xn xm)

def run (d : Grammar N F) : Nat → List N → List N
  | 0,l => l
  | k+1,l => let next := step d l
             if next == l then l else run d k next

theorem fixed {d : Grammar N F} {l : List N} (cl : Closed d l) :
    step d l = l := by
  have none : ((d.filter (ready l)).map Rule.head).filter (fun x => decide (x ∉ l)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨⟨r,rr,e⟩,fresh⟩ := (show (∃ r, r ∈ d.filter (ready l) ∧ r.head = x) ∧ _ from
      ⟨List.mem_map.mp (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)
    obtain ⟨m,q⟩ := List.mem_filter.mp rr
    have mem := cl r m (by simpa [ready] using q)
    exact (of_decide_eq_true fresh) (e ▸ mem)
  rw [step,none,List.append_nil]

theorem runSound (d : Grammar N F) (n : Nat) (l : List N)
    (h : ∀ x ∈ l, Derives d x) : ∀ x ∈ run d n l, Derives d x := by
  induction n generalizing l with
  | zero => exact h
  | succ k ih =>
    simp only [run]
    split
    · exact h
    · apply ih
      intro x m
      rcases stepIff.mp m with old | ⟨r,mr,rfl,good⟩
      · exact h x old
      · exact .node r mr (fun a ha => h a (good a ha))

theorem progress {d : Grammar N F} {l : List N} (nc : ¬ Closed d l) :
    left (step d l) (d.map Rule.head) < left l (d.map Rule.head) := by
  have sub : ∀ x ∈ l, x ∈ step d l := fun x m => stepIff.mpr (.inl m)
  apply Classical.byContradiction
  intro h
  exact nc fun r mr ok => Classical.byContradiction (fun no => h
    ((smaller sub (d.map Rule.head)).2 r.head (List.mem_map.mpr ⟨r,mr,rfl⟩)
      no (stepIff.mpr (.inr ⟨r,mr,rfl,ok⟩))))

theorem runComplete (d : Grammar N F) (n : Nat) (l : List N)
    (bound : left l (d.map Rule.head) ≤ n) : Closed d (run d n l) := by
  induction n generalizing l with
  | zero =>
    apply Classical.byContradiction
    intro bad
    have c := progress (d:=d) (l:=l) bad
    omega
  | succ k ih =>
    simp only [run]
    split
    · rename_i h
      have e := eq_of_beq h
      intro r m ok
      rw [← e]
      exact stepIff.mpr (.inr ⟨r,m,rfl,ok⟩)
    · rename_i h
      have lt := progress (d:=d) (l:=l) fun cl => h (by simp [fixed cl])
      exact ih (step d l) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound))

def productive (d : Grammar N F) := run d d.length []

theorem exactProductive (d : Grammar N F) (x : N) : x ∈ productive d ↔ Derives d x := by
  constructor
  · exact runSound d d.length [] (by simp) x
  · have length : ∀ l : List N, left [] l = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a t h => simp [left,h,Nat.add_comm]
    exact least (runComplete d d.length [] (by simp [length]))
end Tree58
#print axioms Tree58.least
#print axioms Tree58.stepIff
#print axioms Tree58.smaller
#print axioms Tree58.fixed
#print axioms Tree58.runSound
#print axioms Tree58.runComplete
#print axioms Tree58.exactProductive
#print axioms Tree58.progress
