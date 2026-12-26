namespace Limit33
open Compact30 Atom28 Formula30
def Excluded (D : Stream → Prop) (n : Nat) (x : Stream) :=
  ¬∃ y, D y ∧ matchTo n x y
def Closed (D : Stream → Prop) :=
  ∀ x, (∀ n, ∃ y, D y ∧ matchTo n x y) → D x
def Window (D : Stream → Prop) (n : Nat) :=
  ∀ x y, matchTo n x y → D x → D y
def Captures (D : Stream → Prop) (xs : List (Nat × Stream)) :=
  ∀ x, ¬ D x ↔ ∃ z ∈ xs, matchTo z.1 z.2 x
theorem finiteReason (D : Stream → Prop) :
    Closed D ↔ ∀ x, ¬D x ↔ ∃ n, Excluded D n x := by
  constructor
  · intro h x
    constructor
    · intro a
      apply Classical.byContradiction
      intro b
      exact a (h x fun n => Classical.byContradiction fun c => b ⟨n,c⟩)
    · rintro ⟨n,b⟩ hx
      exact b ⟨x,hx,fun _ _ => rfl⟩
  · intro h x a
    apply Classical.byContradiction
    intro b
    obtain ⟨n,k⟩ := (h x).mp b
    exact k (a n)
def reps : Nat → List Stream
  | 0 => [fun _ => false]
  | n+1 => (reps n).flatMap fun x => [Compact30.set x n false,Compact30.set x n true]
theorem represent (n : Nat) (x : Stream) : ∃ y ∈ reps n, matchTo n y x := by
  induction n with
  | zero => exact ⟨fun _ => false,by simp [reps],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨y,h,m⟩ := ih
    refine ⟨Compact30.set y n (x n),List.mem_flatMap.mpr ⟨y,h,?_⟩,?_⟩
    · cases x n <;> simp
    · intro i p
      by_cases e : i = n
      · simp [Compact30.set,e]
      · simp [Compact30.set,e,m i (by omega)]
def code (n : Nat) (test : Stream → Bool) : List (Nat × Stream) :=
  ((reps n).filter fun z => !(test z)).map fun z => (n,z)
theorem codes (D : Stream → Prop) (n : Nat) (w : Window D n)
    (test : Stream → Bool) (ok : ∀ x, test x = true ↔ D x) :
    Captures D (code n test) := by
  intro x
  constructor
  · intro b
    obtain ⟨y,m,h⟩ := represent n x
    have no : test y ≠ true := fun a => b (w y x h ((ok y).mp a))
    exact ⟨(n,y),List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨m,by simp [no]⟩,rfl⟩,h⟩
  · rintro ⟨z,m,h⟩ d
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    have yes := (ok y).mpr (w x y (fun i p => (h i p).symm) d)
    have no := (List.mem_filter.mp a).2
    simp [yes] at no
theorem bounded (xs : List (Nat × Stream)) : ∃ n, ∀ z ∈ xs, z.1 ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons z zs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max z.1 n,?_⟩
    intro a m
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h a e) (Nat.le_max_right _ _)
theorem catalogue (D : Stream → Prop) :
    (∃ xs, Captures D xs) ↔ ∃ n, Window D n := by
  classical
  constructor
  · rintro ⟨xs,a⟩
    obtain ⟨n,h⟩ := bounded xs
    refine ⟨n,?_⟩
    intro x y m d
    apply Classical.byContradiction
    intro b
    obtain ⟨z,k,e⟩ := (a y).mp b
    exact (a x).mpr ⟨z,k,fun i p => (e i p).trans (m i (Nat.lt_of_lt_of_le p (h z k))).symm⟩ d
  · rintro ⟨n,w⟩
    exact ⟨_,codes D n w (fun x => decide (D x)) (by simp)⟩
def zeros (x : Stream) := ∀ i, x i = false
def spike (n : Nat) : Stream := fun i => decide (i = n)
theorem everyErrorVisible : Closed zeros := by
  intro x h i
  obtain ⟨y,d,m⟩ := h (i+1)
  exact (m i (Nat.lt_succ_self _)).trans (d i)
theorem noFiniteTable : ¬∃ xs, Captures zeros xs := by
  intro a
  obtain ⟨n,w⟩ := (catalogue zeros).mp a
  have wrong := w (fun _ => false) (spike n)
    (fun i hi => by simp [spike,Nat.ne_of_lt hi]) (fun _ => rfl) n
  simp [spike] at wrong
theorem openGap : ¬Closed (fun x => ¬zeros x) := by
  intro h
  have wrong := h (fun _ => false) (fun n =>
    ⟨spike n,fun a => by have k := a n; simp [spike] at k,
      fun i hi => by simp [spike,Nat.ne_of_lt hi]⟩)
  exact wrong fun _ => rfl
def obeys (r : Nat → F) (x : Stream) := ∀ i, eval x (r i) = true
theorem publicRulesClosed (r : Nat → F) : Closed (obeys r) := by
  intro x ok i
  obtain ⟨n,h⟩ := finiteView (r i)
  obtain ⟨y,a,m⟩ := ok n
  exact (h x y m).trans (a i)
theorem rulePrefix (r : Nat → F) (q : F) (b : Bool) :
    (¬∃ x, eval x q = b ∧ obeys r x) ↔ ∃ n, ¬∃ x, prior r q b n x := by
  constructor
  · intro h
    exact Classical.not_forall.mp (fun a => h ((legal r q b).mp a))
  · rintro ⟨n,k⟩ v
    exact k ((legal r q b).mpr v n)
def Transfers (A B : Stream → Prop) :=
  ∀ n x, Excluded A n x → Excluded B n x
theorem reuse (A B : Stream → Prop) : Transfers A B ↔
    ∀ x, B x → ∀ n, ∃ y, A y ∧ matchTo n x y := by
  constructor
  · intro t x b n
    exact Classical.byContradiction fun h => t n x h ⟨x,b,fun _ _ => rfl⟩
  · rintro f n x a ⟨y,b,m⟩
    obtain ⟨z,d,p⟩ := f y b n
    exact a ⟨z,d,fun i k => (m i k).trans (p i k)⟩
theorem reuseClosed (A B : Stream → Prop) (c : Closed A) :
    Transfers A B ↔ ∀ x, B x → A x :=
  (reuse A B).trans ⟨fun h x b => c x (h x b),
    fun h x b _ => ⟨x,h x b,fun _ _ => rfl⟩⟩
theorem sameFiniteNewWorld : Transfers (fun x => ¬zeros x) (fun _ => True) ∧
    ¬ (∀ x : Stream, True → ¬zeros x) := by
  constructor
  · apply (reuse _ _).mpr
    intro x _ n
    exact ⟨Compact30.set x n true,fun a => by have k := a n; simp [Compact30.set] at k,
      fun i p => by simp [Compact30.set,Nat.ne_of_lt p]⟩
  · exact fun a => a (fun _ => false) trivial (fun _ => rfl)
end Limit33

#print axioms Limit33.finiteReason
#print axioms Limit33.represent
#print axioms Limit33.codes
#print axioms Limit33.bounded
#print axioms Limit33.catalogue
#print axioms Limit33.everyErrorVisible
#print axioms Limit33.noFiniteTable
#print axioms Limit33.openGap
#print axioms Limit33.publicRulesClosed
#print axioms Limit33.rulePrefix
#print axioms Limit33.reuse
#print axioms Limit33.reuseClosed
#print axioms Limit33.sameFiniteNewWorld
