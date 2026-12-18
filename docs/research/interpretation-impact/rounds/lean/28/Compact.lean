namespace Compact30
abbrev Stream := Nat → Bool
abbrev Test := Nat → Stream → Prop
def matchTo (n : Nat) (x y : Stream) := ∀ i, i < n → x i = y i
def nested (P : Test) := ∀ i j, i ≤ j → ∀ x, P j x → P i x
def closed (P : Test) := ∀ i x, ¬ P i x → ∃ n, ∀ y, matchTo n x y → ¬P i y
def live (P : Test) (n : Nat) (x : Stream) := ∀ i, ∃ y, matchTo n x y ∧ P i y
def set (x : Stream) (n : Nat) (b : Bool) : Stream := fun i => if i = n then b else x i

theorem extend (P : Test) (inc : nested P) (n : Nat) (x : Stream) (ok : live P n x) :
    live P (n+1) (set x n false) ∨ live P (n+1) (set x n true) := by
  by_cases a : live P (n+1) (set x n false)
  · exact .inl a
  right
  obtain ⟨i,hi⟩ := Classical.not_forall.mp a
  intro j
  obtain ⟨y,e,g⟩ := ok (max i j)
  have extendAt : matchTo (n+1) (set x n (y n)) y := by
    intro k h
    by_cases v : k = n
    · simp [set,v]
    · simp [set,v,e k (by omega)]
  cases t : y n with
  | false =>
    rw [t] at extendAt
    exact (hi ⟨y,extendAt,inc i _ (Nat.le_max_left _ _) _ g⟩).elim
  | true =>
    rw [t] at extendAt
    exact ⟨y,extendAt,inc j _ (Nat.le_max_right _ _) _ g⟩

noncomputable def pick (P : Test) (n : Nat) (x : Stream) : Bool := by
  classical
  exact if live P (n+1) (set x n false) then false else true
noncomputable def grow (P : Test) : Nat → Stream
  | 0 => fun _ => false
  | n+1 => set (grow P n) n (pick P n (grow P n))
noncomputable def branch (P : Test) : Stream := fun i => grow P (i+1) i

theorem prefixLive (P : Test) (inc : nested P) (ok : ∀ i, ∃ x, P i x)
    (n : Nat) : live P n (grow P n) := by
  induction n with
  | zero =>
    intro i
    obtain ⟨x,h⟩ := ok i
    exact ⟨x,fun j l => (Nat.not_lt_zero j l).elim,h⟩
  | succ n ih =>
    have h := extend P inc n _ ih
    rw [grow,pick]
    split
    · assumption
    · exact h.resolve_left (by assumption)

theorem coherent (P : Test) (n : Nat) : matchTo n (branch P) (grow P n) := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    by_cases a : i = n
    · subst i; rfl
    · rw [grow]
      simp only [set,ite_eq_right a]
      exact ih i (by omega)

theorem compact (P : Test) (inc : nested P) (cls : closed P) :
    (∀ i, ∃ x, P i x) ↔ ∃ x, ∀ i, P i x := by
  constructor
  · intro ok
    refine ⟨branch P,?_⟩
    intro i
    apply Classical.byContradiction
    intro h
    obtain ⟨n,k⟩ := cls i (branch P) h
    obtain ⟨y,e,w⟩ := prefixLive P inc ok n i
    exact k y (fun j t => (coherent P n j t).trans (e j t)) w
  · rintro ⟨x,h⟩ i
    exact ⟨x,h i⟩

theorem finiteRefutation (P : Test) (inc : nested P) (cls : closed P)
    (none : ¬∃ x, ∀ i, P i x) : ∃ n, ∀ x, ¬P n x := by
  obtain ⟨n,h⟩ := Classical.not_forall.mp (fun k => none ((compact P inc cls).mp k))
  exact ⟨n,fun x p => h ⟨x,p⟩⟩

def escape (n : Nat) (x : Stream) :=
  (∀ i, i < n → x i = false) ∧ ∃ i, x i = true

theorem withoutClosure : nested escape ∧ (∀ n, ∃ x, escape n x) ∧ ¬∃ x, ∀ n, escape n x := by
  refine ⟨fun i j l _ h => ⟨fun k p => h.1 k (Nat.lt_of_lt_of_le p l),h.2⟩,?_,?_⟩
  · intro n
    exact ⟨fun i => decide (i = n), fun i h => by simp [Nat.ne_of_lt h], n, by simp⟩
  · rintro ⟨x,h⟩
    obtain ⟨i,p⟩ := (h 0).2
    exact Bool.noConfusion (p.symm.trans ((h (i+1)).1 i (by omega)))
end Compact30

#print axioms Compact30.extend
#print axioms Compact30.prefixLive
#print axioms Compact30.coherent
#print axioms Compact30.compact
#print axioms Compact30.finiteRefutation
#print axioms Compact30.withoutClosure
