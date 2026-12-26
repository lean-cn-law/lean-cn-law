namespace Edge24
open Trace24 Gen24 PR23 Review24
def a : Obs := (false,1)
def b : Obs := (true,1)
def c : Obs := (true,2)
def six : List Step := [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
def five : List Step := [(1,1),(1,3),(2,1),(2,2),(2,3)]
def four : List Step := [(1,2),(2,1),(2,2),(2,3)]
def differs (p q : Step) (x : Obs) : Bool := decide (trace p x ≠ trace q x)
def cover (x y z : Bool) (p q : Step) :=
  (x || !differs p q a) && (y || !differs p q b) && (z || !differs p q c)
def test (l r : List Step) (x y z : Bool) :=
  l.all (fun p => r.any (cover x y z p))

theorem rep (p q : Step) (hp : p ∈ six) (hq : q ∈ six)
    (R : Obs → Prop) (x y z : Bool) (u : x = true ↔ R a)
    (v : y = true ↔ R b) (w : z = true ↔ R c) :
    cover x y z p q = true ↔ agrees (fun i => target i ∧ ¬ R i) (trace p) (trace q) := by
  simp only [cover,differs,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,u,v,w]
  constructor
  · intro h
    rintro ⟨e,n⟩ ⟨pn,r⟩
    change 0 < n at pn
    have bd : ∀ t ∈ six, t.1 ≤ 2 ∧ t.2 ≤ 3 := by
      intro t ht
      simp only [six,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨p1,p2⟩ := bd p hp
    obtain ⟨q1,q2⟩ := bd q hq
    cases e with
    | false =>
      by_cases k : n = 1
      · subst n
        exact Classical.byContradiction (h.1.1.resolve_left r)
      · simp [trace,answer,show p.1 ≤ n by omega,show q.1 ≤ n by omega]
    | true =>
      by_cases k : n = 1
      · subst n
        exact Classical.byContradiction (h.1.2.resolve_left r)
      by_cases m : n = 2
      · subst n
        exact Classical.byContradiction (h.2.resolve_left r)
      · simp [trace,answer,show p.2 ≤ n by omega,show q.2 ≤ n by omega]
  · intro h
    have either : ∀ i, target i → R i ∨ ¬ trace p i ≠ trace q i := by
      intro i k
      by_cases m : R i
      · exact .inl m
      · exact .inr (fun ne => ne (h i ⟨k,m⟩))
    exact ⟨⟨either a (Nat.succ_pos 0),either b (Nat.succ_pos 0)⟩,either c (Nat.succ_pos 1)⟩

theorem reflects (l r : List Step) (hl : l ⊆ six) (hr : r ⊆ six)
    (R : Obs → Prop) (x y z : Bool) (u : x = true ↔ R a)
    (v : y = true ↔ R b) (w : z = true ↔ R c) :
    test l r x y z = true ↔ incl (fun i => target i ∧ ¬ R i) (l.map trace) (r.map trace) := by
  simp only [test,List.all_eq_true,List.any_eq_true]
  constructor
  · intro h t ht
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨q,qm,ok⟩ := h p pm
    exact ⟨trace q,List.mem_map.mpr ⟨q,qm,rfl⟩,(rep p q (hl pm) (hr qm) R x y z u v w).mp ok⟩
  · intro h p pm
    obtain ⟨t,tm,ok⟩ := h _ (List.mem_map.mpr ⟨p,pm,rfl⟩)
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp tm
    exact ⟨q,qm,(rep p q (hl pm) (hr qm) R x y z u v w).mpr ok⟩

theorem shape (R : Obs → Prop) :
    (safe target (six.map trace) (five.map trace) R ↔ R a ∨ R b ∨ R c) ∧
    (safe target (six.map trace) (four.map trace) R ↔ R a ∨ (R b ∧ R c)) := by
  classical
  have v5 : five ⊆ six := by decide
  have v4 : four ⊆ six := by decide
  have v6 : six ⊆ six := fun _ h => h
  have via : ∀ l r, l ⊆ six → r ⊆ six →
      (incl (fun i => target i ∧ ¬ R i) (l.map trace) (r.map trace) ↔
       test l r (decide (R a)) (decide (R b)) (decide (R c)) = true) :=
    fun l r i j => (reflects l r i j R _ _ _ (by simp)
      (by simp) (by simp)).symm
  have truth : ∀ x y z : Bool,
      ((test six five x y z = true ∧ test five six x y z = true) ↔ x = true ∨ y = true ∨ z = true) ∧
      ((test six four x y z = true ∧ test four six x y z = true) ↔ x = true ∨ (y = true ∧ z = true)) := by
    decide
  unfold safe same
  rw [via six five v6 v5,via five six v5 v6,via six four v6 v4,via four six v4 v6]
  simpa only [decide_eq_true_eq] using truth (decide (R a)) (decide (R b)) (decide (R c))
end Edge24

#print axioms Edge24.rep
#print axioms Edge24.reflects
#print axioms Edge24.shape
