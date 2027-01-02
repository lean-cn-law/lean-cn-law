import Checklist
import Construct

namespace S4Core
open Adaptive Pool52 S4Menu S4Tree
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (y : A)
variable [DecidableEq R] [DecidableEq A]

inductive Report (Q R A : Type) where
  | empty
  | collision
  | ready (fixed : List Q) (worst : Nat) (tree : Tree Q R A)

def report (xs : List W) : Report Q R A :=
  if xs.isEmpty then .empty else
  match select read out price menu xs (fun _ => true), plan read out price menu y xs with
  | some s, some (n,t) => .ready s n t
  | _, _ => .collision

-- The two independently generated schemes have identical feasibility.
theorem agree (xs : List W) :
    select read out price menu xs (fun _ => true) = none ↔
      plan read out price menu y xs = none :=
  (select_none ..).trans (impossible ..).symm

theorem empty_iff (xs : List W) : report read out price menu y xs = .empty ↔ xs = [] := by
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x t =>
    simp only [report,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    split <;> simp

theorem collision_iff (xs : List W) :
    report read out price menu y xs = .collision ↔
      ∃ x ∈ xs, ∃ z ∈ xs, out x ≠ out z ∧ sameOn read menu x z := by
  have E : S4Menu.failure read out xs (fun _ => true) menu ↔
      ∃ x ∈ xs, ∃ z ∈ xs, out x ≠ out z ∧ sameOn read menu x z := by
    simp [S4Menu.failure]
  rw [← E,← impossible read out price menu y xs]
  cases xs with
  | nil =>
    simp only [impossible,S4Menu.failure,report,List.isEmpty_nil,↓reduceIte]
    simp
  | cons x t =>
    have f := agree read out price menu y (x::t)
    simp only [report,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    cases a : select read out price menu (x::t) (fun _ => true) <;>
      cases b : plan read out price menu y (x::t) <;> simp_all

theorem ready_iff (xs : List W) :
    (∃ s n t, report read out price menu y xs = .ready s n t) ↔
      xs ≠ [] ∧ batch read out xs menu := by
  have e := empty_iff read out price menu y xs
  have c := collision_iff read out price menu y xs
  have n : ¬ batch read out xs menu ↔
      ∃ x ∈ xs, ∃ z ∈ xs, out x ≠ out z ∧ sameOn read menu x z := by
    simp only [batch,failed,S4Menu.failure,true_and]
  rw [← n] at c
  clear n
  cases h : report read out price menu y xs <;> simp_all

-- No assumption that the largest point certificate can be found before
-- seeing the actual world. No charging a multi-slot document per slot.
theorem unified (xs : List W) (s : List Q) (n : Nat) (t : Tree Q R A)
    (h : report read out price menu y xs = .ready s n t) :
    xs ≠ [] ∧ costed read out price menu xs (fun _ => true) s ∧
    good read out price menu xs n t ∧
    (∀ j, wins read out price menu xs j → n ≤ j) ∧ n ≤ total price s ∧
    ∀ x ∈ xs, path read x t ⊆ menu ∧ point read out xs x (path read x t) ∧
      total price (path read x t) ≤ n := by
  have live := ((ready_iff ..).mp ⟨s,n,t,h⟩).1
  unfold report at h
  split at h
  · cases h
  · split at h
    · rename_i u k p a b
      cases h
      have m := select_minimum _ _ _ _ _ _ a
      obtain ⟨g,l⟩ := S4Tree.minimum _ _ _ _ _ _ _ _ b
      exact ⟨live,m,g,l,l _ (S4Tree.upper _ _ _ _ y _ _ m.1 m.2.1),
        lower read out price menu xs _ _ g⟩
    · cases h

theorem pointCost [DecidableEq W] (xs : List W) (s : List Q) (n : Nat)
    (t : Tree Q R A) (h : report read out price menu y xs = .ready s n t)
    (x : W) (m : x ∈ xs) :
    ∃ b, select read out price menu xs (atRow x) = some b ∧
      costed read out price menu xs (atRow x) b ∧
      total price b ≤ total price (path read x t) ∧ total price (path read x t) ≤ n := by
  obtain ⟨_,_,_,_,_,paths⟩ := unified _ _ _ _ _ _ _ _ _ h
  obtain ⟨sub,cert,bound⟩ := paths x m
  have ok := (at_iff _ _ _ _ m _).mpr cert
  cases p : select read out price menu xs (atRow x) with
  | none =>
    exact ((failed ..).mpr ((select_none ..).mp p)
      (extendDocs read out xs sub _ ok)).elim
  | some b =>
    have f := select_minimum _ _ _ _ _ _ p
    exact ⟨b,rfl,f,f.2.2 _ sub ok,bound⟩

-- Binary portfolios preserve R52's arbitrary-tree problem, not only
-- the cost of the new generated strategy.
omit [DecidableEq R] [DecidableEq A] in
theorem binary (f : W → Q → Bool) (xs : List W) (n : Nat) :
    wins f out price menu xs n ↔ Tree52.doable f out price menu xs n := by
  have cost (x : W) (t : Tree Q Bool A) :
      total price (path f x t) = Tree52.charge f price x t := by
    induction t with
    | stop _ => rfl
    | ask q k ih => simp only [path,total,Tree52.charge,ih]
  have adm (t : Tree Q Bool A) : allowed menu t ↔ Tree52.allowed menu t := by
    induction t with
    | stop _ => exact Iff.rfl
    | ask q k ih => simp only [allowed,Tree52.allowed,ih]
  simp only [wins,good,Tree52.doable,Tree52.good,adm,cost]

-- An interval certificate for the adaptive optimum. The witness of
-- infeasibility below n must use actually admitted joint worlds.
omit [DecidableEq R] [DecidableEq A] in
theorem sandwich {lo xs hi : List W} (s : lo ⊆ xs) (t : xs ⊆ hi) (n : Nat)
    (u : wins read out price menu hi n)
    (l : ∀ i, i < n → ¬wins read out price menu lo i) :
    wins read out price menu xs n ∧ ∀ j, wins read out price menu xs j → n ≤ j :=
  ⟨S4Tree.restrict _ _ _ _ t n u,fun j g => Nat.le_of_not_gt fun lt =>
    l j lt (S4Tree.restrict _ _ _ _ s j g)⟩

end S4Core
