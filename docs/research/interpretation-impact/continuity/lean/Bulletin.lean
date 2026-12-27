import Receipt
namespace Bulletin
open Receipt Chronicle HistoryWindow
-- One entry describes a specified effect, not the global legal force.
structure Notice where
  day : Nat
  ids : List Nat
  aspect : Nat

def inRange (t : Nat) (e : Notice) (key : Nat × Nat) : Bool :=
  decide (e.day ≤ t ∧ key.1 ∈ e.ids ∧ key.2 = e.aspect)

def breaks (t : Nat) (e : Notice) (key : Nat × Nat) := inRange t e key = true

def hit (xs : List Notice) (t : Nat) (key : Nat × Nat) : Bool :=
  xs.any fun e => inRange t e key

theorem audit (xs : List Notice) (t : Nat) (key : Nat × Nat) :
    hit xs t key = true ↔ ∃ e ∈ xs, e.day ≤ t ∧ key.1 ∈ e.ids ∧ key.2 = e.aspect := by
  simp [hit,inRange]

theorem event (xs : List Notice) (t : Nat) (k : Nat × Nat) :
    deaths (xs.map (stamp (breaks t))) k ↔ hit xs t k = true := by
  rw [seen]
  simp [recorded,breaks,hit]

theorem scopedRetention (xs : List Notice) (t : Nat) (k : Nat × Nat) (init : Nat × Nat → Prop) :
    retained init (xs.map (stamp (breaks t))) k ↔ init k ∧ hit xs t k = false := by
  rw [show hit xs t k = false ↔ ¬ (hit xs t k = true) by simp, ← event]
  constructor
  · exact fun h => ⟨h.1,fun ⟨e,m,l⟩ => l (h.2 e m)⟩
  · exact fun h => ⟨h.1,fun e m => Classical.byContradiction fun z => h.2 ⟨e,m,z⟩⟩

theorem stillHit (xs : List Notice) (s t : Nat) (k : Nat × Nat) (le : s ≤ t)
    (h : hit xs s k = true) : hit xs t k = true := by
  obtain ⟨e,w,ds,a,b⟩ := (audit _ _ _).1 h
  exact (audit _ _ _).2 ⟨e,w,Nat.le_trans ds le,a,b⟩

theorem other (xs : List Notice) (t : Nat) (k : Nat × Nat)
    (p : ∀ e ∈ xs, e.aspect ≠ k.2) : hit xs t k = false := by
  cases h : hit xs t k with
  | false => rfl
  | true =>
    obtain ⟨e,m,_,_,contra⟩ := (audit _ _ _).1 h
    exact (p e m contra.symm).elim

-- Directed public controls, aspect 0 = future reference as a guiding case.
-- 1 = original judgment; 2 = judgment that referred to it. Only these notices.
def notices : List Notice := [⟨20210101,[9,20],0⟩,⟨20260815,[123,136,139,204],0⟩]
theorem stopOnly (t i a : Nat) (h : a ≠ 0) : hit notices t (i,a) = false := by
  apply other
  intro e m
  simp [notices] at m
  rcases m with rfl|rfl <;> exact Ne.symm h

theorem cross :
    hit notices 20201231 (9,0) = false ∧ hit notices 20210101 (9,0) = true ∧
    hit notices 20260814 (204,0) = false ∧ hit notices 20260815 (204,0) = true ∧
    hit notices 20260815 (204,1) = false ∧ hit notices 20260815 (204,2) = false ∧
    hit notices 20260815 (10,0) = false := by decide
end Bulletin
