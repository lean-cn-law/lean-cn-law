import Basis50
import Std

namespace Dual54
open Basis50
variable {X Y P F : Type}

def total (l : List X) (w : X → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => w a + total t w

theorem single (l : List X) (w : X → Nat) {x : X} (hx : x ∈ l) :
    w x ≤ total l w := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.mem_cons] at hx
    rw [total]
    rcases hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem upper (l : List X) (w : X → Nat) (B : Nat) (h : ∀ x, w x ≤ B) :
    total l w ≤ l.length * B := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    rw [total, List.length_cons, Nat.succ_mul, Nat.add_comm (t.length * B)]
    exact Nat.add_le_add (h a) ih

theorem addTotal (l : List X) (u v : X → Nat) :
    total l (fun x => u x + v x) = total l u + total l v := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total, ih]
    omega

theorem count (l : List X) (k : List Y) (w : X → Nat) (m : X → Y → Nat)
    (h : ∀ x ∈ l, ∃ y ∈ k, w x ≤ m x y) :
    total l w ≤ total k (fun y => total l (fun x => m x y)) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨y,hy,le⟩ := h a (by simp)
    change w a + total t w ≤ total k (fun z => m a z + total t (fun x => m x z))
    rw [addTotal k (m a) (fun z => total t (fun x => m x z))]
    exact Nat.add_le_add (Nat.le_trans le (single k (m a) hy))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

variable (ok : P → Prop) (uses : P → F → Prop) (legal : P → Prop)

noncomputable def charge (w : P → Nat) (d : F → Prop) (p : P) : Nat := by
  classical
  exact if generate ok uses d p then w p else 0

def capacity (l : List P) (w : P → Nat) (B : Nat) :=
  ∀ d : F → Prop, (∀ p, generate ok uses d p → legal p) →
    total l (charge ok uses w d) ≤ B

theorem bound (l : List P) (w : P → Nat) (B : Nat)
    (valid : ∀ p ∈ l, legal p) (cap : capacity ok uses legal l w B)
    {n : Nat} (d : Fin n → F → Prop) (exactD : family ok uses d = legal) :
    total l w ≤ n * B := by
  let m := fun p i => charge ok uses w (d i) p
  have hit : ∀ p ∈ l, ∃ i ∈ List.finRange n, w p ≤ m p i := by
    intro p hp
    have hh := valid p hp
    rw [← exactD] at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,by simp,by simp [m,charge,hi]⟩
  have safe : ∀ i p, generate ok uses (d i) p → legal p := by
    intro i p h
    rw [← exactD]
    exact ⟨i,h⟩
  have u := upper (List.finRange n) (fun i => total l (fun p => m p i)) B
    (fun i => cap (d i) (safe i))
  rw [List.length_finRange] at u
  exact Nat.le_trans (count l (List.finRange n) w m hit) u

theorem optimal (l : List P) (w : P → Nat) (B : Nat)
    (valid : ∀ p ∈ l, legal p) (cap : capacity ok uses legal l w B)
    {k : Nat} (candidate : Fin k → F → Prop) (realizes : family ok uses candidate = legal)
    (gap : (k - 1) * B < total l w) :
    family ok uses candidate = legal ∧
    ∀ n (d : Fin n → F → Prop), family ok uses d = legal → k ≤ n := by
  refine ⟨realizes,?_⟩
  intro n d hd
  apply Nat.le_of_not_gt
  intro h
  have le := Nat.le_trans (bound ok uses legal l w B valid cap d hd)
    (Nat.mul_le_mul_right B (show n ≤ k - 1 by omega))
  exact Nat.not_lt_of_ge le gap

end Dual54

#print axioms Dual54.single
#print axioms Dual54.upper
#print axioms Dual54.addTotal
#print axioms Dual54.count
#print axioms Dual54.bound
#print axioms Dual54.optimal
