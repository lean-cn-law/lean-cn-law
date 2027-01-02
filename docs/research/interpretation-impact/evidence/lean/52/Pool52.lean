import Tree52
namespace Pool52
open Adaptive Tree52
variable {X Q Y : Type}
variable (read : X → Q → Bool) (out : X → Y) (price : Q → Nat) (qs : List Q)

def title (y : Y) : List X → Y
  | [] => y
  | x::_ => out x

theorem label (y : Y) (xs : List X) (h : same out xs) : ∀ x ∈ xs, out x = title out y xs := by
  intro x m
  cases xs with
  | nil => cases m
  | cons a t => exact h x m a List.mem_cons_self

theorem larger (qs' : List Q) (inc : ∀ q ∈ qs, q ∈ qs') (xs : List X) (n : Nat)
    (t : Tree Q Bool Y) (g : good read out price qs xs n t) : good read out price qs' xs n t := by
  have a : ∀ u : Tree Q Bool Y, allowed qs u → allowed qs' u := by
    intro u
    induction u with
    | stop _ => exact fun _ => trivial
    | ask q k ih => exact fun h => ⟨inc _ h.1,fun b => ih b (h.2 b)⟩
  exact ⟨a _ g.1,g.2⟩

def total : List Q → Nat
  | [] => 0
  | q::t => price q + total t

theorem askAll (y : Y) (xs : List X) (h : sufficient read out qs xs) :
    doable read out price qs xs (total price qs) := by
  induction qs generalizing xs with
  | nil =>
    have unif : same out xs := fun x mx z mz => h x mx z mz (fun _ mq => (List.not_mem_nil mq).elim)
    exact ⟨_,constant _ _ _ _ _ _ (label out y xs unif) _⟩
  | cons q qs ih =>
    have sub (b : Bool) : sufficient read out qs (split read xs q b) := by
      intro x mx z mz e
      obtain ⟨a,l⟩ := (mem _ _ _ _ _).mp mx
      obtain ⟨c,r⟩ := (mem _ _ _ _ _).mp mz
      apply h x a z c
      intro i m
      rcases List.mem_cons.mp m with rfl|u
      · exact l.trans r.symm
      · exact e i u
    have can (b : Bool) :
        doable read out price (q::qs) (split read xs q b) (total price (q::qs) - price q) := by
      obtain ⟨t,g⟩ := ih _ (sub b)
      rw [total,Nat.add_sub_cancel_left]
      exact ⟨t,larger _ _ _ qs _ (fun j m => List.mem_cons_of_mem q m) _ _ _ g⟩
    obtain ⟨l,g⟩ := can false
    obtain ⟨r,k⟩ := can true
    exact ⟨_,assemble read out price _ xs _ q List.mem_cons_self (by rw [total];omega) l r g k⟩

theorem possible (y : Y) (xs : List X) :
    (∃ n, doable read out price qs xs n) ↔ sufficient read out qs xs := by
  constructor
  · rintro ⟨n,h⟩
    exact noBypass _ _ _ _ _ _ h
  · exact fun h => ⟨_,askAll _ _ _ _ y _ h⟩
end Pool52

#print axioms Pool52.label
#print axioms Pool52.larger
#print axioms Pool52.askAll
#print axioms Pool52.possible
