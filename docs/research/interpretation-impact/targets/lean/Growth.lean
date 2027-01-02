import Repair
open Discover
namespace Growth
variable {W F V K Y : Type}
variable {small large : List W} {k : W → K} {y : W → Y} {f : W → F → V}
    {s fs : List F} {price : List F → Nat}

theorem restrict (inc : ∀ w ∈ small, w ∈ large)
    (ok : Repair.enough large k y f s) : Repair.enough small k y f s :=
  fun x hx z hz eq => ok x (inc x hx) z (inc z hz) eq

def Fresh (small large : List W) (k : W → K) (y : W → Y) (f : W → F → V) (s : List F) :=
  ∃ x ∈ large, ∃ z ∈ large, (x ∉ small ∨ z ∉ small) ∧ k x = k z ∧
    observe f s x = observe f s z ∧ y x ≠ y z

theorem sufficient_iff (prior : Repair.enough small k y f s) :
    Repair.enough large k y f s ↔ ¬ Fresh small large k y f s := by
  constructor
  · rintro pass ⟨x,hx,z,hz,_,e,e',ne⟩
    exact ne (pass x hx z hz (Prod.ext e e'))
  · intro no x hx z hz eq
    apply Classical.byContradiction
    intro ne
    have unseen : x ∉ small ∨ z ∉ small := by
      by_cases a : x ∈ small
      · exact Or.inr (fun b => ne (prior x a z b eq))
      · exact Or.inl a
    exact no ⟨x,hx,z,hz,unseen,congrArg Prod.fst eq,congrArg Prod.snd eq,ne⟩

variable [DecidableEq K] [DecidableEq Y] [DecidableEq V]
theorem price_bound (inc : ∀ w ∈ small, w ∈ large)
    (best : s ∈ Repair.cheapest small k y f fs price)
    {r : List F} (mem : r ∈ menus fs) (ok : Repair.enough large k y f r) :
    price s ≤ price r :=
  ((Repair.optimum ..).mp best).2.2 r mem (restrict inc ok)

-- Losing one minimizer does not imply the minimum has risen.
theorem retain_iff (inc : ∀ w ∈ small, w ∈ large)
    (best : s ∈ Repair.cheapest small k y f fs price) :
    s ∈ Repair.cheapest large k y f fs price ↔ ¬ Fresh small large k y f s := by
  obtain ⟨mem,prior,_⟩ := (Repair.optimum ..).mp best
  rw [← sufficient_iff prior,Repair.optimum]
  exact ⟨fun h => h.2.1,fun ok => ⟨mem,ok,fun _ m good => price_bound inc best m good⟩⟩

-- With lower and upper witnesses, a tight bracket can certify a plan before full data arrives.
theorem bracket {middle : List W} (l : ∀ w ∈ small, w ∈ middle)
    (r : ∀ w ∈ middle, w ∈ large)
    (best : s ∈ Repair.cheapest small k y f fs price)
    (upper : Repair.enough large k y f s) :
    s ∈ Repair.cheapest middle k y f fs price :=
  (Repair.optimum ..).mpr ⟨((Repair.optimum ..).mp best).1,restrict r upper,
    fun _ m ok => price_bound l best m ok⟩

theorem coherent_deletion :
    let k : Bool → Bool := fun _ => false
    let x : Bool → Unit → Bool := fun b _ => b
    [] ∈ Repair.cheapest [false] k id x [()] List.length ∧
    [] ∉ Repair.cheapest [false,true] k id x [()] List.length ∧
    [()] ∈ Repair.cheapest [false,true] k id x [()] List.length := by decide
end Growth

#print axioms Growth.restrict
#print axioms Growth.sufficient_iff
#print axioms Growth.price_bound
#print axioms Growth.retain_iff
#print axioms Growth.bracket
#print axioms Growth.coherent_deletion
