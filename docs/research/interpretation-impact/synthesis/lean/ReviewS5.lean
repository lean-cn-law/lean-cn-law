import Bindings
import History
import Premise
import Recheck

/- Compare two accepted snapshots on a fixed population type, query menu,
   response/answer semantics and costs. No reuse of legal endorsements. -/
namespace S5Review
open S5 S5Trust S4Tree S4Menu S4Reuse Pool52 Adaptive
variable {W E H K Q R A : Type} (b : Book W E H) (c : Book W E K)
  (s t : List E) (p : W → Prop)
def again (w : W) := w ∈ c.live t ∧ w ∉ b.live s
def region (r : W → Prop) := ∀ w, again b c s t w → r w

theorem residual (l : b.model.Entails (chosen s) p) :
    c.model.Release (chosen t) p ↔
    c.live t ≠ [] ∧ (∀ x, again b c s t x → p x) := by
  rw [Model.Release, Book.nonempty]
  refine and_congr_right (fun _ => ?_)
  constructor
  · exact fun f x h => f x ((c.mem t _).mp h.1)
  · intro f w i
    by_cases v : w ∈ b.live s
    · exact l w ((b.mem s _).mp v)
    exact f w ⟨(c.mem t _).mpr i,v⟩

-- Exact as a uniform proof obligation over every predicate, without
-- assuming the previous proof covers any state outside its domain.
theorem uniform (r : W → Prop) :
    region b c s t r ↔
      ∀ p : W → Prop, b.model.Entails (chosen s) p → (∀ w, r w → p w) →
        c.model.Entails (chosen t) p := by
  constructor
  · intro f q a h w u
    by_cases k : w ∈ b.live s
    · exact a w ((b.mem s _).mp k)
    · exact h w (f w ⟨(c.mem t _).mpr u,k⟩)
  · intro f w v
    exact (f (fun x => x ∈ b.live s ∨ r x) (fun x h => .inl ((b.mem _ _).mpr h))
      (fun _ h => .inr h) w ((c.mem t _).mp v.1)).resolve_left v.2

-- A test for ONE specified property can use a smaller witness:
-- among new worlds, only those that refute it defeat the old guarantee.
theorem witness (l : b.model.Entails (chosen s) p) :
    ¬ c.model.Entails (chosen t) p ↔ ∃ w, again b c s t w ∧ ¬ p w := by
  constructor
  · intro x
    apply Classical.byContradiction
    intro k
    apply x
    intro w u
    apply Classical.byContradiction
    intro y
    exact k ⟨w,⟨(c.mem t _).mpr u,fun h => y (l w ((b.mem _ _).mp h))⟩,y⟩
  · rintro ⟨w,h,n⟩ a
    exact n (a w ((c.mem t _).mp h.1))

variable (read : W → Q → R) (out : W → A) (price : Q → Nat)
    (menu : List Q) (n : Nat) (tree : Tree Q R A)

theorem shrink (sub : c.live t ⊆ b.live s)
    (k : good read out price menu (b.live s) n tree) :
    good read out price menu (c.live t) n tree :=
  ⟨k.1,fun x i => k.2 x (sub i)⟩

theorem extension (sub : b.live s ⊆ c.live t)
    (h : optimum read out price menu (b.live s) n tree) :
    optimum read out price menu (c.live t) n tree ↔
      ∀ x, again b c s t x →
        run read x tree = out x ∧ total price (path read x tree) ≤ n := by
  constructor
  · exact fun u x i => u.1.2 x i.1
  · intro a
    have old := (adaptiveAgain read out price menu (b.live s) (c.live t) n tree h).mpr
      (fun x m => by
        by_cases k : x ∈ b.live s
        · exact h.1.2 x k
        exact a x ⟨m,k⟩)
    refine ⟨⟨h.1.1,fun x m => old.1.2 x (List.mem_append_right _ m)⟩,?_⟩
    exact fun j g => h.2 j (S4Tree.restrict _ _ _ _ sub j g)

variable [DecidableEq R]
theorem applied (k : good read out price menu (b.live s) n tree) (real : W → Prop)
    (d : b.model.Adequate (chosen s) real) (w : W) (m : real w) :
    accept read (b.live s) tree (read w) = some (out w) :=
  admitted _ _ _ _ _ n tree k w ((b.mem s w).mpr (d w m))

theorem historical :
    let read := S4Walk.file
    let tree := S4Premise.quick
    let w := (false,true)
    accept read S4Walk.pair tree (read w) ≠ some (S4Walk.enough w) := by
  dsimp only
  rw [S4Premise.admittedPathOutside.2.2.1,S4Premise.admittedPathOutside.2.2.2]
  decide

omit [DecidableEq R] in
theorem fullSet {P : Type} (answers : W → P → Prop)
    (q : List Q) (w : W) (i : b.model.May (chosen s) w) :
    point read answers (b.live s) w q ↔
      ¬ Adaptive56.bad answers S4History.exactGap (S4History.cell read (b.live s) q w) :=
  S4History.leaf _ _ _ _ _ ((b.mem s _).mpr i)

end S5Review
