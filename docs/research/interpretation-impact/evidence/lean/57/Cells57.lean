import Class57
namespace Cells57
open Class57
def floorAt : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, x => if p ≤ x then max p (floorAt ps x) else floorAt ps x

theorem floorSpec (ps : List Nat) (x : Nat) :
    floorAt ps x ∈ 0::ps ∧ floorAt ps x ≤ x ∧
    ∀ p, p ∈ ps → p ≤ x → p ≤ floorAt ps x := by
  induction ps with
  | nil => simp [floorAt]
  | cons p l ih =>
    obtain ⟨m,le,upper⟩ := ih
    have old : floorAt l x ∈ 0::p::l := by
      simp at m ⊢
      exact m.imp_right Or.inr
    rw [floorAt]
    split
    · rename_i h
      constructor
      · rcases Nat.le_total p (floorAt l x) with a | b
        · rw [Nat.max_eq_right a]; exact old
        · rw [Nat.max_eq_left b]; simp
      · refine ⟨by omega,?_⟩
        intro z mz lz
        rcases List.mem_cons.mp mz with rfl | hz
        · omega
        · have := upper _ hz lz
          omega
    · rename_i h
      refine ⟨old,le,?_⟩
      intro z mz lz
      rcases List.mem_cons.mp mz with rfl | hz
      · omega
      · exact upper _ hz lz

def points (cuts : List Nat) := cuts.flatMap fun t => [t,t+1]
abbrev Cut (cuts : List Nat) := {t // t ∈ cuts}
def key (cuts : List Nat) (x : Nat) := fun t : Cut cuts => (t.val ≤ x, x ≤ t.val)

theorem representatives (cuts : List Nat) : Reps (key cuts) (0::points cuts) := by
  intro x
  obtain ⟨m,le,up⟩ := floorSpec (points cuts) x
  refine ⟨_,m,?_⟩
  funext t
  have a := up t.val (List.mem_flatMap.mpr ⟨t.val,t.property,by simp⟩)
  have b := up (t.val+1) (List.mem_flatMap.mpr ⟨t.val,t.property,by simp⟩)
  exact Prod.ext (propext (by dsimp [key]; omega)) (propext (by dsimp [key]; omega))

theorem budget (cuts : List Nat) : (0::points cuts).length = 1 + 2 * cuts.length := by
  induction cuts with
  | nil => rfl
  | cons t ts ih =>
    simp [points] at ih ⊢
    omega

inductive Rule (cuts : List Nat) where
  | ge (t : Cut cuts)
  | le (t : Cut cuts)
  | conj (p q : Rule cuts)
  | disj (p q : Rule cuts)
  | neg (p : Rule cuts)
  | except (p q : Rule cuts)

variable {cuts : List Nat}
def evalAt : Rule cuts → Nat → Prop
  | .ge t, x => t.val ≤ x
  | .le t, x => x ≤ t.val
  | .conj p q, x => evalAt p x ∧ evalAt q x
  | .disj p q, x => evalAt p x ∨ evalAt q x
  | .neg p, x => ¬evalAt p x
  | .except p q, x => evalAt p x ∧ ¬evalAt q x

theorem structural (r : Rule cuts) : Stable (key cuts) (evalAt r) := by
  intro x y e
  induction r with
  | ge t => exact congrArg Prod.fst (congrFun e t)
  | le t => exact congrArg Prod.snd (congrFun e t)
  | conj p q a b => simp only [evalAt,a,b]
  | disj p q a b => simp only [evalAt,a,b]
  | neg p a => simp only [evalAt,a]
  | except p q a b => simp only [evalAt,a,b]

-- Full sets of simultaneous conclusions, for arbitrary families of finite syntax trees.
def answers {H : Type} (r : H → Rule cuts) (x : Nat) := fun h => evalAt (r h) x
theorem allHeads {H : Type} (r : H → Rule cuts) : Stable (key cuts) (answers r) :=
  fun _ _ e => funext fun h => structural (r h) _ _ e

theorem exhaustive {I J H : Type} (s : I → H → Rule cuts) (t : J → H → Rule cuts) :
    (∀ i, ∃ j, ∀ x, x ∈ 0::points cuts → answers (s i) x = answers (t j) x) ↔
      ∀ i, ∃ j, answers (s i) = answers (t j) :=
  portfolio (key cuts) _ (representatives cuts) _ _ (fun i => allHeads (s i)) (fun j => allHeads (t j))

-- Dropping the successor loses the open right side, even with one threshold.
theorem successorNeeded (t : Nat) :
    (∀ x, x ∈ [0,t] → x ≤ t) ∧ ¬ (∀ x : Nat, x ≤ t) := by
  constructor
  · intro x h
    simp at h
    omega
  · intro h
    have := h (t+1)
    omega
end Cells57
#print axioms Cells57.floorSpec
#print axioms Cells57.representatives
#print axioms Cells57.budget
#print axioms Cells57.structural
#print axioms Cells57.allHeads
#print axioms Cells57.exhaustive
#print axioms Cells57.successorNeeded
