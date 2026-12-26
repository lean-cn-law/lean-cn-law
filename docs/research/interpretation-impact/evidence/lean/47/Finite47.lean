import Bounds47
namespace Finite47
open Minimum47 Separate47
variable {W H V Q B : Type} [DecidableEq V] [DecidableEq B]
    (ws : List W) (hs : List H) (row : W → H → Bool) (v : W → V) (t : W → Q → B)
def view (p : List Q) (q : Q) := q ∈ p
def valid (pool : List Q) (S : Q → Prop) := ∀ q, S q → q ∈ pool
def choices : List Q → List (List Q)
  | [] => [[]]
  | q::qs => let r := choices qs; r ++ r.map (q :: ·)
theorem inside (pool : List Q) (p : List Q) (m : p ∈ choices pool) :
    valid pool (view p) := by
  induction pool generalizing p with
  | nil =>
    simp [choices] at m
    subst p
    exact fun _ e => e
  | cons a xs ih =>
    rw [choices] at m
    rcases List.mem_append.mp m with h|h
    · exact fun q e => List.mem_cons.mpr (.inr (ih p h q e))
    · obtain ⟨l,g,rfl⟩ := List.mem_map.mp h
      intro q e
      exact List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (ih l g q))

theorem exhaust (pool : List Q) (S : Q → Prop) (h : valid pool S) :
    ∃ p ∈ choices pool, view p = S := by
  classical
  have aux (l : List Q) : l.filter (fun q => decide (S q)) ∈ choices l := by
    induction l with
    | nil => simp [choices]
    | cons a l ih =>
      rw [choices,List.filter_cons]
      by_cases k : S a
      · simp only [k,decide_true,ite_true]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
      · simp [k,ih]
  exact ⟨_,aux pool,funext fun q => propext (by simp [view, and_iff_right_of_imp (h q)])⟩

def check (p : List Q) : Bool :=
  ws.all fun x => ws.all fun y =>
    if decide (v x = v y) && p.all (fun q => decide (t x q = t y q))
    then hs.all fun a => decide (row x a = row y a) else true

def out (x : W) (a : H) := row x a = true

theorem correct (all : ∀ a, a ∈ hs) (p : List Q) :
    check ws hs row v t p = true ↔ exactAt (view ws) (out row) v t (view p) := by
  simp only [check,List.all_eq_true,ite_eq_right_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h x y dx dy e
    obtain ⟨a,b⟩ := (sameKey _ _ _ _ _).mp e
    have r := h x dx y dy ⟨a,b⟩
    exact funext fun i => propext (by unfold out; rw [r i (all i)])
  · intro h x dx y dy z a _
    have e := congrFun (h x y dx dy ((sameKey _ _ _ _ _).mpr z)) a
    unfold out at e
    cases ex : row x a <;> cases ey : row y a <;> simp_all only [Bool.false_eq_true,eq_self,eq_iff_iff]

variable [DecidableEq Q] (pool : List Q) (cost : Q → Nat)
def bill (p : List Q) := (pool.map fun q => if q ∈ p then cost q else 0).sum
noncomputable def fee (S : Q → Prop) : Nat := by
  classical
  exact (pool.map fun q => if S q then cost q else 0).sum
theorem billEq : bill pool cost = fee pool cost ∘ view := by
  funext p
  unfold bill fee Function.comp view
  congr 1
  apply List.map_congr_left
  intro q _
  by_cases e : q ∈ p <;> simp [e]

def run := Search29.seek (bill pool cost) (check ws hs row v t) (choices pool)
theorem solve (all : ∀ a, a ∈ hs) {p : List Q} (r : run ws hs row v t pool cost = some p) :
    best (view ws) (out row) v t (valid pool) (fee pool cost) (view p) := by
  rw [run,billEq] at r
  exact finiteOpt _ _ _ _ _ _ view _ (choices pool)
    (fun q m => (correct _ _ _ _ _ all q).trans (and_iff_right (inside pool q m)).symm)
    (exhaust pool) r

theorem impossible (all : ∀ a, a ∈ hs) :
    run ws hs row v t pool cost = none ↔
      ∃ x y, Origin47.conflict (view ws) (out row) v x y ∧ Cover19.same t (view pool) x y := by
  rw [run,billEq,← noTool]
  exact Minimum47.noneIff _ _ _ _ _ _ view _ (choices pool)
    (fun q m => (correct _ _ _ _ _ all q).trans (and_iff_right (inside pool q m)).symm)
    (exhaust pool)

-- Four worlds, observations, answer components and available questions follow the report.
def demo (x : Nat) (a : Bool) := !a || x == 1
def bit (x q : Nat) := if q == 0 then x == 1 || x == 2
  else if q == 1 then x == 1 || x == 3 else x == 2
def rate (q : Nat) := if q == 1 then 3 else 2
def demoRun (obs : Nat → Bool) (qs : List Nat) :=
  run [0,1,2,3] [false,true] demo obs bit qs rate
theorem evaluate :
    demoRun (fun x => x == 3) [0,1,2] = some [1] ∧
    demoRun (fun x => x == 3) [0,2] = some [0,2] ∧
    demoRun (fun x => x == 3) [0] = none ∧
    demoRun (fun x => x == 3) [2] = none ∧
    demoRun (fun x => x == 3) [1] = some [1] := by decide
end Finite47

#print axioms Finite47.inside
#print axioms Finite47.exhaust
#print axioms Finite47.correct
#print axioms Finite47.billEq
#print axioms Finite47.solve
#print axioms Finite47.impossible
#print axioms Finite47.evaluate
