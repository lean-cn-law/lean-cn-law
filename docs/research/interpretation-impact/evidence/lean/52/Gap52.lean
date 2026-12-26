import Tree52
namespace Gap52
open Adaptive
abbrev State (n : Nat) := Fin n × Bool
abbrev Qry (n : Nat) := Bool × Fin n
variable {n : Nat}
def read (x : State n) (q : Qry n) :=
  if q.1 then (decide (x.1 = q.2) && x.2) else decide (x.1 = q.2)
def price (q : Qry n) := if q.1 then n else 1
def chargeAll (s : Qry n → Bool) :=
  ((List.finRange n).filter (fun i => s (true,i))).length * n +
  ((List.finRange n).filter (fun i => s (false,i))).length
def fixed (s : Qry n → Bool) := ∀ x y, (∀ q, s q = true → read x q = read y q) →
  x.2 = y.2
def strategy : List (Fin n) → Tree (Qry n) Bool Bool
  | [] => .stop false
  | i::is => .ask (false,i) fun b =>
    if b then .ask (true,i) Tree.stop else strategy is

theorem mandatory (s : Qry n → Bool) (ok : fixed s) (i : Fin n) : s (true,i) = true := by
  apply Classical.byContradiction
  intro no
  apply Bool.false_ne_true
  apply ok (i,false) (i,true)
  rintro ⟨b,j⟩ m
  cases b with
  | false => rfl
  | true =>
    have ne : i ≠ j := by intro e; subst j; exact no m
    simp [read,ne]

theorem staticCost (s : Qry n → Bool) (ok : fixed s) : n * n ≤ chargeAll s := by
  have e : (fun i => s (true,i)) = (fun _ : Fin n => true) := funext (mandatory s ok)
  unfold chargeAll
  have all (l : List (Fin n)) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [e,all,List.length_finRange]
  exact Nat.le_add_right _ _

theorem scan (x : State n) (u : List (Fin n)) (m : x.1 ∈ u) :
    run read x (strategy u) = x.2 ∧
    Tree52.charge read price x (strategy u) ≤ u.length + n := by
  induction u with
  | nil => cases m
  | cons i is ih =>
    by_cases h : x.1 = i
    · simp [strategy,run,Tree52.charge,read,price,h]
    · obtain ⟨hit,le⟩ := ih ((List.mem_cons.mp m).resolve_left h)
      have e : read x (false,i) = false := by simp [read,h]
      simp only [strategy,run,Tree52.charge,e,price,List.length_cons,Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨hit,by omega⟩

theorem finiteFamily (n : Nat) :
    (∀ s : Qry n → Bool, fixed s → n*n ≤ chargeAll s) ∧
    ∃ t : Tree (Qry n) Bool Bool, ∀ x : State n,
      run read x t = x.2 ∧ Tree52.charge read price x t ≤ n+n := by
  refine ⟨fun s => staticCost s, strategy (List.finRange n),?_⟩
  intro x
  simpa only [List.length_finRange] using scan x (List.finRange n) (by simp)

theorem anyFactor (k : Nat) :
    ∃ n, 0 < n ∧ ∃ t : Tree (Qry n) Bool Bool,
      (∀ x : State n, run read x t = x.2) ∧
      ∀ s : Qry n → Bool, fixed s → ∀ x, k * Tree52.charge read price x t < chargeAll s := by
  let n := k+k+1
  obtain ⟨lo,t,g⟩ := finiteFamily n
  have pos : 0 < n := by unfold n;omega
  refine ⟨n,pos,t,fun x => (g x).1,?_⟩
  intro s h x
  have up := Nat.mul_le_mul_left k (g x).2
  have e : n*n = k*(n+n) + n := by
    calc n*n = (k+k+1)*n := rfl
         _ = k*(n+n)+n := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add k n n]
  have low := lo s h
  omega
end Gap52

#print axioms Gap52.mandatory
#print axioms Gap52.staticCost
#print axioms Gap52.scan
#print axioms Gap52.finiteFamily
#print axioms Gap52.anyFactor
