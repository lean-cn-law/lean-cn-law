namespace Plan
open Loop FiniteLoop Audit Certificate
variable {N : Type} [DecidableEq N]

structure Spec (N : Type) where
  roots : List N
  parents : N → List N
def graph (d : Spec N) : Net N :=
  ⟨fun i => i ∈ d.roots, fun i j => i ∈ d.parents j⟩
def active (d : Spec N) (s : List N) : Nat → N → Bool
  | 0, _ => false
  | n+1, j => !(s.contains j) && (d.roots.contains j || (d.parents j).any (active d s n))
theorem iterates (d : Spec N) (s : List N) (n : Nat) (j : N) :
    active d s n j = true ↔ stage (spread (graph d) (· ∈ s) True) n j := by
  induction n generalizing j with
  | zero => simp [stage,active]
  | succ k ih =>
    simp [active,stage,spread,graph,List.any_eq_true,ih]

def stable (specs : List (Spec N)) (goals nodes s : List N) :=
  specs.all fun d => goals.all fun j => !(active d s nodes.length j)
def safe (specs : List (Spec N)) (goals s : List N) :=
  ∀ d ∈ specs, ∀ f h, pair (graph d) (· ∈ s) f h → agrees (· ∈ goals) (mu f) (mu h)

theorem correct (specs : List (Spec N)) (goals nodes s : List N) (cover : ∀ i, i ∈ nodes) :
    stable specs goals nodes s = true ↔ safe specs goals s := by
  have rep (d : Spec N) (j : N) :
      active d s nodes.length j = true ↔ Walk (graph d) (· ∈ s) j :=
    (iterates d s _ j).trans (walkBound _ _ _ cover j)
  simp only [stable,List.all_eq_true,safe,cut]
  simp [← rep]

theorem minimum (specs : List (Spec N)) (goals nodes probes : List N) (cover : ∀ i, i ∈ nodes)
    (fee : List N → Nat) :
    (optimum probes (stable specs goals nodes) fee = none ↔
      ¬∃ s : List N, s.Sublist probes ∧ safe specs goals s) ∧
    ∀ z, optimum probes (stable specs goals nodes) fee = some z →
      z.Sublist probes ∧ safe specs goals z ∧
      ∀ u, u.Sublist probes → safe specs goals u → fee z ≤ fee u :=
  optimal _ _ _ _ (fun s => correct specs goals nodes s cover)

inductive Point where
  | start | a | b | goal
  deriving DecidableEq
open Point
def allNodes := [start,a,b,goal]
theorem enumerated (i : Point) : i ∈ allNodes := by cases i <;> decide
def net (left right bypass : Bool) : Spec Point :=
  ⟨[start],fun j => match j with
    | start => []
    | a => if left then [start,b] else [b]
    | b => [a]
    | goal => (if right then [b] else []) ++ (if bypass then [start] else [])⟩
theorem cannotSplice :
    stable [net true false false, net false true false] [goal] allNodes [] = true ∧
    stable [net true true false] [goal] allNodes [] = false := by decide
theorem robustTest :
    optimum [a,b] (stable [net true true false] [goal] allNodes)
      (fun s => if a ∈ s then 4 else s.length) = some [b] ∧
    optimum [a,b] (stable [net true true false,net true true true] [goal] allNodes)
      List.length = none ∧
    stable [net true true true] [goal] allNodes [goal] = true ∧
    active (net true true false) [] 3 goal = false ∧
    active (net true true false) [] 4 goal = true := by decide
end Plan

#print axioms Plan.iterates
#print axioms Plan.correct
#print axioms Plan.minimum
#print axioms Plan.enumerated
#print axioms Plan.cannotSplice
#print axioms Plan.robustTest
