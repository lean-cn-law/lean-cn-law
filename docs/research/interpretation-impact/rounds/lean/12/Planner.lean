namespace Planner
open Flow Certificate
variable {N : Type} [DecidableEq N]

structure Index (N : Type) (g : Graph N) where
  roots : N → Bool
  parents : N → List N
  seedOK : ∀ j, roots j = true ↔ g.seed j
  edgeOK : ∀ i j, i ∈ parents j ↔ g.edge i j

variable {g : Graph N} (ix : Index N g)
def live (s : List N) : Nat → N → Bool
  | 0, _ => false
  | k+1, j => !(s.contains j) &&
      (ix.roots j || (ix.parents j).any (live s k))

omit [DecidableEq N] in
theorem unfoldPath (s : List N) (j : N) :
    Path g (· ∈ s) j ↔ j ∉ s ∧
      (g.seed j ∨ ∃ i, g.edge i j ∧ Path g (· ∈ s) i) := by
  constructor
  · intro p
    have := pathLegal g (· ∈ s) j p
    exact ⟨fun m => pathSilent g _ j m p,this⟩
  · rintro ⟨ns,h|⟨i,e,p⟩⟩
    · exact .start _ h ns
    · exact .step _ _ p e ns

theorem liveCorrect (s : List N) (k : Nat) (j : N) (enough : g.rank j < k) :
    live ix s k j = true ↔ Path g (· ∈ s) j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [unfoldPath]
    simp only [live,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,ix.seedOK,ix.edgeOK]
    have find : (∃ i, g.edge i j ∧ live ix s k i = true) ↔
        ∃ i, g.edge i j ∧ Path g (· ∈ s) i := by
      constructor
      · rintro ⟨i,e,h⟩
        have := g.up i j e
        exact ⟨i,e,(ih i (by omega)).mp h⟩
      · rintro ⟨i,e,h⟩
        have := g.up i j e
        exact ⟨i,e,(ih i (by omega)).mpr h⟩
    rw [find]
    simp

def passes (goals s : List N) : Bool :=
  goals.all fun j => !(live ix s (g.rank j+1) j)
theorem passCorrect (goals s : List N) :
    passes ix goals s = true ↔ cert g (· ∈ goals) (· ∈ s) := by
  rw [cut]
  simp only [passes,List.all_eq_true,silent]
  have h (j : N) := liveCorrect ix s (g.rank j+1) j (Nat.lt_succ_self _)
  simp [← h]

theorem minimumCost (goals catalogue : List N) (cost : List N → Nat) :
    (optimum catalogue (passes ix goals) cost = none ↔
      ¬∃ s : List N, s.Sublist catalogue ∧ cert g (· ∈ goals) (· ∈ s)) ∧
    ∀ z, optimum catalogue (passes ix goals) cost = some z →
      z.Sublist catalogue ∧ cert g (· ∈ goals) (· ∈ z) ∧
      ∀ u, u.Sublist catalogue → cert g (· ∈ goals) (· ∈ u) → cost z ≤ cost u :=
  optimal catalogue _ cost (fun s => cert g (· ∈ goals) (· ∈ s)) (passCorrect ix goals)

-- 0 -> {1,2} -> 3 -> {4,5}. The public outputs are 4,5.
def predList : Nat → List Nat
  | 1 | 2 => [0]
  | 3 => [1,2]
  | 4 | 5 => [3]
  | _ => []
def diamond : Graph Nat where
  seed := fun j => j = 0
  edge := fun i j => i ∈ predList j
  rank := id
  up := by
    intro i j
    simp only [id,predList]
    split <;> simp <;> omega
def idx : Index Nat diamond where
  roots := fun j => decide (j = 0)
  parents := predList
  seedOK := by intro j; exact decide_eq_true_iff
  edgeOK := by intro i j; rfl

def fee (s : List Nat) := (s.map (fun x => if x = 3 then 5 else 1)).sum
theorem choiceTest :
    optimum [1,2,3] (passes idx [4,5]) List.length = some [3] ∧
    optimum [1,2,3] (passes idx [4,5]) fee = some [1,2] ∧
    optimum [1] (passes idx [4,5]) fee = none ∧
    passes idx [4,5] [1] = false ∧ passes idx [4,5] [2] = false ∧
    passes idx [4,5] [3] = true := by decide

end Planner

#print axioms Planner.unfoldPath
#print axioms Planner.liveCorrect
#print axioms Planner.passCorrect
#print axioms Planner.minimumCost
#print axioms Planner.choiceTest
