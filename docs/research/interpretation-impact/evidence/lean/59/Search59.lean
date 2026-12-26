import Axis59
namespace Search59
open Axis59 Log59

def find : Nat → Nat → Nat → Nat → Nat → Policy
  | 0,x,_,y,_ => .answer x y
  | d+1,x,n,y,m =>
    if 1 < n then .askX (x+n/2) (find d x (n/2) y m) (find d (x+n/2) ((n+1)/2) y m)
    else if 1 < m then .askY (y+m/2) (find d x n y (m/2)) (find d x n (y+m/2) ((m+1)/2))
    else .answer x y

theorem limit (d x n y m : Nat) : depth (find d x n y m) ≤ d := by
  induction d generalizing x n y m with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [find]
    split
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih ..,ih ..⟩)
    split
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih ..,ih ..⟩)
    · exact Nat.zero_le _

theorem works (d x n y m : Nat) (budget : lg n + lg m ≤ d) :
    Solves (find d x n y m) x n y m := by
  induction d generalizing x n y m with
  | zero =>
    have h := (small n).mp (by omega)
    have k := (small m).mp (by omega)
    intro i j hi hi' hj hj'
    rw [find,run,Prod.mk.injEq]
    omega
  | succ d ih =>
    intro i j hi hi' hj hj'
    rw [find]
    split
    · rename_i h
      rw [run]
      split
      · have := halfUpper n (n/2) h (by omega)
        exact ih x (n/2) y m (by omega) i j hi (by omega) hj hj'
      · have := halfUpper n ((n+1)/2) h (by omega)
        exact ih (x+n/2) ((n+1)/2) y m (by omega) i j (by omega) (by omega) hj hj'
    · split
      · rename_i _ h
        rw [run]
        split
        · have := halfUpper m (m/2) h (by omega)
          exact ih x n y (m/2) (by omega) i j hi hi' hj (by omega)
        · have := halfUpper m ((m+1)/2) h (by omega)
          exact ih x n (y+m/2) ((m+1)/2) (by omega) i j hi hi' (by omega) (by omega)
      · rw [run,Prod.mk.injEq]
        omega

def optimal (n m : Nat) := find (lg n + lg m) 0 n 0 m
theorem optimum (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    Solves (optimal n m) 0 n 0 m ∧ depth (optimal n m) = lg n + lg m ∧
    ∀ p, Solves p 0 n 0 m → depth (optimal n m) ≤ depth p := by
  have yes : Solves (optimal n m) 0 n 0 m := works _ _ _ _ _ (Nat.le_refl _)
  have h : depth (optimal n m) ≤ lg n + lg m := limit ..
  exact ⟨yes,Nat.le_antisymm h (lower _ _ _ _ _ hn hm yes),
    fun p ok => Nat.le_trans h (lower p _ _ _ _ hn hm ok)⟩
end Search59
#print axioms Search59.limit
#print axioms Search59.works
#print axioms Search59.optimum
