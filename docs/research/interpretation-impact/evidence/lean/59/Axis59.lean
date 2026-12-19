import Log59
namespace Axis59
open Log59
inductive Policy where
  | answer (i j : Nat)
  | askX (cut : Nat) (left right : Policy)
  | askY (cut : Nat) (left right : Policy)

def run : Policy → Nat → Nat → Nat × Nat
  | .answer a b,_,_ => (a,b)
  | .askX z left right,i,j => if i < z then run left i j else run right i j
  | .askY z left right,i,j => if j < z then run left i j else run right i j
def depth : Policy → Nat
  | .answer .. => 0
  | .askX _ l r | .askY _ l r => max (depth l) (depth r) + 1
def Solves (p : Policy) (x n y m : Nat) :=
  ∀ i j, x ≤ i → i < x+n → y ≤ j → j < y+m → run p i j = (i,j)

theorem lower (p : Policy) (x n y m : Nat) (hn : 0 < n) (hm : 0 < m)
    (correct : Solves p x n y m) : lg n + lg m ≤ depth p := by
  induction p generalizing x n y m with
  | answer i j =>
    have a : (i,j) = (x,y) := correct x y (by omega) (by omega) (by omega) (by omega)
    have b : (i,j) = (x+n-1,y+m-1) :=
      correct _ _ (by omega) (by omega) (by omega) (by omega)
    simp only [Prod.mk.injEq] at a b
    rw [(small n).mpr (by omega),(small m).mpr (by omega)]
    exact Nat.le_refl _
  | askX cut l r il ir =>
    rw [depth]
    by_cases c : x + (n+1)/2 ≤ cut
    · have h : Solves l x ((n+1)/2) y m := by
        intro i j hi hn' hj hm'
        have e := correct i j hi (by omega) hj hm'
        rw [run,ite_eq_left (show i < cut by omega)] at e
        exact e
      have := il _ _ _ _ (by omega) hm h
      have hh := halfLower n ((n+1)/2) (by omega)
      omega
    · have h : Solves r (x+n/2) ((n+1)/2) y m := by
        intro i j hi hn' hj hm'
        have e := correct i j (by omega) (by omega) hj hm'
        rw [run,ite_eq_right (show ¬i < cut by omega)] at e
        exact e
      have := ir _ _ _ _ (by omega) hm h
      have hh := halfLower n ((n+1)/2) (by omega)
      omega
  | askY cut l r il ir =>
    rw [depth]
    by_cases c : y + (m+1)/2 ≤ cut
    · have h : Solves l x n y ((m+1)/2) := by
        intro i j hi hn' hj hm'
        have e := correct i j hi hn' hj (by omega)
        rw [run,ite_eq_left (show j < cut by omega)] at e
        exact e
      have := il _ _ _ _ hn (by omega) h
      have hh := halfLower m ((m+1)/2) (by omega)
      omega
    · have h : Solves r x n (y+m/2) ((m+1)/2) := by
        intro i j hi hn' hj hm'
        have e := correct i j hi hn' (by omega) (by omega)
        rw [run,ite_eq_right (show ¬j < cut by omega)] at e
        exact e
      have := ir _ _ _ _ hn (by omega) h
      have hh := halfLower m ((m+1)/2) (by omega)
      omega
end Axis59
#print axioms Axis59.lower
