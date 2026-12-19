import Choice59
namespace Path59
open Axis59 Search59 Log59
def actual : Policy → Nat → Nat → Nat
  | .answer ..,_,_ => 0
  | .askX z l r,i,j => (if i < z then actual l i j else actual r i j)+1
  | .askY z l r,i,j => (if j < z then actual l i j else actual r i j)+1

theorem bound (p : Policy) (i j : Nat) : actual p i j ≤ depth p := by
  induction p with
  | answer x y => exact Nat.le_refl _
  | askX c l r hl hr | askY c l r hl hr =>
    rw [actual,depth]
    split <;> omega

theorem witness (p : Policy) (x n y m : Nat) (hn : 0 < n) (hm : 0 < m)
    (correct : Solves p x n y m) : ∃ i j, x ≤ i ∧ i < x+n ∧ y ≤ j ∧ j < y+m ∧ lg n + lg m ≤ actual p i j := by
  induction p generalizing x n y m with
  | answer i j =>
    have a : (i,j) = (x,y) := correct x y (by omega) (by omega) (by omega) (by omega)
    have b : (i,j) = (x+n-1,y+m-1) :=
      correct _ _ (by omega) (by omega) (by omega) (by omega)
    simp only [Prod.mk.injEq] at a b
    rw [(small n).mpr (by omega),(small m).mpr (by omega)]
    exact ⟨x,y,Nat.le_refl _,by omega,Nat.le_refl _,by omega,Nat.le_refl _⟩
  | askX cut l r il ir =>
    by_cases c : x + (n+1)/2 ≤ cut
    · have h : Solves l x ((n+1)/2) y m := by
        intro i j hi hn' hj hm'
        have e := correct i j hi (by omega) hj hm'
        rw [run,ite_eq_left (show i < cut by omega)] at e
        exact e
      obtain ⟨i,j,a,b,d,e,hij⟩ := il _ _ _ _ (by omega) hm h
      have hh := halfLower n ((n+1)/2) (by omega)
      refine ⟨i,j,by omega,by omega,by omega,by omega,?_⟩
      rw [actual,ite_eq_left (show i < cut by omega)]
      omega
    · have h : Solves r (x+n/2) ((n+1)/2) y m := by
        intro i j hi hn' hj hm'
        have e := correct i j (by omega) (by omega) hj hm'
        rw [run,ite_eq_right (show ¬i < cut by omega)] at e
        exact e
      obtain ⟨i,j,a,b,d,e,hij⟩ := ir _ _ _ _ (by omega) hm h
      have hh := halfLower n ((n+1)/2) (by omega)
      refine ⟨i,j,by omega,by omega,by omega,by omega,?_⟩
      rw [actual,ite_eq_right (show ¬i < cut by omega)]
      omega
  | askY cut l r il ir =>
    by_cases c : y + (m+1)/2 ≤ cut
    · have h : Solves l x n y ((m+1)/2) := by
        intro i j hi hn' hj hm'
        have e := correct i j hi hn' hj (by omega)
        rw [run,ite_eq_left (show j < cut by omega)] at e
        exact e
      obtain ⟨i,j,a,b,d,e,hij⟩ := il _ _ _ _ hn (by omega) h
      have hh := halfLower m ((m+1)/2) (by omega)
      refine ⟨i,j,by omega,by omega,by omega,by omega,?_⟩
      rw [actual,ite_eq_left (show j < cut by omega)]
      omega
    · have h : Solves r x n (y+m/2) ((m+1)/2) := by
        intro i j hi hn' hj hm'
        have e := correct i j hi hn' (by omega) (by omega)
        rw [run,ite_eq_right (show ¬j < cut by omega)] at e
        exact e
      obtain ⟨i,j,a,b,d,e,hij⟩ := ir _ _ _ _ hn (by omega) h
      have hh := halfLower m ((m+1)/2) (by omega)
      refine ⟨i,j,by omega,by omega,by omega,by omega,?_⟩
      rw [actual,ite_eq_right (show ¬j < cut by omega)]
      omega

theorem reachable (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    (∀ i j, actual (optimal n m) i j ≤ lg n + lg m) ∧
    (∀ p, Solves p 0 n 0 m →
      ∃ i j, i < n ∧ j < m ∧ lg n + lg m ≤ actual p i j) := by
  constructor
  · intro i j
    rw [← (optimum n m hn hm).2.1]
    exact bound _ _ _
  · intro p h
    obtain ⟨i,j,_,a,_,b,f⟩ := witness p 0 n 0 m hn hm h
    exact ⟨i,j,by omega,by omega,f⟩

theorem slack :
    let p : Policy := .askX 0 (.askY 0 (.answer 2 3) (.answer 4 5)) (.answer 0 0)
    Solves p 0 1 0 1 ∧ actual p 0 0 = 1 ∧ depth p = 2 := by
  refine ⟨?_,rfl,rfl⟩
  intro i j _ a _ b
  have x : i = 0 := by omega
  have y : j = 0 := by omega
  subst i; subst j
  rfl
end Path59
#print axioms Path59.bound
#print axioms Path59.witness
#print axioms Path59.reachable
#print axioms Path59.slack
