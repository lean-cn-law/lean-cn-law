namespace Post
open Certificate
def observe (w : Bool → Bool) (i : Bool) := w i
def both (w : Bool → Bool) := some (w true && w false)

-- A complete catalogue of independently readable premises, all worlds possible.
theorem conjunctiveCert (w : Bool → Bool) (s : Bool → Prop) :
    solves (fun _ => True) observe both w s ↔
      (∀ i, s i) ∨ ∃ i, s i ∧ w i = false := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have pos (i : Bool) (a : s i) : w i = true := by
      cases b : w i
      · exact False.elim (hn (.inr ⟨i,a,b⟩))
      · rfl
    have yes := h (fun _ => true) trivial (fun i a => (pos i a).symm)
    apply hn
    left
    intro j
    apply Classical.byContradiction
    intro no
    have other := h (fun i => decide (i ≠ j)) trivial (by
      intro i hi
      have ne : i ≠ j := by intro eq; subst i; contradiction
      simp [observe,ne,pos i hi])
    have impossible := other.trans yes.symm
    cases j <;> simp [both] at impossible
  · intro fixed v _ same
    unfold observe at same
    rcases fixed with all | ⟨i,seen,neg⟩
    · simp [both,same true (all _),same false (all _)]
    · have r := (same i seen).trans neg
      cases i <;> simp [both,r,neg]

open CnLaw.Semantics.CriminalCommutationParole
-- true port: credit recorded detention. false port: no recidivist bar.
-- Independent boolean variations are experimental interventions.
def prison (w : Bool → Bool) :=
  paroleStatutoryEligible ⟨.fixedTerm 78,some (if w true then 61 else 20),!(w false),false,false⟩
theorem prisonMatches (w : Bool → Bool) : prison w = both w := by
  unfold prison both
  generalize w true = u
  generalize w false = v
  cases u <;> cases v <;> decide
theorem prisonMinimum (w : Bool → Bool) (s : Bool → Prop) :
    solves (fun _ => True) observe prison w s ↔
      (∀ i, s i) ∨ ∃ i, s i ∧ w i = false := by
  rw [show prison = both from funext prisonMatches]
  exact conjunctiveCert w s

open CnLaw.Semantics.ContractDeposit
def gross (p d : Nat) := receiverDefaultReturnFifthFen p d + excessFifthFen p d
theorem extraReach (p d e : Nat) (hd : p ≤ 5*d) (he : p ≤ 5*e) :
    receiverDefaultReturnFifthFen p d = receiverDefaultReturnFifthFen p e ∧
    (gross p d = gross p e ↔ d = e) := by
  unfold gross receiverDefaultReturnFifthFen excessFifthFen effectiveDepositFifthFen
  omega
theorem D8 :
    effectiveDepositFifthFen 14300000 3000000 = 5 * 2860000 ∧
    receiverDefaultReturnFifthFen 14300000 3000000 = 5 * 5720000 ∧
    excessFifthFen 14300000 3000000 = 5 * 140000 ∧
    gross 14300000 3000000 = 5 * 5860000 := by decide
theorem D4_D17 :
    effectiveDepositFifthFen 3000000 600000 = 5 * 600000 ∧
    effectiveDepositFifthFen 62600000 1000000 = 5 * 1000000 ∧
    receiverDefaultReturnFifthFen 62600000 1000000 - 5 * 1000000 = 5 * 1000000 := by decide

open CnLaw.Semantics.AdministrativePenaltyLimitation
-- Synthetic only. No conversion of calendar years in any judgment.
theorem adminEdge :
    limitationVerdict false false false 1 732 = some false ∧
    limitationVerdictContinuous false false false 1 2 732 = some true ∧
    limitationVerdict false false false 1 731 = some true ∧
    limitationVerdictContinuous false false false 1 2 731 = some true := by decide
end Post

#print axioms Post.conjunctiveCert
#print axioms Post.prisonMatches
#print axioms Post.prisonMinimum
#print axioms Post.extraReach
#print axioms Post.D8
#print axioms Post.D4_D17
#print axioms Post.adminEdge
