namespace Law
open CnLaw.Semantics.ContractDeposit
def net (p d l k : Nat) (r : RemedyChoice) :=
  chosenNetReliefFifthFen r (effectiveDepositFifthFen p d) l k
theorem depositAmount (p d : Nat) :
    receiverDefaultReturnFifthFen p d = 2 * min (5*d) p := rfl
theorem capStable (p d e : Nat) (h : p ≤ 5*d) (j : p ≤ 5*e) :
    effectiveDepositFifthFen p d = effectiveDepositFifthFen p e ∧
    receiverDefaultReturnFifthFen p d = receiverDefaultReturnFifthFen p e ∧
    (excessFifthFen p d = excessFifthFen p e ↔ d = e) := by
  unfold receiverDefaultReturnFifthFen excessFifthFen effectiveDepositFifthFen
  omega

-- Vary the legally recognized contractual principal, not the cash paid.
theorem netDelta (p q d l k : Nat) (r : RemedyChoice) :
    net p d l k r ≠ net q d l k r ↔
      r = .deposit ∧ effectiveDepositFifthFen p d ≠ effectiveDepositFifthFen q d ∧
      5*l < max (effectiveDepositFifthFen p d) (effectiveDepositFifthFen q d) := by
  have formula (z : Nat) : depositNetReliefFifthFen z l = max z (5*l) := by
    unfold depositNetReliefFifthFen
    omega
  cases r
  · simp [net,chosenNetReliefFifthFen,formula]
    omega
  · simp [net,chosenNetReliefFifthFen]

theorem splitChange :
    effectiveDepositFifthFen 1000 300 ≠ effectiveDepositFifthFen 1200 300 ∧
    receiverDefaultReturnFifthFen 1000 300 ≠ receiverDefaultReturnFifthFen 1200 300 ∧
    net 1000 300 260 0 .deposit = net 1200 300 260 0 .deposit ∧
    net 1000 300 0 0 .deposit ≠ net 1200 300 0 0 .deposit := by decide

open CnLaw.Semantics.AdministrativePenaltyLimitation
theorem movedStart (a b : Bool) (start finish disc : Nat)
    (s : start ≤ finish) (d : start < disc) :
    let window := if a && b then 1825 else 730
    limitationVerdict false a b start disc ≠
        limitationVerdictContinuous false a b start finish disc ↔
      start+window < disc ∧ disc ≤ finish+window := by
  dsimp only
  unfold limitationVerdict limitationVerdictContinuous
  simp only [Bool.false_eq_true,ite_false,Nat.not_lt.mpr s,Nat.not_le.mpr d]
  split <;> split <;> simp_all <;> omega
theorem specialLaw (a b : Bool) (start finish disc : Nat) :
    limitationVerdict true a b start disc = none ∧
    limitationVerdictContinuous true a b start finish disc = none := by simp [limitationVerdict,limitationVerdictContinuous]

theorem ruleSwitch (old n : Nat) (changed : Bool) :
    applicableRule changed old (some n) = .new ↔ changed = true ∧ n < old := by
  simp [applicableRule,newRuleLenient]

open CnLaw.Semantics.CriminalCommutationParole CnLaw.Semantics.CriminalRecidivism
theorem paroleBridge (p : Pair) (e : Execution) (k : Nat) (i : ParoleInput) (r : Bool)
    (h : recidivist p e k = some r) :
    parole p e k i = paroleStatutoryEligible {i with isRecidivist := r} := by
  simp [parole,h]
theorem unknown (p : Pair) (e : Execution) (k : Nat) (i : ParoleInput)
    (h : recidivist p e k = none) : parole p e k i = none := by
  simp [parole,h]

def gate (m s : Nat) (violent approval repeatFlag : Bool) :=
  paroleStatutoryEligible ⟨.fixedTerm m,some s,repeatFlag,violent,approval⟩
theorem paroleDelta (m s : Nat) (violent approval : Bool) :
    gate m s violent approval false ≠ gate m s violent approval true ↔
      activeFixedTerm m s ∧ ¬(violent = true ∧ 120 ≤ m) ∧ (approval = true ∨ m ≤ 2*s) := by
  by_cases a : activeFixedTerm m s
  · cases violent <;> cases approval <;> by_cases b : 120 ≤ m <;> by_cases t : m ≤ 2*s <;>
      simp [gate,paroleStatutoryEligible,isParoleAbsolutelyBarred,a,b,t] <;> omega
  · simp [gate,paroleStatutoryEligible,a]

theorem downstream (p q : Pair) (e : Execution) (k m s : Nat) (v a : Bool)
    (lo : recidivist p e k = some false) (hi : recidivist q e k = some true) :
    let i : ParoleInput := ⟨.fixedTerm m,some s,false,v,a⟩
    parole p e k i ≠ parole q e k i ↔
      activeFixedTerm m s ∧ ¬(v = true ∧ 120 ≤ m) ∧ (a = true ∨ m ≤ 2*s) := by
  dsimp only
  rw [paroleBridge _ _ _ _ _ lo,paroleBridge _ _ _ _ _ hi]
  exact paroleDelta m s v a

def sampleCrime (age : Nat) : Pair :=
  ⟨⟨age,true,none⟩,⟨30,true,none⟩,.fixed,.fixed⟩
def testParole (age m s : Nat) (v : Bool) :=
  parole (sampleCrime age) (.completed 1) 0 ⟨.fixedTerm m,some s,false,v,false⟩
theorem cascade :
    recidivist (sampleCrime 17) (.completed 1) 0 = some false ∧
    recidivist (sampleCrime 18) (.completed 1) 0 = some true ∧
    testParole 17 48 24 false = some true ∧ testParole 18 48 24 false = some false ∧
    testParole 17 48 23 false = testParole 18 48 23 false ∧
    testParole 17 120 60 true = testParole 18 120 60 true := by decide
end Law

#print axioms Law.depositAmount
#print axioms Law.capStable
#print axioms Law.netDelta
#print axioms Law.splitChange
#print axioms Law.movedStart
#print axioms Law.specialLaw
#print axioms Law.ruleSwitch
#print axioms Law.paroleBridge
#print axioms Law.unknown
#print axioms Law.paroleDelta
#print axioms Law.downstream
#print axioms Law.cascade
