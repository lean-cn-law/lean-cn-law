namespace Grid27
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Examples.GuidingCases CnLaw.Interpretation
def num : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * num bs
def report (ms : List Nat) (n : Nat) : List Nat :=
  (List.range (2^n)).map fun d => (ms.filter fun m => (m &&& d) == m).length
def bs := [false,true]
def riskRows : List (Nat × Bool × Bool × Bool) :=
  bs.flatMap fun v =>
  bs.flatMap fun r =>
  bs.flatMap fun a =>
  bs.flatMap fun i =>
  bs.flatMap fun g =>
  [(num [!v,!r,!a,i,g,i || g], selfRiskParticipantOutcome v r a i g == .noLiability,
          Bridge27.blindModel v r a i,Bridge27.blindOracle v r a i)]
def os : List (Option Bool) := [none,some false,some true]
def gcRows : List (Nat × Nat) :=
  os.flatMap fun a =>
  os.flatMap fun b =>
  os.flatMap fun c =>
  os.flatMap fun d =>
  os.flatMap fun e =>
  os.flatMap fun f =>
  let r := route189 ⟨a,b,c,d,e,f⟩
  let z := match r with
    | .outside => 1
    | .missing => 2
    | .breachOnly => 3
    | .benefitEvidenceNeeded => 4
    | .mayConsiderBenefit => 5
  [(num [a != some true,b != some true,c != some false,d != some true,e != some true,f != some true],z)]
def window : AuthorityBasis := ⟨.statutoryText,"control","",some 20210101,some 20220101,""⟩
def sts : List CandidateStatus :=
  [.activeAuthoritative,.admissibleOpen,.unverified,.supersededByAuthority,.counterfactual]
def gateRows : List Nat :=
  sts.flatMap fun s =>
  [20201231,20210101,20220101].flatMap fun date =>
  bs.flatMap fun scope =>
  [num [!s.inCurrentRuleSet,!(window.activeOn date),!scope]]
def rr := riskRows.map (·.1)
def gg := gcRows.map (·.1)
def cd : List Nat := (([Motion.walking,.haltedByCar,.waiting]).flatMap fun m =>
  bs.map fun b => if stopDuty ⟨m,b⟩ then 1 else 0)
theorem sizes : riskRows.length = 32 ∧ gateRows.length = 30 := by decide
theorem singleMasks :
    (report rr 6)[8]? = some 1 ∧ (report rr 6)[32]? = some 1 ∧
    (report rr 6)[40]? = some 2 ∧ (report rr 6)[48]? = some 2 := by decide
#eval "risk:" ++ reprStr rr
#eval "riskOK:" ++ reprStr (riskRows.map fun r => num [r.2.1,r.2.2.1,r.2.2.2])
#eval "benefit:" ++ reprStr gg
#eval "routes:" ++ reprStr (gcRows.map (·.2))
#eval "gate:" ++ reprStr gateRows
#eval "road:" ++ reprStr cd
#eval "riskN:" ++ reprStr (report rr 6)
#eval "benefitN:" ++ reprStr (report gg 6)
#eval "gateN:" ++ reprStr (report gateRows 3)
#eval "ratio:" ++ reprStr ((List.range 101).map fun n =>
  num [isExcessiveLd (13*n) (10*n),isExcessiveLd (13*n+1) (10*n)])
end Grid27

#print axioms Grid27.sizes
#print axioms Grid27.singleMasks
