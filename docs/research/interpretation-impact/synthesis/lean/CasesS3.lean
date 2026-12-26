import CaseRows
import Qualification
import RawBridge

/- Numeric and relational checks on manually transcribed public facts.
   Branch counterexamples use artificial IDs and never invent a case roster. -/
namespace S3Examples
open RuleGauge RuleGauge.Contest S2Route S3Qual

-- WH, conditional on clearance, procedure/result, positive impact,
-- the signed-unperformed phase and the authority's count shortfall.
theorem shortfall (e : Evidence) (s : Subject) (i : Impact)
    (a : Alternatives) (loss : Bool) (g : clearFor e)
    (hs : s = .procedure ∨ s = .result) (hi : i ≠ .none)
    (small : a.counted.length < a.threshold) :
    dispose e s .signed i a loss = .upheld .rescindRestart := by
  have denied : a.replace = false := by
    exact Bool.eq_false_iff.mpr (fun x =>
      Nat.not_le.mpr small (((eligible a).mp x).1.2))
  apply (gate_iff ..).mpr
  rcases hs with z|z <;> subst s <;>
    exact ⟨g,by simp [resolve,hi,denied,outcome]⟩

-- A common responsible person is an input found by the authority.
-- The two fictional suppliers can be individually eligible nonetheless.
def basicParty (i h : Nat) : Route.Supplier :=
  ⟨i,h,[],false,true,true,true,true,true,true,true,true,none,[]⟩

theorem pair_not_scalar :
    let a := basicParty 1 11
    let b := basicParty 2 11
    a.basic 20221017 = true ∧ b.basic 20221017 = true ∧
    Party.contractClear false [.single a,.single b] = false ∧
    Party.contractClear false [.single a] = true ∧
    Party.contractClear false [.single b] = true := by decide

-- TH: this is only the express veto, not full evaluation/ranking.
def blocked (linked : Bool) (first x : Nat) := linked && (first == x)

theorem veto_delta (linked : Bool) (a b x : Nat) :
    blocked linked a x ≠ blocked linked b x ↔
      linked = true ∧ a ≠ b ∧ (a = x ∨ b = x) := by
  cases linked <;> by_cases l : a = x <;> by_cases r : b = x <;>
    simp [blocked,l,r] <;> grind

-- Labels 1 and 2 are the old and new first-place supplier in lot one.
-- The role veto changes for these two only. A score revision can move others.
theorem two_lots :
    blocked true 1 1 = true ∧ blocked true 2 1 = false ∧
    blocked true 1 2 = false ∧ blocked true 2 2 = true ∧
    blocked true 1 3 = blocked true 2 3 ∧ blocked false 1 1 = blocked false 2 1 := by
  decide

-- FJ: hundredths of a point. Later evidence concerns authenticity, not
-- merely the initial loss of score.
theorem score_only : 9293 - 150 = (9143 : Nat) ∧ 9143 > (8593 : Nat) ∧
    8593 > (7994 : Nat) := by decide

theorem positive_count_not_selection :
    let a : Alternatives := ⟨[1,2,3,4],3,1,[1,2],[1]⟩
    let b : Alternatives := {a with recommended := [1]}
    let e : Evidence := {findings := some true}
    a.counted = b.counted ∧ a.meets = true ∧
      dispose e .result .named .possible a false = .upheld .invalidateReplace ∧
      dispose e .result .named .possible b false = .upheld .invalidateRestart ∧
      dispose e .result .named .none a false = .upheld .continueProcess := by
  decide

-- JJ: roles 1,2,3,4 are respectively the first, the original second,
-- the third and the revised second. Compare the rank projection alone.
theorem second_slot :
    let old := [1,2,3]
    let now := [1,4,3]
    old.head? = now.head? ∧ old[1]? ≠ now[1]? ∧ old[2]? = now[2]? := by decide

-- HKM: amounts are integer fen. The project is common, not the lot.
theorem lot_amount : 182680000 - 170500000 = (12180000 : Nat) ∧
    927990000 ≠ (170500000 : Nat) ∧ (4,14) ≠ ((4,24) : Nat × Nat) := by decide

-- GX: only a time-order stress test with synthetic days. No exact start
-- or end date is supplied by the bulletin. An unrelated older bar survives.
def ban : Bar := ⟨7,10,20⟩
theorem time_separation :
    let s := basicParty 7 11
    atDate ban s 9 = true ∧ atDate ban s 10 = false ∧ atDate ban s 19 = false ∧
    atDate ban s 20 = true ∧ atDate ban (basicParty 8 11) 10 = true ∧
    atDate ban {s with barredUntil := some 30} 20 = false ∧
    ({s with barredUntil := some 20}).basic 9 = false := by decide

-- The old and current provisions are separate inputs, not an instruction
-- to apply the later exception to the 2019 case.
theorem version_guard :
    S3Decision.sameBasisBar .old28 true true true true = true ∧
    S3Decision.sameBasisBar .new64 true true true true = false ∧
    S3Decision.sameBasisBar .new64 false false true true = false := by decide

end S3Examples
