import CnLaw.Findings.NationalAudit.CivilCommercial
import CnLaw.Semantics.CivilCommercial.Company.DirectorsOfficersDuties

/-!
复核 01c74559f48c。对照公司法（2023 年修订，2024 年 7 月 1 日施行）第 178 条
已有公历模型与“考验期内也禁任”意见。刑法第 73 条从判决确定日起算考验期限，
第 76、77 条区分顺利期满与撤销。只比较新法施行后判决确定且未撤销的案件。
宣判日、判决确定日和考验期满日不得相互代填。期满日以司法文书核定为准。
-/
namespace CnLaw.Findings.CompanyProbationWindow

open CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Findings.NationalAudit.CivilCommercial
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DirectorsOfficersDuties

structure Review where
  facts : Art178DisqualificationFacts
  finalOn : Option Ymd
  coveredOffense : FactStatus
  noRevocation : FactStatus

/-- 日期不合法或顺序矛盾待核。新法前判决、判决确定前的核查日不参加比较。 -/
def dates (r : Review) : FactStatus :=
  match r.finalOn with
  | none => .undetermined
  | some start =>
    let stop := r.facts.probationCompletionDate
    let day := r.facts.checkDate
    if start.valid && stop.valid && day.valid && start.lt stop then
      FactStatus.ofBool ((Ymd.mk 2024 7 1).le start && start.le day)
    else .undetermined

def scope (r : Review) : FactStatus :=
  FactStatus.all [dates r, r.coveredOffense, r.facts.wasSentencedToProbation, r.noRevocation]

/-- 只在比较域内使用。任命无效针对核查当日拟作的任命。
    任中解除另问任职期间是否出现这一事由，不追溯既往任命。 -/
def extended (f : Art178DisqualificationFacts) : Art178Outcome :=
  let disq := (art178Evaluate f).disqualified.or
    (FactStatus.ofBool (f.checkDate.lt f.probationCompletionDate))
  ⟨disq, disq, f.alreadyInOffice.and disq⟩

def replay (r : Review) : Option (Art178Outcome × Art178Outcome) :=
  if scope r = .established then some (art178Evaluate r.facts, extended r.facts) else none

def inPeriod : Candidate Review :=
  { id := "company-probation-during-term"
    provisionId := "公司法第178条第1款第2项"
    methods := [.systematic, .purposive]
    basis := ⟨.doctrinalOpinion, "缓刑考验期内禁任的体系解释意见", "复核线索 01c74559f48c",
      none, none, "结合刑法第73、76、77条。期满后沿用现有公司法公历模型。"⟩
    status := .unverified
    applies := fun r => scope r = .established
    holds := fun r => (extended r.facts).disqualified = .established }

theorem valid_dates_iff (r : Review) :
    dates r = .established ↔
      ∃ start, r.finalOn = some start ∧ start.valid = true ∧
        r.facts.probationCompletionDate.valid = true ∧ r.facts.checkDate.valid = true ∧
        start.lt r.facts.probationCompletionDate = true ∧
        (Ymd.mk 2024 7 1).le start = true ∧ start.le r.facts.checkDate = true := by
  cases h : r.finalOn with
  | none => simp [dates, h]
  | some start =>
    simp [dates, h, FactStatus.ofBool]
    split <;> simp_all <;> grind

theorem scope_iff (r : Review) :
    (scope r = .established ↔ dates r = .established ∧ r.coveredOffense = .established ∧
      r.facts.wasSentencedToProbation = .established ∧ r.noRevocation = .established) ∧
    (scope r = .negated ↔ dates r = .negated ∨ r.coveredOffense = .negated ∨
      r.facts.wasSentencedToProbation = .negated ∨ r.noRevocation = .negated) := by
  simp [scope, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem pending_scope_iff (r : Review) :
    scope r = .undetermined ↔
      (∀ s ∈ [dates r, r.coveredOffense, r.facts.wasSentencedToProbation, r.noRevocation],
        s ≠ .negated) ∧
      (∃ s ∈ [dates r, r.coveredOffense, r.facts.wasSentencedToProbation, r.noRevocation],
        s = .undetermined) :=
  FactStatus.all_eq_undetermined_iff _

theorem no_result_iff (r : Review) :
    replay r = none ↔ dates r ≠ .established ∨ r.coveredOffense ≠ .established ∨
      r.facts.wasSentencedToProbation ≠ .established ∨ r.noRevocation ≠ .established := by
  simp only [replay]
  split <;> simp_all [(scope_iff r).1] <;> grind

theorem candidate_not_current (day : Nat) (r : Review) : ¬ inPeriod.eligibleAt day r := by
  intro h
  exact Bool.false_ne_true h.1

/-- 在原模型已经给出禁任结论时，额外事由不会改变任何一项输出。 -/
theorem masked (f : Art178DisqualificationFacts) (h : (art178Evaluate f).disqualified = .established) :
    extended f = art178Evaluate f := by
  unfold extended
  rw [h, FactStatus.established_or, ← h]
  rfl

theorem post_term (f : Art178DisqualificationFacts) (h : f.checkDate.lt f.probationCompletionDate = false) :
    extended f = art178Evaluate f := by
  unfold extended
  rw [h, show FactStatus.ofBool false = .negated from rfl, FactStatus.or_negated]
  rfl

/-- 任职期间出现事由与拟任命无效两项单独检验。 -/
theorem during (f : Art178DisqualificationFacts) (h : f.checkDate.lt f.probationCompletionDate = true) :
    extended f = ⟨.established, .established, f.alreadyInOffice⟩ := by
  simp [extended, h, FactStatus.ofBool, FactStatus.or_established, FactStatus.and_established]

theorem difference_iff (r : Review) :
    (∃ a b, replay r = some (a, b) ∧ a ≠ b) ↔
      scope r = .established ∧ r.facts.checkDate.lt r.facts.probationCompletionDate = true ∧
      (art178Evaluate r.facts).disqualified ≠ .established := by
  by_cases hs : scope r = .established
  · cases h : r.facts.checkDate.lt r.facts.probationCompletionDate with
    | false => simp [replay, hs, post_term r.facts h]
    | true =>
      constructor
      · rintro ⟨a, b, hab, hne⟩
        refine ⟨hs, rfl, fun he => hne ?_⟩
        simp [replay, hs, masked r.facts he] at hab
        exact hab.1.symm.trans hab.2
      · rintro ⟨_, _, hne⟩
        refine ⟨art178Evaluate r.facts, extended r.facts, by simp [replay, hs], fun he => hne ?_⟩
        rw [he, during r.facts h]
  · simp [replay, hs]

theorem removal_change_iff (f : Art178DisqualificationFacts)
    (h : f.checkDate.lt f.probationCompletionDate = true) :
    ((extended f).mustRemoveFromOffice = .established ∧
      (art178Evaluate f).mustRemoveFromOffice ≠ .established) ↔
      f.alreadyInOffice = .established ∧ (art178Evaluate f).disqualified ≠ .established := by
  rw [during f h]
  change (f.alreadyInOffice = .established ∧
    f.alreadyInOffice.and (art178Evaluate f).disqualified ≠ .established) ↔ _
  rw [Ne, FactStatus.and_eq_established_iff]
  grind

/-- 五年期分支只留给独立的事由，不拿缓刑考验期满日替代实刑执行期满日。 -/
def sample (day : Ymd) (incumbent : FactStatus) : Review :=
  { finalOn := some ⟨2024, 9, 1⟩
    coveredOffense := .established
    noRevocation := .established
    facts := {
      checkDate := day, alreadyInOffice := incumbent, wasSentencedToProbation := .established
      probationCompletionDate := ⟨2028, 8, 31⟩
      lacksOrLimitedCivilCapacity := .negated, hasEconomicOrPoliticalRightsSentence := .negated
      sentenceCompletionDate := ⟨0, 0, 0⟩
      personallyLiableForBankruptcy := .negated, bankruptcyLiquidationEndDate := ⟨0, 0, 0⟩
      legalRepLiableForRevocationOrClosure := .negated, revocationOrClosureDate := ⟨0, 0, 0⟩
      listedAsDishonestJudgmentDebtor := .negated } }

theorem change_at_finality (i : FactStatus) :
    replay (sample ⟨2024, 8, 31⟩ i) = none ∧
    replay (sample ⟨2024, 9, 1⟩ i) =
      some (⟨.negated, .negated, .negated⟩, ⟨.established, .established, i⟩) ∧
    replay (sample ⟨2028, 8, 30⟩ i) =
      some (⟨.negated, .negated, .negated⟩, ⟨.established, .established, i⟩) := by
  cases i <;> decide +kernel

/-- 初筛工具以整数年为步长。二周年当日需另查公历模型的闭端点。 -/
theorem second_anniversary :
    let b : Art178Outcome := ⟨.established, .established, .established⟩
    let n : Art178Outcome := ⟨.negated, .negated, .negated⟩
    companyArt178ProbationBannedLiteral 2028 2030 = false ∧
    replay (sample ⟨2028, 8, 31⟩ .established) = some (b, b) ∧
    replay (sample ⟨2030, 8, 31⟩ .established) = some (b, b) ∧
    replay (sample ⟨2030, 9, 1⟩ .established) = some (n, n) := by
  decide +kernel

theorem controls :
    let r := sample ⟨2025, 1, 1⟩ .negated
    let f := { r.facts with listedAsDishonestJudgmentDebtor := FactStatus.established }
    scope { r with finalOn := none } = .undetermined ∧
    scope { r with noRevocation := .undetermined } = .undetermined ∧
    scope { r with noRevocation := .negated } = .negated ∧
    scope { r with coveredOffense := .negated } = .negated ∧
    scope (sample ⟨2025, 2, 29⟩ .established) = .undetermined ∧
    scope { r with finalOn := some ⟨2028, 9, 1⟩ } = .undetermined ∧
    replay { r with facts := f } = some (art178Evaluate f, art178Evaluate f) := by
  decide +kernel

end CnLaw.Findings.CompanyProbationWindow
