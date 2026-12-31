import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国体育法》第一百一十二条：违规舞弊责任与赛事赌博查处

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十二条：

运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。

利用体育赛事从事赌博活动的，由公安机关依法查处。

本模块分两段核验第112条：
- 第1款：违规舞弊处理 ∧ 情节严重纳入限制禁止名单；违法所得没收与一万元以上十万元以下罚款（按分精确检验，有条件适用）。
- 第2款：利用体育赛事从事赌博活动的，由公安机关依法查处。
-/

namespace CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability

open CnLaw CnLaw.Organization
open CnLaw.Semantics.FixedFine

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 112, "1"⟩
  quotation := "运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 112, "2"⟩
  quotation := "利用体育赛事从事赌博活动的，由公安机关依法查处。"

@[legal_model] structure MisconductLiabilityFacts where
  /-- 运动员、教练员、裁判员违反本法规定。 -/
  athleteCoachOrRefereeViolatesLaw : FactStatus
  /-- 有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为。 -/
  commitsMisconductViolatingEthicsAndRules : FactStatus
  /-- 由体育组织按照有关规定给予处理。 -/
  handledBySportsOrganizationPerRelevantProvisions : FactStatus
  /-- 情节严重、社会影响恶劣，由县级以上体育行政部门纳入限制、禁止名单。 -/
  seriousAndBadSocialImpactIncludedInRestrictedList : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112MisconductLiability :
    LegalModel (MisconductLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     conclusion := "运动员、教练员、裁判员违反本法规定 ∧ 有违规舞弊行为 ∧ 体育组织依规处理 ∧ 情节严重社会影响恶劣纳入限制禁止名单的，第112条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第112条第1款四要件：违规舞弊行为与情节严重的认定由外部事实或有权解释核定；违法所得没收与罚款另由 art112Penalty 按分检验。"
     externalFacts := ["是否运动员、教练员、裁判员违反本法规定，是否有违反体育道德和体育赛事规则弄虚作假营私舞弊等行为，是否由体育组织按照有关规定给予处理，是否情节严重社会影响恶劣并纳入限制禁止名单。"] },
   fun f =>
     ((f.athleteCoachOrRefereeViolatesLaw.and
        f.commitsMisconductViolatingEthicsAndRules).and
        f.handledBySportsOrganizationPerRelevantProvisions).and
        f.seriousAndBadSocialImpactIncludedInRestrictedList⟩

theorem art112_misconduct_liability_iff (f : MisconductLiabilityFacts) :
    art112MisconductLiability.expected f = .established ↔
      (f.athleteCoachOrRefereeViolatesLaw = .established ∧
        f.commitsMisconductViolatingEthicsAndRules = .established ∧
        f.handledBySportsOrganizationPerRelevantProvisions = .established ∧
        f.seriousAndBadSocialImpactIncludedInRestrictedList = .established) := by
  unfold art112MisconductLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art112_misconduct_liability_negated_iff (f : MisconductLiabilityFacts) :
    art112MisconductLiability.expected f = .negated ↔
      (f.athleteCoachOrRefereeViolatesLaw = .negated ∨
        f.commitsMisconductViolatingEthicsAndRules = .negated ∨
        f.handledBySportsOrganizationPerRelevantProvisions = .negated ∨
        f.seriousAndBadSocialImpactIncludedInRestrictedList = .negated) := by
  unfold art112MisconductLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art112_misconduct_liability_edges :
    art112MisconductLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art112MisconductLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art112MisconductLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art112MisconductLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-- 有违法所得的，没收违法所得，并处一万元以上十万元以下罚款。罚款按分表示，区间含两端。 -/
@[legal_model] def art112Penalty (proceeds confiscated : FactStatus) (fineFen : Nat) :
    FactStatus × FactStatus :=
  (proceeds.and confiscated,
   proceeds.and (.ofBool (accepts (.band false 10000 100000) fineFen)))

@[legal_model] def art112PenaltyBinding :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus × FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "有违法所得的，没收违法所得，并处一万元以上十万元以下罚款。"
     scopeNote := "违法所得没收与罚款各有独立条件；罚款按分检查区间，零表示省略罚款，不选择具体裁量值。"
     assumptions := ["一万元=1000000分，十万元=10000000分，含两端。"]
     externalFacts := ["有无违法所得、是否没收及罚款金额。"] }, art112Penalty⟩

@[legal_auxiliary "converts fine band acceptance to fen interval"]
private theorem accepts_art112 (n : Nat) :
    accepts (.band false 10000 100000) n = true ↔
      0 < n ∧ 1000000 ≤ n ∧ n ≤ 10000000 := by
  rw [accepts_band]
  constructor
  · rintro (hzero | ⟨hlo, hhi⟩)
    · exact False.elim (Bool.false_ne_true hzero.2)
    · exact ⟨by omega, by omega, hhi⟩
  · rintro ⟨_, hlo, hhi⟩
    exact Or.inr ⟨by omega, hhi⟩

theorem art112_penalty_iff (p c : FactStatus) (n : Nat) :
    ((art112Penalty p c n).1 = .established ↔ p = .established ∧ c = .established) ∧
    ((art112Penalty p c n).2 = .established ↔ p = .established ∧ 0 < n ∧ 1000000 ≤ n ∧ n ≤ 10000000) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  have ha := accepts_art112 n
  constructor
  · simp [art112Penalty, FactStatus.and_eq_established_iff]
  · simp [art112Penalty, FactStatus.and_eq_established_iff, hb, ha]

open FactStatus in
-- 罚款区间端点与相邻值：一百万元界线按分。
example :
    (art112Penalty established negated 0).1 = negated ∧
    (art112Penalty established established 0).1 = established ∧
    (art112Penalty established established 0).2 = negated ∧
    (art112Penalty established established 999999).2 = negated ∧
    (art112Penalty established established 1000000).2 = established ∧
    (art112Penalty established established 10000000).2 = established ∧
    (art112Penalty established established 10000001).2 = negated ∧
    (art112Penalty undetermined negated 5000000).2 = undetermined := by decide

@[legal_model] structure GamblingLiabilityFacts where
  /-- 利用体育赛事从事赌博活动。 -/
  usesSportsEventsForGambling : FactStatus
  /-- 由公安机关依法查处。 -/
  publicSecurityInvestigatesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112GamblingLiability :
    LegalModel (GamblingLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "利用体育赛事从事赌博活动 ∧ 由公安机关依法查处的，第112条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第112条第2款两要件：利用体育赛事赌博与公安机关查处的认定由外部事实或有权解释核定。"
     externalFacts := ["是否利用体育赛事从事赌博活动，是否由公安机关依法查处。"] },
   fun f =>
     f.usesSportsEventsForGambling.and
       f.publicSecurityInvestigatesPerLaw⟩

theorem art112_gambling_liability_iff (f : GamblingLiabilityFacts) :
    art112GamblingLiability.expected f = .established ↔
      (f.usesSportsEventsForGambling = .established ∧
        f.publicSecurityInvestigatesPerLaw = .established) := by
  unfold art112GamblingLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art112_gambling_liability_negated_iff (f : GamblingLiabilityFacts) :
    art112GamblingLiability.expected f = .negated ↔
      (f.usesSportsEventsForGambling = .negated ∨
        f.publicSecurityInvestigatesPerLaw = .negated) := by
  unfold art112GamblingLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_gambling_liability_edges :
    art112GamblingLiability.expected ⟨.established, .established⟩ = .established ∧
    art112GamblingLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art112GamblingLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art112GamblingLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art112MisconductLiability.reading.source.provision.article.base,
        art112MisconductLiability.reading.source.provision.paragraph),
     (art112GamblingLiability.reading.source.provision.article.base,
        art112GamblingLiability.reading.source.provision.paragraph),
     (art112PenaltyBinding.reading.source.provision.article.base,
        art112PenaltyBinding.reading.source.provision.paragraph)] =
      [(112, "1"), (112, "2"), (112, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability
