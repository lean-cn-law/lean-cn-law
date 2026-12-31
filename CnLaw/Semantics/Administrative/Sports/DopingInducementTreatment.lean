import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国体育法》第一百一十八条：组织、强迫、欺骗、教唆、引诱及提供兴奋剂的责任

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十八条：

组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。

向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。

本模块分两款核验第118条：
- 第1款：组织、强迫、欺骗、教唆、引诱使用兴奋剂 ∧ 没收 ∧ 直接责任人员四年内禁业 ∧ 情节严重终身禁业。
- 第2款：提供或变相提供兴奋剂 ∧ 没收 ∧ 违法所得没收 ∧ 禁止一定年限直至终身禁业；罚款五万元以上五十万元以下按分精确检验。
-/

namespace CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment

open CnLaw CnLaw.Organization
open CnLaw.Semantics.FixedFine

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 118, "1"⟩
  quotation := "组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 118, "2"⟩
  quotation := "向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。"

@[legal_model] structure OrganizingDopingFacts where
  /-- 组织、强迫、欺骗、教唆、引诱运动员使用兴奋剂。 -/
  organizesForcesDeceivesAbetsOrInducesDoping : FactStatus
  /-- 有权体育行政部门没收非法持有的兴奋剂。 -/
  authoritiesConfiscateIllegalDoping : FactStatus
  /-- 直接负责的主管人员和其他直接责任人员四年内不得从事相关工作。 -/
  responsiblePersonnelBarredFourYears : FactStatus
  /-- 情节严重的，终身不得从事相关工作。 -/
  seriousCircumstancesLifetimeBar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118OrganizingDopingLiability :
    LegalModel (OrganizingDopingFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "组织等行为 ∧ 没收非法兴奋剂 ∧ 直接责任人员四年内禁业 ∧ 情节严重终身禁业的，第118条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第118条第1款四要件：行为、没收、四年内禁业与情节严重终身禁业的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织、强迫、欺骗、教唆、引诱运动员使用兴奋剂，是否没收非法持有的兴奋剂，是否直接责任人员四年内不得从事体育管理与运动员辅助工作，是否情节严重终身不得从事相关工作。"] },
   fun f =>
     ((f.organizesForcesDeceivesAbetsOrInducesDoping.and
        f.authoritiesConfiscateIllegalDoping).and
        f.responsiblePersonnelBarredFourYears).and
        f.seriousCircumstancesLifetimeBar⟩

theorem art118_organizing_doping_liability_iff (f : OrganizingDopingFacts) :
    art118OrganizingDopingLiability.expected f = .established ↔
      (f.organizesForcesDeceivesAbetsOrInducesDoping = .established ∧
        f.authoritiesConfiscateIllegalDoping = .established ∧
        f.responsiblePersonnelBarredFourYears = .established ∧
        f.seriousCircumstancesLifetimeBar = .established) := by
  unfold art118OrganizingDopingLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art118_organizing_doping_liability_negated_iff (f : OrganizingDopingFacts) :
    art118OrganizingDopingLiability.expected f = .negated ↔
      (f.organizesForcesDeceivesAbetsOrInducesDoping = .negated ∨
        f.authoritiesConfiscateIllegalDoping = .negated ∨
        f.responsiblePersonnelBarredFourYears = .negated ∨
        f.seriousCircumstancesLifetimeBar = .negated) := by
  unfold art118OrganizingDopingLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art118_organizing_doping_liability_edges :
    art118OrganizingDopingLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art118OrganizingDopingLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art118OrganizingDopingLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art118OrganizingDopingLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art118OrganizingDopingLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art118OrganizingDopingLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ProvidingDopingFacts where
  /-- 向运动员提供或者变相提供兴奋剂。 -/
  providesOrDisguisedProvidesDoping : FactStatus
  /-- 有权体育行政部门没收非法持有的兴奋剂。 -/
  authoritiesConfiscateIllegalDoping : FactStatus
  /-- 有违法所得的，没收违法所得。 -/
  illegalGainsConfiscated : FactStatus
  /-- 禁止一定年限直至终身从事体育管理工作和运动员辅助工作。 -/
  barredCertainYearsUpToLifetime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118ProvidingDopingLiability :
    LegalModel (ProvidingDopingFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "提供或变相提供兴奋剂 ∧ 没收非法兴奋剂 ∧ 没收违法所得 ∧ 禁止一定年限直至终身禁业的，第118条第2款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第118条第2款四要件：提供行为、没收、违法所得与禁业期限的认定由外部事实或有权解释核定；罚款另由 art118ProvidingPenalty 按分检验。"
     externalFacts := ["是否向运动员提供或变相提供兴奋剂，是否没收非法持有的兴奋剂，是否没收违法所得，是否禁止一定年限直至终身从事相关工作。"] },
   fun f =>
     ((f.providesOrDisguisedProvidesDoping.and
        f.authoritiesConfiscateIllegalDoping).and
        f.illegalGainsConfiscated).and
        f.barredCertainYearsUpToLifetime⟩

theorem art118_providing_doping_liability_iff (f : ProvidingDopingFacts) :
    art118ProvidingDopingLiability.expected f = .established ↔
      (f.providesOrDisguisedProvidesDoping = .established ∧
        f.authoritiesConfiscateIllegalDoping = .established ∧
        f.illegalGainsConfiscated = .established ∧
        f.barredCertainYearsUpToLifetime = .established) := by
  unfold art118ProvidingDopingLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art118_providing_doping_liability_negated_iff (f : ProvidingDopingFacts) :
    art118ProvidingDopingLiability.expected f = .negated ↔
      (f.providesOrDisguisedProvidesDoping = .negated ∨
        f.authoritiesConfiscateIllegalDoping = .negated ∨
        f.illegalGainsConfiscated = .negated ∨
        f.barredCertainYearsUpToLifetime = .negated) := by
  unfold art118ProvidingDopingLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art118_providing_doping_liability_edges :
    art118ProvidingDopingLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art118ProvidingDopingLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art118ProvidingDopingLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art118ProvidingDopingLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art118ProvidingDopingLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art118ProvidingDopingLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-- 第118条第2款罚款：五万元以上五十万元以下，按分表示，含两端。 -/
@[legal_model] def art118ProvidingPenalty (provided confiscated : FactStatus) (fineFen : Nat) :
    FactStatus × FactStatus :=
  (provided.and confiscated,
   provided.and (.ofBool (accepts (.band false 50000 500000) fineFen)))

@[legal_model] def art118ProvidingPenaltyBinding :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus × FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "向运动员提供或变相提供兴奋剂的，没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款。"
     scopeNote := "没收与罚款各有独立条件；罚款按分检查区间，零表示省略罚款，不选择具体裁量值。"
     assumptions := ["五万元=5000000分，五十万元=50000000分，含两端。"]
     externalFacts := ["是否提供或变相提供兴奋剂、是否没收及罚款金额。"] }, art118ProvidingPenalty⟩

@[legal_auxiliary "converts fine band acceptance to fen interval"]
private theorem accepts_art118 (n : Nat) :
    accepts (.band false 50000 500000) n = true ↔
      0 < n ∧ 5000000 ≤ n ∧ n ≤ 50000000 := by
  rw [accepts_band]
  constructor
  · rintro (hzero | ⟨hlo, hhi⟩)
    · exact False.elim (Bool.false_ne_true hzero.2)
    · exact ⟨by omega, by omega, hhi⟩
  · rintro ⟨_, hlo, hhi⟩
    exact Or.inr ⟨by omega, hhi⟩

theorem art118_providing_penalty_iff (p c : FactStatus) (n : Nat) :
    ((art118ProvidingPenalty p c n).1 = .established ↔ p = .established ∧ c = .established) ∧
    ((art118ProvidingPenalty p c n).2 = .established ↔ p = .established ∧ 0 < n ∧ 5000000 ≤ n ∧ n ≤ 50000000) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  have ha := accepts_art118 n
  constructor
  · simp [art118ProvidingPenalty, FactStatus.and_eq_established_iff]
  · simp [art118ProvidingPenalty, FactStatus.and_eq_established_iff, hb, ha]

open FactStatus in
-- 罚款区间端点与相邻值：五万元=5000000分，五十万元=50000000分。
example :
    (art118ProvidingPenalty established negated 0).1 = negated ∧
    (art118ProvidingPenalty established established 0).2 = negated ∧
    (art118ProvidingPenalty established established 4999999).2 = negated ∧
    (art118ProvidingPenalty established established 5000000).2 = established ∧
    (art118ProvidingPenalty established established 50000000).2 = established ∧
    (art118ProvidingPenalty established established 50000001).2 = negated ∧
    (art118ProvidingPenalty undetermined negated 25000000).2 = undetermined := by decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art118OrganizingDopingLiability.reading.source.provision.article.base,
        art118OrganizingDopingLiability.reading.source.provision.paragraph),
     (art118ProvidingDopingLiability.reading.source.provision.article.base,
        art118ProvidingDopingLiability.reading.source.provision.paragraph),
     (art118ProvidingPenaltyBinding.reading.source.provision.article.base,
        art118ProvidingPenaltyBinding.reading.source.provision.paragraph)] =
      [(118, "1"), (118, "2"), (118, "2")] := rfl

end CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment
