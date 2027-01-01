import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第五十九条：脱贫地区帮扶与防止返贫机制

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第五十九条分两款：

第一款：各级人民政府应当采取措施增强脱贫地区内生发展能力，建立农村低收入人口、欠发达地区帮扶长效机制，持续推进脱贫地区发展；建立健全易返贫致贫人口动态监测预警和帮扶机制，实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接。

第二款：国家加大对革命老区、民族地区、边疆地区实施乡村振兴战略的支持力度。

本模块按款分别建模：第1款五项任务合取；第2款按三类地区支持力度加大三项合取。
本模块不认定立法缺陷；各项任务是否履行及地区类别，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 采取措施增强脱贫地区内生发展能力。 -/
  takesMeasuresToEnhanceEndogenousDevelopmentCapacityOfFormerlyImpoverishedAreas : FactStatus
  /-- 建立农村低收入人口、欠发达地区帮扶长效机制。 -/
  establishesLongTermAssistanceMechanismForLowIncomeRuralPopulationAndUnderdevelopedAreas : FactStatus
  /-- 持续推进脱贫地区发展。 -/
  continuouslyPromotesDevelopmentOfFormerlyImpoverishedAreas : FactStatus
  /-- 建立健全易返贫致贫人口动态监测预警和帮扶机制。 -/
  establishesDynamicMonitoringEarlyWarningAndAssistanceMechanismForPopulationAtRiskOfReturningToPoverty : FactStatus
  /-- 实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接。 -/
  achievesEffectiveLinkageBetweenConsolidatingPovertyAlleviationAchievementsAndRuralRevitalization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 59 "1"
       "各级人民政府应当采取措施增强脱贫地区内生发展能力，建立农村低收入人口、欠发达地区帮扶长效机制，持续推进脱贫地区发展；建立健全易返贫致贫人口动态监测预警和帮扶机制，实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接。"
     methods := [.literal]
     conclusion := "第59条第1款五项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第59条第1款五项任务：脱贫地区、农村低收入人口、欠发达地区、易返贫致贫人口的认定及“有效衔接”的判断由外部事实或有权解释核定；“各级人民政府”为责任主体，不另作主体类型门控。"
     externalFacts := ["是否采取措施增强脱贫地区内生发展能力", "是否建立农村低收入人口、欠发达地区帮扶长效机制", "是否持续推进脱贫地区发展", "是否建立健全易返贫致贫人口动态监测预警和帮扶机制", "是否实现巩固拓展脱贫攻坚成果同乡村振兴有效衔接"] },
   fun f =>
     ((f.takesMeasuresToEnhanceEndogenousDevelopmentCapacityOfFormerlyImpoverishedAreas.and
        f.establishesLongTermAssistanceMechanismForLowIncomeRuralPopulationAndUnderdevelopedAreas).and
        f.continuouslyPromotesDevelopmentOfFormerlyImpoverishedAreas).and
        (f.establishesDynamicMonitoringEarlyWarningAndAssistanceMechanismForPopulationAtRiskOfReturningToPoverty.and
          f.achievesEffectiveLinkageBetweenConsolidatingPovertyAlleviationAchievementsAndRuralRevitalization)⟩

theorem art59_paragraph1_iff (f : Paragraph1Facts) :
    art59Paragraph1.expected f = .established ↔
      (f.takesMeasuresToEnhanceEndogenousDevelopmentCapacityOfFormerlyImpoverishedAreas = .established ∧
        f.establishesLongTermAssistanceMechanismForLowIncomeRuralPopulationAndUnderdevelopedAreas = .established ∧
        f.continuouslyPromotesDevelopmentOfFormerlyImpoverishedAreas = .established ∧
        f.establishesDynamicMonitoringEarlyWarningAndAssistanceMechanismForPopulationAtRiskOfReturningToPoverty = .established ∧
        f.achievesEffectiveLinkageBetweenConsolidatingPovertyAlleviationAchievementsAndRuralRevitalization = .established) := by
  unfold art59Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art59_paragraph1_negated_iff (f : Paragraph1Facts) :
    art59Paragraph1.expected f = .negated ↔
      (f.takesMeasuresToEnhanceEndogenousDevelopmentCapacityOfFormerlyImpoverishedAreas = .negated ∨
        f.establishesLongTermAssistanceMechanismForLowIncomeRuralPopulationAndUnderdevelopedAreas = .negated ∨
        f.continuouslyPromotesDevelopmentOfFormerlyImpoverishedAreas = .negated ∨
        f.establishesDynamicMonitoringEarlyWarningAndAssistanceMechanismForPopulationAtRiskOfReturningToPoverty = .negated ∨
        f.achievesEffectiveLinkageBetweenConsolidatingPovertyAlleviationAchievementsAndRuralRevitalization = .negated) := by
  unfold art59Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art59_paragraph1_edges :
    art59Paragraph1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art59Paragraph1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art59Paragraph1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art59Paragraph1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art59Paragraph1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art59Paragraph1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art59Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 加大对革命老区实施乡村振兴战略的支持力度。 -/
  increasesSupportForRuralRevitalizationInOldRevolutionaryAreas : FactStatus
  /-- 加大对民族地区实施乡村振兴战略的支持力度。 -/
  increasesSupportForRuralRevitalizationInEthnicMinorityAreas : FactStatus
  /-- 加大对边疆地区实施乡村振兴战略的支持力度。 -/
  increasesSupportForRuralRevitalizationInBorderAreas : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 59 "2"
       "国家加大对革命老区、民族地区、边疆地区实施乡村振兴战略的支持力度。"
     methods := [.literal]
     conclusion := "第59条第2款对革命老区、民族地区、边疆地区支持力度均加大的，第2款要求成立；任一类地区支持力度未加大的不成立。"
     scopeNote := "只核第59条第2款三类地区支持力度加大：革命老区、民族地区、边疆地区的范围及支持力度的认定由外部事实或有权解释核定；列为三类并列要求，不排除国家差异化支持政策。"
     externalFacts := ["是否加大对革命老区实施乡村振兴战略的支持力度", "是否加大对民族地区实施乡村振兴战略的支持力度", "是否加大对边疆地区实施乡村振兴战略的支持力度"] },
   fun f =>
     (f.increasesSupportForRuralRevitalizationInOldRevolutionaryAreas.and
        f.increasesSupportForRuralRevitalizationInEthnicMinorityAreas).and
        f.increasesSupportForRuralRevitalizationInBorderAreas⟩

theorem art59_paragraph2_iff (f : Paragraph2Facts) :
    art59Paragraph2.expected f = .established ↔
      (f.increasesSupportForRuralRevitalizationInOldRevolutionaryAreas = .established ∧
        f.increasesSupportForRuralRevitalizationInEthnicMinorityAreas = .established ∧
        f.increasesSupportForRuralRevitalizationInBorderAreas = .established) := by
  unfold art59Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art59_paragraph2_negated_iff (f : Paragraph2Facts) :
    art59Paragraph2.expected f = .negated ↔
      (f.increasesSupportForRuralRevitalizationInOldRevolutionaryAreas = .negated ∨
        f.increasesSupportForRuralRevitalizationInEthnicMinorityAreas = .negated ∨
        f.increasesSupportForRuralRevitalizationInBorderAreas = .negated) := by
  unfold art59Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art59_paragraph2_edges :
    art59Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art59Paragraph2.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art59Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art59Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art59Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art59Paragraph1.reading.source.provision.article.base,
        art59Paragraph1.reading.source.provision.paragraph),
     (art59Paragraph2.reading.source.provision.article.base,
        art59Paragraph2.reading.source.provision.paragraph)] =
      [(59, "1"), (59, "2")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation
