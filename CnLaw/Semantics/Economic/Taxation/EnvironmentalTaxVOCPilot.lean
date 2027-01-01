import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十七条：挥发性有机物环境保护税试点

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十七条分三款：

第一款：国务院根据国民经济和社会发展以及环境保护需要，对直接向环境排放本法所附《应税污染物和当量值表》规定以外的挥发性有机物的企业事业单位和其他生产经营者开展征收环境保护税试点工作。试点实施办法由国务院制定，报全国人民代表大会常务委员会备案。

第二款：国务院及其有关部门应当根据挥发性有机物的特点，合理设定征税范围和税额幅度，完善监测技术和排放量计算方法，加强工作协同，加快推进试点工作。

第三款：国务院自试点实施办法施行之日起五年内，就征收挥发性有机物环境保护税试点情况向全国人民代表大会常务委员会报告，并提出修改法律的建议。

本模块按款分别建模：
- 第1款：国务院开展试点 ∧ 试点实施办法由国务院制定 ∧ 报全国人大常委会备案三项合取。
- 第2款：合理设定征税范围和税额幅度 ∧ 完善监测技术和排放量计算方法 ∧ 加强工作协同 ∧ 加快推进试点四项合取。
- 第3款：自试点实施办法施行之日起 `yearsSincePilotMeasuresEffective ≤ 5`（精确 Nat，临界值 5）∧ 向全国人大常委会报告试点情况 ∧ 提出修改法律建议三项合取。

本模块不认定立法缺陷；挥发性有机物范围、试点开展、报告内容与法律修改建议，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 国务院开展征收环境保护税试点工作。 -/
  stateCouncilConductsEnvironmentalProtectionTaxPilot : FactStatus
  /-- 试点实施办法由国务院制定。 -/
  pilotImplementationMeasuresFormulatedByStateCouncil : FactStatus
  /-- 试点实施办法报全国人民代表大会常务委员会备案。 -/
  pilotImplementationMeasuresFiledWithNPCStandingCommittee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 27 "1"
       "国务院根据国民经济和社会发展以及环境保护需要，对直接向环境排放本法所附《应税污染物和当量值表》规定以外的挥发性有机物的企业事业单位和其他生产经营者开展征收环境保护税试点工作。试点实施办法由国务院制定，报全国人民代表大会常务委员会备案。"
     methods := [.literal]
     conclusion := "国务院开展试点 ∧ 试点实施办法由国务院制定 ∧ 报全国人大常委会备案 三项全部成立 → 第27条第1款要求成立。"
     scopeNote := "只核第27条第1款挥发性有机物试点开展及办法制定备案：挥发性有机物、附表外范围及试点企业事业单位和其他生产经营者的认定由外部事实或有权解释核定；国务院为责任主体，不另作主体类型门控。"
     externalFacts := ["国务院是否开展挥发性有机物环境保护税试点", "试点实施办法是否由国务院制定", "试点实施办法是否报全国人大常委会备案"] },
   fun f =>
     (f.stateCouncilConductsEnvironmentalProtectionTaxPilot.and
        f.pilotImplementationMeasuresFormulatedByStateCouncil).and
        f.pilotImplementationMeasuresFiledWithNPCStandingCommittee⟩

theorem art27_paragraph1_iff (f : Paragraph1Facts) :
    art27Paragraph1.expected f = .established ↔
      (f.stateCouncilConductsEnvironmentalProtectionTaxPilot = .established ∧
        f.pilotImplementationMeasuresFormulatedByStateCouncil = .established ∧
        f.pilotImplementationMeasuresFiledWithNPCStandingCommittee = .established) := by
  unfold art27Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_paragraph1_negated_iff (f : Paragraph1Facts) :
    art27Paragraph1.expected f = .negated ↔
      (f.stateCouncilConductsEnvironmentalProtectionTaxPilot = .negated ∨
        f.pilotImplementationMeasuresFormulatedByStateCouncil = .negated ∨
        f.pilotImplementationMeasuresFiledWithNPCStandingCommittee = .negated) := by
  unfold art27Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_paragraph1_edges :
    art27Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art27Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art27Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art27Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art27Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 合理设定征税范围和税额幅度。 -/
  reasonablySetsTaxScopeAndTaxAmountRange : FactStatus
  /-- 完善监测技术和排放量计算方法。 -/
  improvesMonitoringTechnologyAndEmissionCalculationMethods : FactStatus
  /-- 加强工作协同。 -/
  strengthensWorkCoordination : FactStatus
  /-- 加快推进试点工作。 -/
  acceleratesPilotWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 27 "2"
       "国务院及其有关部门应当根据挥发性有机物的特点，合理设定征税范围和税额幅度，完善监测技术和排放量计算方法，加强工作协同，加快推进试点工作。"
     methods := [.literal]
     conclusion := "第27条第2款四项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第27条第2款四项任务：挥发性有机物特点、征税范围和税额幅度、监测技术和排放量计算方法、工作协同及试点推进的认定由外部事实或有权解释核定；国务院及其有关部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否根据挥发性有机物特点合理设定征税范围和税额幅度", "是否完善监测技术和排放量计算方法", "是否加强工作协同", "是否加快推进试点工作"] },
   fun f =>
     (f.reasonablySetsTaxScopeAndTaxAmountRange.and
        f.improvesMonitoringTechnologyAndEmissionCalculationMethods).and
        (f.strengthensWorkCoordination.and
          f.acceleratesPilotWork)⟩

theorem art27_paragraph2_iff (f : Paragraph2Facts) :
    art27Paragraph2.expected f = .established ↔
      (f.reasonablySetsTaxScopeAndTaxAmountRange = .established ∧
        f.improvesMonitoringTechnologyAndEmissionCalculationMethods = .established ∧
        f.strengthensWorkCoordination = .established ∧
        f.acceleratesPilotWork = .established) := by
  unfold art27Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_paragraph2_negated_iff (f : Paragraph2Facts) :
    art27Paragraph2.expected f = .negated ↔
      (f.reasonablySetsTaxScopeAndTaxAmountRange = .negated ∨
        f.improvesMonitoringTechnologyAndEmissionCalculationMethods = .negated ∨
        f.strengthensWorkCoordination = .negated ∨
        f.acceleratesPilotWork = .negated) := by
  unfold art27Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_paragraph2_edges :
    art27Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art27Paragraph2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art27Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art27Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art27Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art27Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 自试点实施办法施行之日起已满年数（精确 Nat）。 -/
  yearsSincePilotImplementationMeasuresEffective : Nat
  /-- 就试点情况向全国人民代表大会常务委员会报告。 -/
  reportsPilotSituationToNPCStandingCommittee : FactStatus
  /-- 提出修改法律的建议。 -/
  proposesSuggestionsForAmendingLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 27 "3"
       "国务院自试点实施办法施行之日起五年内，就征收挥发性有机物环境保护税试点情况向全国人民代表大会常务委员会报告，并提出修改法律的建议。"
     methods := [.literal]
     conclusion := "自试点实施办法施行之日起年数不超过5（精确 Nat，临界值 5）∧ 向全国人大常委会报告 ∧ 提出修改法律建议 三项全部成立 → 第27条第3款要求成立。"
     scopeNote := "只核第27条第3款五年内报告并提出修法建议：报告内容、修法建议及“施行之日起五年内”起算与期间认定由外部事实或有权解释核定；精确 Nat 刻画临界值 5（0–5 成立，6 及以上不成立）。"
     externalFacts := ["自试点实施办法施行之日起已满年数", "是否就试点情况向全国人大常委会报告", "是否提出修改法律的建议"] },
   fun f =>
     ((FactStatus.ofBool (decide (f.yearsSincePilotImplementationMeasuresEffective ≤ 5))).and
        f.reportsPilotSituationToNPCStandingCommittee).and
        f.proposesSuggestionsForAmendingLaw⟩

theorem art27_paragraph3_iff (f : Paragraph3Facts) :
    art27Paragraph3.expected f = .established ↔
      (f.yearsSincePilotImplementationMeasuresEffective ≤ 5 ∧
        f.reportsPilotSituationToNPCStandingCommittee = .established ∧
        f.proposesSuggestionsForAmendingLaw = .established) := by
  unfold art27Paragraph3
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art27_paragraph3_negated_iff (f : Paragraph3Facts) :
    art27Paragraph3.expected f = .negated ↔
      (f.yearsSincePilotImplementationMeasuresEffective > 5 ∨
        f.reportsPilotSituationToNPCStandingCommittee = .negated ∨
        f.proposesSuggestionsForAmendingLaw = .negated) := by
  unfold art27Paragraph3
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art27_paragraph3_edges :
    art27Paragraph3.expected ⟨0, .established, .established⟩ = .established ∧
    art27Paragraph3.expected ⟨4, .established, .established⟩ = .established ∧
    art27Paragraph3.expected ⟨5, .established, .established⟩ = .established ∧
    art27Paragraph3.expected ⟨6, .established, .established⟩ = .negated ∧
    art27Paragraph3.expected ⟨5, .negated, .established⟩ = .negated ∧
    art27Paragraph3.expected ⟨5, .established, .negated⟩ = .negated ∧
    art27Paragraph3.expected ⟨5, .undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art27Paragraph1.reading.source.provision.article.base,
        art27Paragraph1.reading.source.provision.paragraph),
     (art27Paragraph2.reading.source.provision.article.base,
        art27Paragraph2.reading.source.provision.paragraph),
     (art27Paragraph3.reading.source.provision.article.base,
        art27Paragraph3.reading.source.provision.paragraph)] =
      [(27, "1"), (27, "2"), (27, "3")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot
