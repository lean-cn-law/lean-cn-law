import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第十条：排放量与分贝数的计算方法和顺序

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第十条：

应税大气污染物、水污染物、固体废物的排放量和噪声的分贝数，按照下列方法和顺序计算：

（一）纳税人安装使用符合国家规定和监测规范的污染物自动监测设备的，按照污染物自动监测数据计算；

（二）纳税人未安装使用污染物自动监测设备的，按照监测机构出具的符合国家有关规定和监测规范的监测数据计算；

（三）因排放污染物种类多等原因不具备监测条件的，按照国务院生态环境主管部门规定的排污系数、物料衡算方法计算；

（四）不能按照本条第一项至第三项规定的方法计算的，按照省、自治区、直辖市人民政府生态环境主管部门规定的抽样测算的方法核定计算。

本模块采用强克莱尼条件规范模型核验第10条四项计算方法的条件性适用：各项条件成立时，应按相应方法计算；条件不成立视为该项未触发。
本模块不认定立法缺陷；各项条件、监测数据、排污系数、物料衡算与抽样测算结果的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods

open CnLaw CnLaw.Organization

@[legal_model] structure Art10Facts where
  /-- 纳税人安装使用符合国家规定和监测规范的污染物自动监测设备。 -/
  installsAndUsesAutomaticMonitoringEquipmentMeetingRules : FactStatus
  /-- 按照污染物自动监测数据计算。 -/
  calculatesAccordingToAutomaticMonitoringData : FactStatus
  /-- 纳税人未安装使用污染物自动监测设备。 -/
  doesNotInstallOrUseAutomaticMonitoringEquipment : FactStatus
  /-- 按照监测机构出具的符合国家有关规定和监测规范的监测数据计算。 -/
  calculatesAccordingToMonitoringAgencyMonitoringData : FactStatus
  /-- 因排放污染物种类多等原因不具备监测条件。 -/
  lacksMonitoringConditionsDueToMultiplePollutantTypesEtc : FactStatus
  /-- 按照国务院生态环境主管部门规定的排污系数、物料衡算方法计算。 -/
  calculatesAccordingToDischargeCoefficientAndMaterialBalanceMethod : FactStatus
  /-- 不能按照本条第一项至第三项规定的方法计算。 -/
  cannotCalculateByItems1To3 : FactStatus
  /-- 按照省级生态环境主管部门规定的抽样测算方法核定计算。 -/
  verifiesAndCalculatesAccordingToSamplingEstimationMethod : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10 :
    LegalModel (Art10Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 10 "1"
       "应税大气污染物、水污染物、固体废物的排放量和噪声的分贝数，按照下列方法和顺序计算：\n（一）纳税人安装使用符合国家规定和监测规范的污染物自动监测设备的，按照污染物自动监测数据计算；\n（二）纳税人未安装使用污染物自动监测设备的，按照监测机构出具的符合国家有关规定和监测规范的监测数据计算；\n（三）因排放污染物种类多等原因不具备监测条件的，按照国务院生态环境主管部门规定的排污系数、物料衡算方法计算；\n（四）不能按照本条第一项至第三项规定的方法计算的，按照省、自治区、直辖市人民政府生态环境主管部门规定的抽样测算的方法核定计算。"
     methods := [.literal]
     conclusion := "第10条四项计算方法各自的适用条件成立时，应按对应方法计算（强克莱尼条件规范，四项合取）；全部满足的，第10条要求成立。"
     scopeNote := "只核第10条四项方法的条件性适用：各项适用条件是否成立、自动监测数据、监测机构数据、排污系数与物料衡算、省级抽样测算的认定由外部事实或有权解释核定；四项按条文顺序排列，不另设互斥不等式。"
     externalFacts := ["是否安装使用符合国家规定和监测规范的污染物自动监测设备", "是否按污染物自动监测数据计算", "是否未安装使用污染物自动监测设备", "是否按监测机构出具的符合规定的监测数据计算", "是否因排放污染物种类多等原因不具备监测条件", "是否按国务院生态环境主管部门规定的排污系数、物料衡算方法计算", "是否不能按第一项至第三项规定的方法计算", "是否按省级生态环境主管部门规定的抽样测算方法核定计算"] },
   fun f =>
     ((f.installsAndUsesAutomaticMonitoringEquipmentMeetingRules.not.or
          f.calculatesAccordingToAutomaticMonitoringData).and
        (f.doesNotInstallOrUseAutomaticMonitoringEquipment.not.or
          f.calculatesAccordingToMonitoringAgencyMonitoringData)).and
        ((f.lacksMonitoringConditionsDueToMultiplePollutantTypesEtc.not.or
          f.calculatesAccordingToDischargeCoefficientAndMaterialBalanceMethod).and
          (f.cannotCalculateByItems1To3.not.or
            f.verifiesAndCalculatesAccordingToSamplingEstimationMethod))⟩

theorem art10_iff (f : Art10Facts) :
    art10.expected f = .established ↔
      ((f.installsAndUsesAutomaticMonitoringEquipmentMeetingRules = .negated ∨
          f.calculatesAccordingToAutomaticMonitoringData = .established) ∧
        (f.doesNotInstallOrUseAutomaticMonitoringEquipment = .negated ∨
          f.calculatesAccordingToMonitoringAgencyMonitoringData = .established) ∧
        (f.lacksMonitoringConditionsDueToMultiplePollutantTypesEtc = .negated ∨
          f.calculatesAccordingToDischargeCoefficientAndMaterialBalanceMethod = .established) ∧
        (f.cannotCalculateByItems1To3 = .negated ∨
          f.verifiesAndCalculatesAccordingToSamplingEstimationMethod = .established)) := by
  unfold art10
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]
  grind

theorem art10_negated_iff (f : Art10Facts) :
    art10.expected f = .negated ↔
      ((f.installsAndUsesAutomaticMonitoringEquipmentMeetingRules = .established ∧
          f.calculatesAccordingToAutomaticMonitoringData = .negated) ∨
        (f.doesNotInstallOrUseAutomaticMonitoringEquipment = .established ∧
          f.calculatesAccordingToMonitoringAgencyMonitoringData = .negated) ∨
        (f.lacksMonitoringConditionsDueToMultiplePollutantTypesEtc = .established ∧
          f.calculatesAccordingToDischargeCoefficientAndMaterialBalanceMethod = .negated) ∨
        (f.cannotCalculateByItems1To3 = .established ∧
          f.verifiesAndCalculatesAccordingToSamplingEstimationMethod = .negated)) := by
  unfold art10
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]
  grind

theorem art10_edges :
    art10.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art10.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art10.expected ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art10.expected ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art10.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    art10.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art10.expected ⟨.undetermined, .established, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art10.expected ⟨.undetermined, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art10.reading.source.provision.article.base,
      art10.reading.source.provision.paragraph) = (10, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods
