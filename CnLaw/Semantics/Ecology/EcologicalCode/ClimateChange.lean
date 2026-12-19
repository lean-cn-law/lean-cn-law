import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》应对气候变化与碳排放核心义务

2026-08-15 施行（`cn_07_001`）。官方文本：
https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html
逐条原文锚定 `lexifina/china-law@8cfb75cfc5`。

本专题只核第1020条、第1037条、第1038条、第1041条第2款和第1043条中
具有硬义务或资格条件的规则：

- 第1020条：供电、售电、相关电力用户及使用自备电厂供电的企业等承担的
  可再生能源电力消纳责任；
- 第1037条：全国碳排放权交易市场重点排放单位的强制减排责任，以及控制
  排放、统计核算、年度报告、报请核查、按期足额清缴配额和数据质量责任；
- 第1038条：温室气体自愿减排交易项目的资格条件；
- 第1041条第2款：省级人民政府适应气候变化行动方案义务；
- 第1043条：编制国土空间规划时的气候变化影响、风险评估义务。

第1021至1025条、第1027至1036条、第1039条、第1040条、第1042条及
第1044条以下多为国家制度建设、鼓励支持、监测发布、区域行动或部门职责
分工条款；本批不把其中“鼓励”“支持”“建立健全”或“可以”改写成私人
禁止或私人义务，也不从“等”字或“按照国家规定”自行补出数值门槛。

每次只核对同一主体、同一项目或同一规划的对应事实。事实分为证实、否定和
未核定三值；配额数量以非负整数计，仅比较是否足额，不设法定单位、单价或
处罚幅度。未触发某条不推出其他法律许可，未满足某条也不直接推出具体罚则。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.ClimateChange
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定成立的等价式，供各违反判断证明复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的等价式，供主体范围判断证明复用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取被否定的等价式，供清缴条件证明复用"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三项并列事实存在否证项的等价式，供数据质量判断证明复用"]
private theorem all3_eq_negated_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [FactStatus.all, FactStatus.and_established, and_eq_negated_iff]

@[legal_auxiliary "四项并列事实存在否证项的等价式，供行为义务判断证明复用"]
private theorem all4_eq_negated_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  simp [FactStatus.all, FactStatus.and_established, and_eq_negated_iff]

@[legal_auxiliary "五项并列事实存在否证项的等价式，供适应方案义务证明复用"]
private theorem all5_eq_negated_iff (a b c d e : FactStatus) :
    FactStatus.all [a, b, c, d, e] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated := by
  simp [FactStatus.all, FactStatus.and_established, and_eq_negated_iff]

/-! ## 第1020条　可再生能源电力消纳责任 -/

/-- 第1020条第二句的责任主体。“等”字所涉其他主体单列，须依国家规定外部核定。 -/
@[legal_model] structure ConsumptionSubject where
  supplyEnterprise : FactStatus := .undetermined
  retailEnterprise : FactStatus := .undetermined
  relevantPowerUser : FactStatus := .undetermined
  selfSuppliedPlantEnterprise : FactStatus := .undetermined
  otherCovered : FactStatus := .undetermined

/-- 第1020条第二句。主体成立且未按国家规定承担消纳责任时，确认未履行；
具体消纳责任的内容和计算口径由“国家规定”外部核定。 -/
@[legal_model] def consumptionDuty :
    LegalModel (ConsumptionSubject → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1020, "1"⟩,
        "供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等应当按照国家规定，承担消纳可再生能源发电量的责任。"⟩
     methods := [.literal]
     conclusion := "四类明列主体及“等”字范围内其他主体，在承担国家规定消纳责任的前提下，未履行的即确认违反；任一主体类别成立即可入列。"
     scopeNote := "仅判断消纳责任是否未履行，不判断具体消纳比例、计算口径或处罚；第一句国家完善保障机制属制度任务，不转为私人禁止。"
     externalFacts := ["主体是否属于明列四类或国家规定覆盖的其他主体。", "国家规定的消纳责任内容及实际履行情况。"] },
   fun s performed =>
     let covered := s.supplyEnterprise.or (s.retailEnterprise.or
       (s.relevantPowerUser.or (s.selfSuppliedPlantEnterprise.or s.otherCovered)))
     covered.and performed.not⟩

theorem consumption_duty_breach_iff (s : ConsumptionSubject) (performed : FactStatus) :
    consumptionDuty.expected s performed = .established ↔
      (s.supplyEnterprise = .established ∨ s.retailEnterprise = .established ∨
        s.relevantPowerUser = .established ∨ s.selfSuppliedPlantEnterprise = .established ∨
        s.otherCovered = .established) ∧ performed = .negated := by
  simp only [consumptionDuty, FactStatus.and_eq_established_iff, not_eq_established_iff,
    or_eq_established_iff]

-- “等”字范围未核实时，即使已明确未履行，仍不能确认或否定责任。
example :
    consumptionDuty.expected
      ⟨.negated, .negated, .negated, .negated, .undetermined⟩ .negated = .undetermined ∧
    consumptionDuty.expected
      ⟨.negated, .negated, .negated, .negated, .established⟩ .negated = .established := by
  decide

/-! ## 第1037条　全国碳排放权交易市场重点排放单位义务 -/

/-- 第1037条第1款强制减排责任的主体与履行事实。重点排放单位身份与纳入全国市场分别核定。 -/
@[legal_model] structure ReductionFacts where
  keyUnit : FactStatus := .undetermined
  inNationalMarket : FactStatus := .undetermined
  performed : FactStatus := .undetermined

/-- 第1037条第1款。只有同时属于重点排放单位并纳入全国碳排放权交易市场，
且未按国家规定履行强制减排责任时，才确认违反。 -/
@[legal_model] def mandatoryReduction : LegalModel (ReductionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1037, "1"⟩,
        "纳入全国碳排放权交易市场的温室气体重点排放单位，应当按照国家规定履行强制减排责任。"⟩
     methods := [.literal]
     conclusion := "主体须同时满足重点排放单位与纳入全国市场两项。任何一项未证实，不确认未履行强制减排责任。"
     scopeNote := "只核强制减排责任是否未履行，不判断配额总量、分配方案或处罚；第一句建立市场的制度任务不单独转为私人义务。"
     externalFacts := ["是否属于温室气体重点排放单位。", "是否纳入全国碳排放权交易市场。", "是否按照国家规定履行强制减排责任。"] },
   fun f =>
     (f.keyUnit.and f.inNationalMarket).and f.performed.not⟩

theorem mandatory_reduction_breach_iff (f : ReductionFacts) :
    mandatoryReduction.expected f = .established ↔
      f.keyUnit = .established ∧ f.inNationalMarket = .established ∧
        f.performed = .negated := by
  simp [mandatoryReduction, FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-- 第1037条第3款的事实。重点排放单位身份依第4款名录，配额数量为同一履约期的
应清缴量和实际清缴量。措施、核算、报告、报请核查及数据质量的单项事实分别核定。 -/
@[legal_model] structure UnitFacts where
  keyUnit : FactStatus := .undetermined
  measures : FactStatus := .undetermined
  accounting : FactStatus := .undetermined
  annualReport : FactStatus := .undetermined
  submittedForVerification : FactStatus := .undetermined
  timelySettlement : FactStatus := .undetermined
  requiredAllowances : Nat := 0
  surrenderedAllowances : Nat := 0
  truthful : FactStatus := .undetermined
  accurate : FactStatus := .undetermined
  complete : FactStatus := .undetermined

/-- 第1037条第3款的三类结果：行为义务、配额清缴和数据质量责任。 -/
@[legal_model] structure UnitOutcome where
  operational : FactStatus
  surrender : FactStatus
  quality : FactStatus

/-- 第1037条第3款。重点排放单位须同时履行第一句所列各项行为并保证第二句数据
和报告质量。未按期或者未足额清缴任一情形均足以确认清缴违反；未按国家规定
或技术规范开展核算等亦按并列义务处理。 -/
@[legal_model] def operatorDuties : LegalModel (UnitFacts → UnitOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1037, "3"⟩,
        "温室气体重点排放单位应当采取有效措施控制温室气体排放，按照国家规定和国务院生态环境主管部门制定的技术规范，开展温室气体统计核算，编制温室气体年度排放报告，报省级人民政府生态环境主管部门核查后，按照规定的期限足额清缴碳排放配额。温室气体重点排放单位应当对排放统计核算数据、年度排放报告的真实性、准确性和完整性负责。"⟩
     methods := [.literal]
     conclusion := "四项行为义务、按期足额清缴义务以及数据报告真实准确完整责任并列；任何一项明确欠缺即确认相应违反，任一项未定即保留未定。"
     scopeNote := "只判断该款义务是否未履行；“有效”“按照国家规定和技术规范”“核查”等开放标准及核查结论由外部核定，不推断处罚、停产整治或核查机关责任。"
     assumptions := ["配额数量以非负整数计；“足额”按实际清缴量不少于应清缴量比较，不另设超额清缴禁止。"]
     externalFacts := ["重点排放单位身份、控制措施有效性、核算与报告是否符合规定、是否报请核查、是否按期足额清缴以及数据真实准确完整情况。"] },
   fun f =>
     let enough := FactStatus.ofBool (decide (f.requiredAllowances ≤ f.surrenderedAllowances))
     { operational := f.keyUnit.and
         (FactStatus.all [f.measures, f.accounting, f.annualReport,
           f.submittedForVerification]).not
       surrender := f.keyUnit.and (f.timelySettlement.and enough).not
       quality := f.keyUnit.and
         (FactStatus.all [f.truthful, f.accurate, f.complete]).not }⟩

theorem unit_operational_breach_iff (f : UnitFacts) :
    (operatorDuties.expected f).operational = .established ↔
      f.keyUnit = .established ∧
        (f.measures = .negated ∨ f.accounting = .negated ∨
          f.annualReport = .negated ∨ f.submittedForVerification = .negated) := by
  simp only [operatorDuties, not_eq_established_iff, FactStatus.and_eq_established_iff,
    all4_eq_negated_iff]

theorem unit_surrender_breach_iff (f : UnitFacts) :
    (operatorDuties.expected f).surrender = .established ↔
      f.keyUnit = .established ∧
        (f.timelySettlement = .negated ∨ f.surrenderedAllowances < f.requiredAllowances) := by
  simp only [operatorDuties, not_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rw [and_eq_negated_iff] at h
    rcases h with ht | he
    · exact Or.inl ht
    · right
      simp only [FactStatus.ofBool] at he
      by_cases hle : f.requiredAllowances ≤ f.surrenderedAllowances <;>
        simp [hle] at he ⊢
      omega
  · rintro ⟨hk, ht | hlt⟩
    · refine ⟨hk, ?_⟩
      rw [and_eq_negated_iff]
      exact Or.inl ht
    · refine ⟨hk, ?_⟩
      rw [and_eq_negated_iff]
      right
      have hnot : ¬ f.requiredAllowances ≤ f.surrenderedAllowances := Nat.not_le.mpr hlt
      simp [FactStatus.ofBool, hnot]

theorem unit_quality_breach_iff (f : UnitFacts) :
    (operatorDuties.expected f).quality = .established ↔
      f.keyUnit = .established ∧
        (f.truthful = .negated ∨ f.accurate = .negated ∨ f.complete = .negated) := by
  simp only [operatorDuties, not_eq_established_iff, FactStatus.and_eq_established_iff,
    all3_eq_negated_iff]

-- 齐平即为足额；少一个单位即不足额；零配额零清缴也不当然构成违反。
example :
    let base : UnitFacts :=
      { keyUnit := .established, timelySettlement := .established,
        requiredAllowances := 100, surrenderedAllowances := 100 }
    (operatorDuties.expected base).surrender = .negated ∧
    (operatorDuties.expected { base with surrenderedAllowances := 99 }).surrender = .established ∧
    (operatorDuties.expected
      { base with requiredAllowances := 0, surrenderedAllowances := 0 }).surrender = .negated := by
  decide

/-! ## 第1038条　温室气体自愿减排交易项目资格条件 -/

/-- 第1038条第3款的申请项目事实。“降碳增汇”与避免、减少排放或实现清除分别核定。 -/
@[legal_model] structure ProjectFacts where
  carbonReductionSinkBenefit : FactStatus := .undetermined
  avoid : FactStatus := .undetermined
  reduce : FactStatus := .undetermined
  remove : FactStatus := .undetermined

/-- 第1038条第3款。项目须有利于降碳增汇，并具备避免、减少排放或者实现清除
中至少一项能力。第2款的“可以参与”不转为强制义务，也不产生未经核定的参与权。 -/
@[legal_model] def projectEligibility : LegalModel (ProjectFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1038, "3"⟩,
        "申请温室气体自愿减排交易的项目应当有利于降碳增汇，能够避免、减少温室气体排放，或者实现温室气体的清除。"⟩
     methods := [.literal]
     conclusion := "资格要求为降碳增汇有利性，加上避免排放、减少排放或实现清除三种能力之一。"
     scopeNote := "只核申请项目是否符合该款法定条件，不判断具体审定程序、减排量核算或交易资格；第1款鼓励和第2款按规定可以参与不推导私人禁止。"
     externalFacts := ["项目是否有利于降碳增汇。", "项目是否能够避免、减少温室气体排放或者实现温室气体清除。"] },
   fun p =>
     p.carbonReductionSinkBenefit.and (p.avoid.or (p.reduce.or p.remove))⟩

theorem project_eligibility_iff (p : ProjectFacts) :
    projectEligibility.expected p = .established ↔
      p.carbonReductionSinkBenefit = .established ∧
        (p.avoid = .established ∨ p.reduce = .established ∨ p.remove = .established) := by
  simp only [projectEligibility, FactStatus.and_eq_established_iff, or_eq_established_iff]

-- 仅有降碳增汇有利性而三种能力均被否定，不满足资格；有利性未定但已能实现清除，仍待定。
example :
    projectEligibility.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    projectEligibility.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    projectEligibility.expected ⟨.established, .negated, .negated, .established⟩ = .established := by
  decide

/-! ## 第1041条第2款　省级适应气候变化行动方案 -/

/-- 第1041条第2款的主体与五项产出事实。仅适用于省、自治区、直辖市人民政府。 -/
@[legal_model] structure AdaptationFacts where
  provincialGovernment : FactStatus := .undetermined
  planFormulated : FactStatus := .undetermined
  keyAreas : FactStatus := .undetermined
  keyRegions : FactStatus := .undetermined
  measures : FactStatus := .undetermined
  organizedImplementation : FactStatus := .undetermined

/-- 第1041条第2款。省级政府须制定本行政区域适应气候变化行动方案，确定重点
领域、区域和措施，并组织实施。各项并列，任一项明确欠缺即确认未履行。 -/
@[legal_model] def adaptationPlan : LegalModel (AdaptationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1041, "2"⟩,
        "省、自治区、直辖市人民政府结合实际情况，制定本行政区域适应气候变化行动方案，确定适应气候变化的重点领域、区域和措施，并组织实施。"⟩
     methods := [.literal]
     conclusion := "省级政府制定行动方案、确定重点领域、区域、措施并组织实施，五项要求并列；未制定方案或任一确定、实施事项欠缺即确认未履行。"
     scopeNote := "只适用于省级人民政府，不扩张到其他层级；“结合实际情况”为履行的裁量方式，不是免除义务的条件，具体内容不作封闭化。"
     externalFacts := ["主体是否为省、自治区、直辖市人民政府。", "是否制定行动方案、确定重点领域、区域和措施并组织实施。"] },
   fun f =>
     f.provincialGovernment.and
       (FactStatus.all [f.planFormulated, f.keyAreas, f.keyRegions,
         f.measures, f.organizedImplementation]).not⟩

theorem adaptation_plan_breach_iff (f : AdaptationFacts) :
    adaptationPlan.expected f = .established ↔
      f.provincialGovernment = .established ∧
        (f.planFormulated = .negated ∨ f.keyAreas = .negated ∨
          f.keyRegions = .negated ∨ f.measures = .negated ∨
          f.organizedImplementation = .negated) := by
  simp only [adaptationPlan, not_eq_established_iff, FactStatus.and_eq_established_iff,
    all5_eq_negated_iff]

/-! ## 第1043条　国土空间规划的气候变化评估 -/

/-- 第1043条。规划编制行为与考虑影响风险、加强评估两项要求分列。 -/
@[legal_model] structure SpatialPlanningFacts where
  compilingPlan : FactStatus := .undetermined
  consideredImpactsAndRisks : FactStatus := .undetermined
  assessedClimateAndRisks : FactStatus := .undetermined

/-- 第1043条。编制国土空间规划时，须充分考虑气候变化影响和风险，并加强对
气候资源条件、气候变化影响和风险的评估。两项要求并列，未考虑或未评估
任一明确欠缺即确认未履行；“充分”“加强”及评估覆盖范围由外部核定。 -/
@[legal_model] def spatialPlanning : LegalModel (SpatialPlanningFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 1043, "1"⟩,
        "编制国土空间规划应当充分考虑气候变化的影响和风险，加强对气候资源条件、气候变化影响和风险的评估。"⟩
     methods := [.literal]
     conclusion := "规划编制时，充分考虑气候变化影响和风险与加强气候资源条件、影响和风险评估并列；任一欠缺即确认未履行。"
     scopeNote := "只核编制规划时的考虑和评估义务，不判断规划批准效力、具体技术标准或处罚；“充分”“加强”等程度要求及评估是否覆盖所列对象保留外部核定。"
     externalFacts := ["是否正在编制国土空间规划。", "是否充分考虑气候变化的影响和风险。", "是否对气候资源条件、气候变化影响和风险进行评估。"] },
   fun f =>
     f.compilingPlan.and (f.consideredImpactsAndRisks.and f.assessedClimateAndRisks).not⟩

theorem spatial_planning_breach_iff (f : SpatialPlanningFacts) :
    spatialPlanning.expected f = .established ↔
      f.compilingPlan = .established ∧
        (f.consideredImpactsAndRisks = .negated ∨ f.assessedClimateAndRisks = .negated) := by
  simp only [spatialPlanning, not_eq_established_iff, FactStatus.and_eq_established_iff]
  rw [and_eq_negated_iff]

-- 未在编制规划时不触发本条义务；编制中仅完成考虑而评估未核实，结果仍待定。
example :
    spatialPlanning.expected
      ⟨.negated, .negated, .negated⟩ = .negated ∧
    spatialPlanning.expected
      ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    spatialPlanning.expected
      ⟨.established, .negated, .established⟩ = .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.ClimateChange
