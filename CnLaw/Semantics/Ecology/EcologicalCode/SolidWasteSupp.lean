import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国生态环境法典：固体废物污染防治分编补充规则

2026-08-15 施行，`cn_07_001`。条文逐字取自 `lexifina/china-law@8cfb75cfc5`
（`法律/生态环境法典/第0XXX条.md`）。本文件覆盖固体废物污染防治分编中尚未被
`SolidWaste` 主专题与危险废物专题覆盖的条款：第467条、第468条第1款、
第469—474条、第476—479条、第482—485条、第487—496条。主专题已覆盖
第464—466条、第468条第2至4款、第475条、第480条、第481条、第486条；
危险废物专题另覆盖第528条、第533—538条、第543条、第544条。本模块不重复
上述已覆盖内容，也不替代整分编或生活垃圾、建筑垃圾等其他专题的建模。

所有事实输入使用三值 `FactStatus`：`undetermined` 表示尚未核定，不推定为合规或已违反。
标准、名录、鉴别结论、技术条件、经济条件、“等”的开放范围、机关裁量与“必要资金”等
均由外部核定，不在模型中发明数值阈值或替代事实认定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.SolidWasteSupp
open CnLaw CnLaw.Organization CnLaw.LawSource

/-- 法典现行版别。版别键采用施行日，与全国骨架 `effective_date` 一致。 -/
inductive CodeEdition where
  | code2026
  deriving DecidableEq, Repr

@[legal_edition_family] def codeFamily : Edition.Family CodeEdition where
  instrument := "cn_07_001"
  registered :=
    [(.code2026, ⟨⟨"cn_07_001", "2026-08-15"⟩, "中华人民共和国生态环境法典"⟩)]
  nonempty := by decide
  sameInstrument := by decide
  uniqueKeys := by decide
  uniqueValues := by decide

/-! ## 共用三值逻辑与义务列表工具 -/

@[legal_auxiliary "三值逻辑析取成立的通用分解，不单独构成法律判断"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取为否定的通用分解，不单独构成法律判断"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用分解，不单独构成法律判断"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取列表为否定的通用分解，不单独构成法律判断"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ FactStatus.negated ∈ xs
  | [] => by simp [FactStatus.all]
  | x :: xs => by
      have h := all_eq_negated_iff xs
      cases x <;> cases hx : FactStatus.all xs <;>
        simp [FactStatus.all, FactStatus.and, hx, List.mem_cons, h.symm]

@[legal_auxiliary "由触发事实与三值义务列表计算违反状态的通用逻辑组合，不单独构成法律判断"]
private def dutyBreach (trigger : FactStatus) (duties : List FactStatus) : FactStatus :=
  trigger.and (FactStatus.all duties).not

@[legal_auxiliary "由触发事实与三值义务列表计算违反状态的通用逻辑分解"]
private theorem dutyBreach_iff (trigger : FactStatus) (duties : List FactStatus) :
    dutyBreach trigger duties = .established ↔
      trigger = .established ∧ FactStatus.negated ∈ duties := by
  unfold dutyBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff, all_eq_negated_iff]

@[legal_auxiliary "三值否定成员在列表头部的分解，供具体义务列表定理使用"]
private theorem negated_mem_cons (a : FactStatus) (xs : List FactStatus) :
    FactStatus.negated ∈ a :: xs ↔ a = .negated ∨ FactStatus.negated ∈ xs := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Or.inl rfl
    · exact Or.inr hxs
  · rintro (rfl | hxs)
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr hxs)

/-! ## 一、国家与单位、个人的固废综合治理和减量化义务（第467条） -/

@[legal_model] structure WasteGovernanceFacts where
  /-- 主体属于国家。 -/
  stateQualifies : FactStatus
  /-- 国家已采取有效措施。 -/
  stateEffectiveMeasures : FactStatus
  /-- 国家已加强固体废物综合治理。 -/
  strengthensComprehensiveGovernance : FactStatus
  /-- 国家已推进城乡固体废物源头减量。 -/
  promotesSourceReduction : FactStatus
  /-- 国家已推进固体废物资源化充分利用。 -/
  promotesResourceUtilization : FactStatus
  /-- 国家已最大限度降低固体废物填埋量。 -/
  minimizesLandfill : FactStatus
  /-- 主体属于任何单位和个人。 -/
  unitOrIndividualQualifies : FactStatus
  /-- 单位或个人已采取有效措施。 -/
  subjectEffectiveMeasures : FactStatus
  /-- 单位或个人已减少固体废物产生量。 -/
  reducesGeneration : FactStatus
  /-- 单位或个人已促进固体废物综合利用。 -/
  promotesComprehensiveUtilization : FactStatus
  /-- 单位或个人已降低固体废物危害性。 -/
  reducesHarm : FactStatus

@[legal_model] def stateGovernanceBreach (f : WasteGovernanceFacts) : FactStatus :=
  dutyBreach f.stateQualifies
    [f.stateEffectiveMeasures, f.strengthensComprehensiveGovernance,
     f.promotesSourceReduction, f.promotesResourceUtilization, f.minimizesLandfill]

@[legal_model] def stateGovernanceModel :
    LegalModel (WasteGovernanceFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 467) "1"
        "国家采取有效措施加强固体废物综合治理，推进城乡固体废物源头减量和资源化充分利用，最大限度降低固体废物填埋量。"
     methods := [.literal]
     conclusion := "第467条第1款对国家规定采取有效措施、加强固体废物综合治理、推进城乡固体废物源头减量和资源化充分利用、最大限度降低填埋量等并列职责；主体成立且任一已确定为未履行即触发违反。"
     scopeNote := "只判断国家层面综合治理与减量化职责的履行状态；不判断“有效措施”“最大限度”的具体程度、财政工具或地方分解目标。"
     assumptions := ["国家身份与各项治理措施、减量和填埋量目标是否达到由外部事实核定。"]
     externalFacts := ["是否属于国家层面治理职责、是否采取有效措施、是否加强综合治理、是否推进源头减量和资源化利用、是否最大限度降低填埋量。"] },
   stateGovernanceBreach⟩

@[legal_model] def subjectGovernanceBreach (f : WasteGovernanceFacts) : FactStatus :=
  dutyBreach f.unitOrIndividualQualifies
    [f.subjectEffectiveMeasures, f.reducesGeneration,
     f.promotesComprehensiveUtilization, f.reducesHarm]

@[legal_model] def subjectGovernanceModel :
    LegalModel (WasteGovernanceFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 467) "2"
        "任何单位和个人都应当采取有效措施，减少固体废物的产生量，促进固体废物的综合利用，降低固体废物的危害性。"
     methods := [.literal]
     conclusion := "第467条第2款以任何单位和个人为义务主体，规定采取有效措施、减少产生量、促进综合利用、降低危害性四项并列义务；任一已确定为未履行即触发违反。"
     scopeNote := "只判断单位或个人法定义务的履行状态；不判断具体减量技术、综合利用方式、危害性评估标准或处罚责任。"
     assumptions := ["任何单位和个人身份由外部事实核定；未核定事实保留未定。"]
     externalFacts := ["主体是否属于任何单位和个人、是否采取有效措施、是否减少产生量、是否促进综合利用、是否降低危害性。"] },
   subjectGovernanceBreach⟩

theorem stateGovernance_iff (f : WasteGovernanceFacts) :
    stateGovernanceModel.expected f = .established ↔
      f.stateQualifies = .established ∧
        (f.stateEffectiveMeasures = .negated ∨
         f.strengthensComprehensiveGovernance = .negated ∨
         f.promotesSourceReduction = .negated ∨
         f.promotesResourceUtilization = .negated ∨
         f.minimizesLandfill = .negated) := by
  dsimp only [stateGovernanceModel, stateGovernanceBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem subjectGovernance_iff (f : WasteGovernanceFacts) :
    subjectGovernanceModel.expected f = .established ↔
      f.unitOrIndividualQualifies = .established ∧
        (f.subjectEffectiveMeasures = .negated ∨
         f.reducesGeneration = .negated ∨
         f.promotesComprehensiveUtilization = .negated ∨
         f.reducesHarm = .negated) := by
  dsimp only [subjectGovernanceModel, subjectGovernanceBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二、固废活动主体的防污染措施与污染责任（第468条第1款） -/

@[legal_model] structure PollutionResponsibilityFacts where
  /-- 主体属于产生、收集、贮存、运输、利用、处置固体废物的单位和个人。 -/
  solidWasteActivityUnitQualifies : FactStatus
  /-- 已采取有效措施防止或者减少固体废物污染。 -/
  takesEffectivePreventionOrReductionMeasures : FactStatus
  /-- 已经造成固体废物污染。 -/
  causedPollution : FactStatus
  /-- 已对所造成的污染依法承担责任。 -/
  bearsLiabilityForCausedPollution : FactStatus

@[legal_model] def preventionMeasuresBreach (f : PollutionResponsibilityFacts) : FactStatus :=
  dutyBreach f.solidWasteActivityUnitQualifies [f.takesEffectivePreventionOrReductionMeasures]

@[legal_model] def pollutionLiabilityBreach (f : PollutionResponsibilityFacts) : FactStatus :=
  dutyBreach (f.solidWasteActivityUnitQualifies.and f.causedPollution)
    [f.bearsLiabilityForCausedPollution]

@[legal_model] structure PollutionResponsibilityResult where
  preventionMeasuresBreach : FactStatus
  pollutionLiabilityBreach : FactStatus

@[legal_model] def pollutionResponsibilityModel :
    LegalModel (PollutionResponsibilityFacts → PollutionResponsibilityResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 468) "1"
        "产生、收集、贮存、运输、利用、处置固体废物的单位和个人，应当采取有效措施，防止或者减少固体废物污染，对所造成的污染依法承担责任。"
     methods := [.literal]
     conclusion := "第468条第1款对产生、收集、贮存、运输、利用、处置固体废物的单位和个人规定防污染措施义务，并以造成污染为条件规定依法承担责任；措施义务与污染责任分别判断。"
     scopeNote := "只判断防污染措施义务及造成污染后的依法责任状态；不判断民事责任归责原则、行政责任种类、举证责任或具体赔偿数额，也不重复第468条第2至4款的定义。"
     assumptions := ["是否属于六环节主体、是否采取有效措施、是否造成污染及是否依法承担责任由外部事实核定。"]
     externalFacts := ["主体是否属于产生至处置六环节的单位和个人、是否采取有效措施、是否造成污染、是否依法承担责任。"] },
   fun f =>
     { preventionMeasuresBreach := preventionMeasuresBreach f
       pollutionLiabilityBreach := pollutionLiabilityBreach f }⟩

theorem pollutionResponsibility_iff (f : PollutionResponsibilityFacts) :
    let r := pollutionResponsibilityModel.expected f
    (r.preventionMeasuresBreach = .established ↔
      f.solidWasteActivityUnitQualifies = .established ∧
        f.takesEffectivePreventionOrReductionMeasures = .negated) ∧
    (r.pollutionLiabilityBreach = .established ↔
      f.solidWasteActivityUnitQualifies = .established ∧
        f.causedPollution = .established ∧
        f.bearsLiabilityForCausedPollution = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [pollutionResponsibilityModel, preventionMeasuresBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [pollutionResponsibilityModel, pollutionLiabilityBreach]
    rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem pollutionLiability_requires_pollution (f : PollutionResponsibilityFacts)
    (h : f.causedPollution ≠ .established) :
    (pollutionResponsibilityModel.expected f).pollutionLiabilityBreach ≠ .established := by
  intro hb
  have hiff := (pollutionResponsibility_iff f).2
  rw [hiff] at hb
  exact h hb.2.1

/-! ## 三、生态环境主管部门与其他部门的固废监督管理职责（第469条） -/

@[legal_model] structure EcologicalSupervisionFacts where
  /-- 主体属于国务院或地方人民政府生态环境主管部门。 -/
  ecologicalDepartmentQualifies : FactStatus
  /-- 监督管理范围与全国或者本行政区域相符。 -/
  jurisdictionMatches : FactStatus
  /-- 已实施统一监督管理。 -/
  exercisesUnifiedSupervision : FactStatus
  /-- 主体属于县级以上人民政府有关部门。 -/
  otherDepartmentQualifies : FactStatus
  /-- 事项落入本部门职责范围。 -/
  withinOwnResponsibilities : FactStatus
  /-- 已实施监督管理。 -/
  exercisesDepartmentalSupervision : FactStatus

@[legal_model] def ecologicalUnifiedSupervisionBreach
    (f : EcologicalSupervisionFacts) : FactStatus :=
  dutyBreach (f.ecologicalDepartmentQualifies.and f.jurisdictionMatches)
    [f.exercisesUnifiedSupervision]

@[legal_model] def ecologicalUnifiedSupervisionModel :
    LegalModel (EcologicalSupervisionFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 469) "1"
        "国务院生态环境主管部门对全国固体废物污染防治工作实施统一监督管理。地方人民政府生态环境主管部门对本行政区域固体废物污染防治工作实施统一监督管理。"
     methods := [.literal]
     conclusion := "第469条第1款规定国务院生态环境主管部门对全国、地方人民政府生态环境主管部门对本行政区域固体废物污染防治实施统一监督管理；主体与管辖范围成立且未实施统一监督管理时触发违反。"
     scopeNote := "只判断生态环境主管部门统一监督管理职责的履行状态；不判断部门内部权限划分、监督检查频次或具体执法措施，也不替代第469条第2款其他部门职责。"
     assumptions := ["主体是否为国务院或地方人民政府生态环境主管部门及其管辖范围由外部事实核定。"]
     externalFacts := ["主体是否属于生态环境主管部门、监督管理范围是否与全国或本行政区域相符、是否实施统一监督管理。"] },
   ecologicalUnifiedSupervisionBreach⟩

@[legal_model] def departmentalSupervisionBreach (f : EcologicalSupervisionFacts) : FactStatus :=
  dutyBreach (f.otherDepartmentQualifies.and f.withinOwnResponsibilities)
    [f.exercisesDepartmentalSupervision]

@[legal_model] def departmentalSupervisionModel :
    LegalModel (EcologicalSupervisionFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 469) "2"
        "县级以上人民政府发展改革、工业和信息化、自然资源、住房城乡建设、交通运输、农业农村、商务、卫生健康、海关等有关部门在各自职责范围内对固体废物污染防治工作实施监督管理。"
     methods := [.literal]
     conclusion := "第469条第2款规定县级以上人民政府发展改革、工业和信息化、自然资源、住房城乡建设、交通运输、农业农村、商务、卫生健康、海关等有关部门在各自职责范围内实施监督管理；主体与职责范围成立且未实施监督管理时触发违反。"
     scopeNote := "只判断所列部门及“等”项其他部门在各自职责范围内的监督管理义务；不判断具体职责分工、部门间协同程序或监管对象。"
     assumptions := ["“等”项部门与“各自职责范围”由外部核定，不将明列九类部门视为封闭穷尽。"]
     externalFacts := ["主体是否属于县级以上人民政府有关部门、事项是否在各自职责范围内、是否实施监督管理。"] },
   departmentalSupervisionBreach⟩

theorem unifiedSupervision_iff (f : EcologicalSupervisionFacts) :
    ecologicalUnifiedSupervisionModel.expected f = .established ↔
      f.ecologicalDepartmentQualifies = .established ∧
        f.jurisdictionMatches = .established ∧
        f.exercisesUnifiedSupervision = .negated := by
  dsimp only [ecologicalUnifiedSupervisionModel, ecologicalUnifiedSupervisionBreach]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem departmentalSupervision_iff (f : EcologicalSupervisionFacts) :
    departmentalSupervisionModel.expected f = .established ↔
      f.otherDepartmentQualifies = .established ∧
        f.withinOwnResponsibilities = .established ∧
        f.exercisesDepartmentalSupervision = .negated := by
  dsimp only [departmentalSupervisionModel, departmentalSupervisionBreach]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 四、跨行政区域联防联控机制（第470条） -/

@[legal_model] structure CrossRegionMechanismFacts where
  /-- 主体属于省、自治区、直辖市人民政府。 -/
  provincialGovernmentsQualify : FactStatus
  /-- 已进行协商。 -/
  consulted : FactStatus
  /-- 已建立跨行政区域机制。 -/
  establishesMechanism : FactStatus
  /-- 机制统筹规划制定。 -/
  coordinatesPlanning : FactStatus
  /-- 机制统筹设施建设。 -/
  coordinatesFacilityConstruction : FactStatus
  /-- 机制统筹固体废物转移。 -/
  coordinatesWasteTransfer : FactStatus
  /-- 机制统筹原文“等”字涵盖的其他工作。 -/
  coordinatesOtherWork : FactStatus

@[legal_model] def crossRegionMechanismAuthorized
    (f : CrossRegionMechanismFacts) : FactStatus :=
  (f.provincialGovernmentsQualify.and f.consulted).and f.establishesMechanism

@[legal_model] structure CrossRegionMechanismResult where
  authorizedEstablishment : FactStatus
  coordinatesAllStatutoryWork : FactStatus

@[legal_model] def crossRegionMechanismModel :
    LegalModel (CrossRegionMechanismFacts → CrossRegionMechanismResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 470) "1"
        "省、自治区、直辖市之间可以协商建立跨行政区域固体废物污染联防联控机制，统筹规划制定、设施建设、固体废物转移等工作。"
     methods := [.literal]
     conclusion := "第470条授权省、自治区、直辖市之间协商建立跨行政区域固体废物污染联防联控机制，并列举规划制定、设施建设、固体废物转移等统筹工作；该条为授权性规范，“可以”不转化为强制建立义务。"
     scopeNote := "只判断跨省机制是否具备协商建立要件及是否覆盖所列统筹工作；不判断“可以”是否排除其他协同方式，不将该条解释为强制省级政府必须建立机制，也不判断具体协议形式或权利义务分配。"
     assumptions := ["协商、建立机制与覆盖事项由外部事实核定；“等”项工作不视为封闭列举。"]
     externalFacts := ["主体是否属于省、自治区、直辖市人民政府、是否协商、是否建立机制、是否统筹规划制定、设施建设、固体废物转移及其他工作。"] },
   fun f =>
     { authorizedEstablishment := crossRegionMechanismAuthorized f
       coordinatesAllStatutoryWork :=
         ((f.coordinatesPlanning.and f.coordinatesFacilityConstruction).and
           f.coordinatesWasteTransfer).and f.coordinatesOtherWork }⟩

theorem crossRegionMechanism_iff (f : CrossRegionMechanismFacts) :
    let r := crossRegionMechanismModel.expected f
    (r.authorizedEstablishment = .established ↔
      f.provincialGovernmentsQualify = .established ∧
        f.consulted = .established ∧
        f.establishesMechanism = .established) ∧
    (r.coordinatesAllStatutoryWork = .established ↔
      f.coordinatesPlanning = .established ∧
        f.coordinatesFacilityConstruction = .established ∧
        f.coordinatesWasteTransfer = .established ∧
        f.coordinatesOtherWork = .established) := by
  refine ⟨?_, ?_⟩
  · dsimp only [crossRegionMechanismModel, crossRegionMechanismAuthorized]
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  · dsimp only [crossRegionMechanismModel]
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem crossRegionMechanism_requiresConsultation (f : CrossRegionMechanismFacts)
    (_hp : f.provincialGovernmentsQualify = .established)
    (hc : f.consulted = .negated) :
    (crossRegionMechanismModel.expected f).authorizedEstablishment ≠ .established := by
  intro h
  have hiff := (crossRegionMechanism_iff f).1
  rw [hiff] at h
  exact absurd h.2.1 (by simp [hc])

/-! ## 五、固体废物污染防治规划（第471条） -/

@[legal_model] structure SolidWastePlanFacts where
  /-- 主体属于设区的市级以上地方人民政府。 -/
  cityOrAboveGovernment : FactStatus
  /-- 已编制固体废物污染防治规划。 -/
  preparesPlan : FactStatus
  /-- 已统筹转运设施规划建设。 -/
  coordinatesTransferFacilities : FactStatus
  /-- 已统筹集中处置设施规划建设。 -/
  coordinatesCentralizedDisposalFacilities : FactStatus
  /-- 已统筹原文“等”字涵盖的其他设施、场所。 -/
  coordinatesOtherFacilities : FactStatus
  /-- 已推动固体废物污染防治工作。 -/
  promotesPreventionWork : FactStatus

@[legal_model] def solidWastePlanBreach (f : SolidWastePlanFacts) : FactStatus :=
  dutyBreach f.cityOrAboveGovernment
    [f.preparesPlan, f.coordinatesTransferFacilities,
     f.coordinatesCentralizedDisposalFacilities, f.coordinatesOtherFacilities,
     f.promotesPreventionWork]

@[legal_model] def solidWastePlanModel :
    LegalModel (SolidWastePlanFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 471) "1"
        "设区的市级以上地方人民政府编制固体废物污染防治规划，统筹规划、建设固体废物转运、集中处置等设施、场所，推动固体废物污染防治工作。"
     methods := [.literal]
     conclusion := "第471条以设区的市级以上地方人民政府为义务主体，要求编制固体废物污染防治规划、统筹转运和集中处置等设施场所规划建设并推动防治工作；主体成立且任一已确定为未履行即触发违反。"
     scopeNote := "只判断规划编制与统筹、推动职责；不判断规划期限、内容深度、设施布局标准、审批程序或“等”项设施场所的具体范围。"
     assumptions := ["“等设施、场所”由外部核定，不将转运、集中处置视为封闭穷尽。"]
     externalFacts := ["主体是否为设区的市级以上地方人民政府、是否编制规划、是否统筹转运设施与集中处置设施及其他设施场所、是否推动防治工作。"] },
   solidWastePlanBreach⟩

theorem solidWastePlan_iff (f : SolidWastePlanFacts) :
    solidWastePlanModel.expected f = .established ↔
      f.cityOrAboveGovernment = .established ∧
        (f.preparesPlan = .negated ∨
         f.coordinatesTransferFacilities = .negated ∨
         f.coordinatesCentralizedDisposalFacilities = .negated ∨
         f.coordinatesOtherFacilities = .negated ∨
         f.promotesPreventionWork = .negated) := by
  dsimp only [solidWastePlanModel, solidWastePlanBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 六、鉴别、技术与含量控制标准（第472条） -/

@[legal_model] structure StandardFormulationFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  nationalEcologyDepartment : FactStatus
  /-- 已会同有关部门。 -/
  jointlyWithRelevantDepartments : FactStatus
  /-- 依据国家生态环境质量标准。 -/
  basedOnNationalEcologyQualityStandards : FactStatus
  /-- 依据国家经济、技术条件。 -/
  basedOnEconomicTechnicalConditions : FactStatus
  /-- 已制定固体废物鉴别标准。 -/
  identificationStandardFormulated : FactStatus
  /-- 已制定固体废物鉴别程序。 -/
  identificationProcedureFormulated : FactStatus
  /-- 已制定固体废物污染防治技术标准。 -/
  pollutionPreventionTechnicalStandardFormulated : FactStatus
  /-- 已制定工业固体废物中有毒有害物质含量控制标准。 -/
  industrialToxicContentControlStandardFormulated : FactStatus

@[legal_model] def standardFormulationBreach (f : StandardFormulationFacts) : FactStatus :=
  dutyBreach f.nationalEcologyDepartment
    [f.jointlyWithRelevantDepartments, f.basedOnNationalEcologyQualityStandards,
     f.basedOnEconomicTechnicalConditions, f.identificationStandardFormulated,
     f.identificationProcedureFormulated, f.pollutionPreventionTechnicalStandardFormulated,
     f.industrialToxicContentControlStandardFormulated]

@[legal_model] def standardFormulationModel :
    LegalModel (StandardFormulationFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 472) "1"
        "国务院生态环境主管部门会同有关部门根据国家生态环境质量标准和国家经济、技术条件，制定固体废物鉴别标准、鉴别程序、污染防治技术标准和工业固体废物中有毒有害物质含量控制标准。"
     methods := [.literal]
     conclusion := "第472条要求国务院生态环境主管部门会同有关部门，依据国家生态环境质量标准和国家经济、技术条件，制定固体废物鉴别标准、鉴别程序、污染防治技术标准和工业固体废物中有毒有害物质含量控制标准；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断四项标准或程序是否制定及法定依据条件是否满足；不判断标准数值、制定程序、公布形式或上位标准的具体内容。"
     assumptions := ["会同部门、质量标准内容、经济与技术条件是否满足及标准是否制定由外部事实核定；“根据”作为制定依据条件纳入合规判断，具体规范强度待法学复核。"]
     externalFacts := ["主体是否为国务院生态环境主管部门、是否会同有关部门、是否依据国家生态环境质量标准和国家经济、技术条件、四项标准或程序是否制定。"] },
   standardFormulationBreach⟩

theorem standardFormulation_iff (f : StandardFormulationFacts) :
    standardFormulationModel.expected f = .established ↔
      f.nationalEcologyDepartment = .established ∧
        (f.jointlyWithRelevantDepartments = .negated ∨
         f.basedOnNationalEcologyQualityStandards = .negated ∨
         f.basedOnEconomicTechnicalConditions = .negated ∨
         f.identificationStandardFormulated = .negated ∨
         f.identificationProcedureFormulated = .negated ∨
         f.pollutionPreventionTechnicalStandardFormulated = .negated ∨
         f.industrialToxicContentControlStandardFormulated = .negated) := by
  dsimp only [standardFormulationModel, standardFormulationBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 七、综合利用标准、利用义务与产物使用（第473条） -/

@[legal_model] structure ComprehensiveStandardFacts where
  /-- 存在应当明确的固体废物综合利用标准。 -/
  standardApplies : FactStatus
  /-- 标准已明确综合利用产品中的有毒有害物质限值。 -/
  specifiesProductToxicHarmfulLimits : FactStatus

@[legal_model] def comprehensiveStandardBreach
    (f : ComprehensiveStandardFacts) : FactStatus :=
  dutyBreach f.standardApplies [f.specifiesProductToxicHarmfulLimits]

@[legal_model] def comprehensiveStandardModel :
    LegalModel (ComprehensiveStandardFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 473) "1"
        "固体废物综合利用标准应当明确综合利用产品中的有毒有害物质限值。"
     methods := [.literal]
     conclusion := "第473条第1款要求固体废物综合利用标准明确综合利用产品中的有毒有害物质限值；标准适用且未明确限值时触发违反。"
     scopeNote := "只判断综合利用标准是否明确产品有毒有害物质限值；不判断限值数值、标准制定主体程序或产品具体种类。"
     assumptions := ["标准是否适用及是否明确限值由外部事实核定。"]
     externalFacts := ["是否存在适用的固体废物综合利用标准、该标准是否明确产品有毒有害物质限值。"] },
   comprehensiveStandardBreach⟩

@[legal_model] structure ComprehensiveUtilizationFacts where
  /-- 主体属于综合利用固体废物的单位或个人。 -/
  utilizerQualifies : FactStatus
  /-- 已遵守生态环境法律法规的规定。 -/
  compliesWithEcologyLawsAndRegulations : FactStatus
  /-- 符合固体废物综合利用标准。 -/
  meetsComprehensiveUtilizationStandard : FactStatus
  /-- 符合污染防治技术标准。 -/
  meetsPollutionPreventionTechnicalStandard : FactStatus
  /-- 主体属于使用固体废物综合利用产物的单位或个人。 -/
  productUserQualifies : FactStatus
  /-- 使用符合国家规定的用途。 -/
  meetsStatePrescribedUse : FactStatus
  /-- 符合国家规定的标准。 -/
  meetsStatePrescribedStandard : FactStatus

@[legal_model] def utilizationObligationBreach
    (f : ComprehensiveUtilizationFacts) : FactStatus :=
  dutyBreach f.utilizerQualifies
    [f.compliesWithEcologyLawsAndRegulations,
     f.meetsComprehensiveUtilizationStandard, f.meetsPollutionPreventionTechnicalStandard]

@[legal_model] def productUseBreach (f : ComprehensiveUtilizationFacts) : FactStatus :=
  dutyBreach f.productUserQualifies [f.meetsStatePrescribedUse, f.meetsStatePrescribedStandard]

@[legal_model] structure ComprehensiveUtilizationResult where
  utilizationObligationBreach : FactStatus
  productUseBreach : FactStatus

@[legal_model] def comprehensiveUtilizationModel :
    LegalModel (ComprehensiveUtilizationFacts → ComprehensiveUtilizationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 473) "2"
        "综合利用固体废物应当遵守生态环境法律法规的规定，符合固体废物综合利用标准和污染防治技术标准。使用固体废物综合利用产物应当符合国家规定的用途、标准。"
     methods := [.literal]
     conclusion := "第473条第2款分别规定：综合利用固体废物应遵守生态环境法律法规、符合综合利用标准和污染防治技术标准；使用综合利用产物应符合国家规定的用途、标准。两类主体义务分别判断。"
     scopeNote := "只判断综合利用行为与产物使用行为的合规要件；不判断具体综合利用技术、产品质量检验方法、用途目录或标准数值。"
     assumptions := ["主体身份、法律法规遵守情况、标准符合情况及产物用途与标准符合情况由外部事实核定。"]
     externalFacts := ["是否属于综合利用主体或产物使用主体、是否遵守生态环境法律法规、是否符合综合利用和污染防治技术标准、是否符国家规定用途与标准。"] },
   fun f =>
     { utilizationObligationBreach := utilizationObligationBreach f
       productUseBreach := productUseBreach f }⟩

theorem comprehensiveStandard_iff (f : ComprehensiveStandardFacts) :
    comprehensiveStandardModel.expected f = .established ↔
      f.standardApplies = .established ∧
        f.specifiesProductToxicHarmfulLimits = .negated := by
  dsimp only [comprehensiveStandardModel, comprehensiveStandardBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem comprehensiveUtilization_iff (f : ComprehensiveUtilizationFacts) :
    let r := comprehensiveUtilizationModel.expected f
    (r.utilizationObligationBreach = .established ↔
      f.utilizerQualifies = .established ∧
        (f.compliesWithEcologyLawsAndRegulations = .negated ∨
         f.meetsComprehensiveUtilizationStandard = .negated ∨
         f.meetsPollutionPreventionTechnicalStandard = .negated)) ∧
    (r.productUseBreach = .established ↔
      f.productUserQualifies = .established ∧
        (f.meetsStatePrescribedUse = .negated ∨
         f.meetsStatePrescribedStandard = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [comprehensiveUtilizationModel, utilizationObligationBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [comprehensiveUtilizationModel, productUseBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 八、全国固体废物污染防治信息平台（第474条） -/

@[legal_model] structure InfoPlatformFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  nationalEcologyDepartment : FactStatus
  /-- 已会同有关部门。 -/
  jointlyWithRelevantDepartments : FactStatus
  /-- 已建立全国固体废物污染防治信息平台。 -/
  establishesNationalPlatform : FactStatus
  /-- 平台覆盖危险废物。 -/
  platformCoversHazardousWaste : FactStatus
  /-- 平台覆盖原文“等”字涵盖的其他固体废物。 -/
  platformCoversOtherSolidWaste : FactStatus
  /-- 已推进全过程监控。 -/
  promotesFullProcessMonitoring : FactStatus
  /-- 已推进信息化追溯。 -/
  promotesInformationTraceability : FactStatus

@[legal_model] def infoPlatformBreach (f : InfoPlatformFacts) : FactStatus :=
  dutyBreach f.nationalEcologyDepartment
    [f.jointlyWithRelevantDepartments, f.establishesNationalPlatform,
     f.platformCoversHazardousWaste, f.platformCoversOtherSolidWaste,
     f.promotesFullProcessMonitoring, f.promotesInformationTraceability]

@[legal_model] def infoPlatformModel :
    LegalModel (InfoPlatformFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 474) "1"
        "国务院生态环境主管部门会同有关部门建立全国危险废物等固体废物污染防治信息平台，推进固体废物产生、收集、贮存、转移、利用、处置等全过程监控和信息化追溯。"
     methods := [.literal]
     conclusion := "第474条要求国务院生态环境主管部门会同有关部门建立全国危险废物等固体废物污染防治信息平台，并推进产生、收集、贮存、转移、利用、处置等全过程监控和信息化追溯；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断平台建立、覆盖范围与全过程监控、信息化追溯推进状态；不判断平台技术架构、数据字段、联网时限或六环节以外的“等”项环节。"
     assumptions := ["“危险废物等固体废物”与六环节以外的其他环节由外部核定，不将危险废物视为封闭范围。"]
     externalFacts := ["主体是否为国务院生态环境主管部门、是否会同有关部门、是否建立全国平台、是否覆盖危险废物及其他固体废物、是否推进全过程监控与信息化追溯。"] },
   infoPlatformBreach⟩

theorem infoPlatform_iff (f : InfoPlatformFacts) :
    infoPlatformModel.expected f = .established ↔
      f.nationalEcologyDepartment = .established ∧
        (f.jointlyWithRelevantDepartments = .negated ∨
         f.establishesNationalPlatform = .negated ∨
         f.platformCoversHazardousWaste = .negated ∨
         f.platformCoversOtherSolidWaste = .negated ∨
         f.promotesFullProcessMonitoring = .negated ∨
         f.promotesInformationTraceability = .negated) := by
  dsimp only [infoPlatformModel, infoPlatformBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 九、跨省级行政区域转移固体废物的申请、审批与信息报送（第476条） -/

@[legal_model] structure CrossProvinceTransferFacts where
  /-- 固体废物转移跨越省、自治区、直辖市行政区域。 -/
  transfersAcrossProvincialBoundary : FactStatus
  /-- 转移目的为贮存或者处置。 -/
  forStorageOrDisposal : FactStatus
  /-- 转移目的为利用。 -/
  forUtilization : FactStatus
  /-- 已向移出地省级人民政府生态环境主管部门提出申请。 -/
  applicationSubmittedToOriginDepartment : FactStatus
  /-- 已取得批准。 -/
  approvalGranted : FactStatus
  /-- 主体属于移出地省级人民政府生态环境主管部门。 -/
  originProvincialEcologyDepartmentQualifies : FactStatus
  /-- 主体属于接受地省级人民政府生态环境主管部门。 -/
  recipientProvincialEcologyDepartmentQualifies : FactStatus
  /-- 移出地主管部门已及时商经接受地主管部门。 -/
  consultsRecipientTimely : FactStatus
  /-- 已取得接受地省级人民政府生态环境主管部门同意。 -/
  recipientConsentObtained : FactStatus
  /-- 移出地主管部门已在规定期限内批准。 -/
  approvesWithinPrescribedPeriod : FactStatus
  /-- 已提前报送有关信息。 -/
  reportsInformationInAdvance : FactStatus
  /-- 通过固体废物污染防治信息平台等渠道报送。 -/
  throughPlatformOrEquivalent : FactStatus
  /-- 已报送移出地省级人民政府生态环境主管部门。 -/
  reportsToOriginDepartment : FactStatus
  /-- 已报送接受地省级人民政府生态环境主管部门。 -/
  reportsToRecipientDepartment : FactStatus

@[legal_model] def storageDisposalTransferTrigger
    (f : CrossProvinceTransferFacts) : FactStatus :=
  f.transfersAcrossProvincialBoundary.and f.forStorageOrDisposal

@[legal_model] def utilizationTransferTrigger
    (f : CrossProvinceTransferFacts) : FactStatus :=
  f.transfersAcrossProvincialBoundary.and f.forUtilization

@[legal_model] def authorityConsultationTrigger
    (f : CrossProvinceTransferFacts) : FactStatus :=
  (f.originProvincialEcologyDepartmentQualifies.and
    f.applicationSubmittedToOriginDepartment).and f.forStorageOrDisposal

@[legal_model] def unapprovedStorageDisposalTransferBreach
    (f : CrossProvinceTransferFacts) : FactStatus :=
  dutyBreach (storageDisposalTransferTrigger f)
    [f.applicationSubmittedToOriginDepartment, f.approvalGranted]

@[legal_model] def authorityConsultationBreach
    (f : CrossProvinceTransferFacts) : FactStatus :=
  dutyBreach (authorityConsultationTrigger f)
    [f.consultsRecipientTimely, f.recipientConsentObtained]

@[legal_model] def authorityApprovalBreach
    (f : CrossProvinceTransferFacts) : FactStatus :=
  dutyBreach ((authorityConsultationTrigger f).and f.recipientConsentObtained)
    [f.approvesWithinPrescribedPeriod]

@[legal_model] structure StorageDisposalTransferResult where
  unapprovedTransferBreach : FactStatus
  consultationBreach : FactStatus
  approvalBreach : FactStatus

@[legal_model] def storageDisposalTransferModel :
    LegalModel (CrossProvinceTransferFacts → StorageDisposalTransferResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 476) "1"
        "转移固体废物出省、自治区、直辖市行政区域贮存、处置的，应当向固体废物移出地省级人民政府生态环境主管部门提出申请。移出地省级人民政府生态环境主管部门应当及时商经接受地省级人民政府生态环境主管部门同意后，在规定期限内批准转移该固体废物出省、自治区、直辖市行政区域。未经批准的，不得转移。"
     methods := [.literal]
     conclusion := "第476条第1款：跨省级行政区域转移固体废物贮存、处置的，应向移出地省级生态环境主管部门申请；移出地部门应及时商经接受地省级部门同意后，在规定期限内批准；未经批准不得转移。模型分别判断转移者申请与获批义务、移出地部门及时商经并取得同意义务、在取得同意后按期批准义务。"
     scopeNote := "只判断跨省级转移贮存、处置路线的申请、审批与同意要件；不判断“及时”“规定期限”的具体时限、申请材料、审批程序或第476条第2款利用路线的信息报送。"
     assumptions := ["跨省级边界、转移目的、申请、批准、同意与期限履行情况均由外部事实核定；“接受地同意”作为移出地部门批准的前置条件，未获同意时不另行认定违反批准期限义务。"]
     externalFacts := ["是否跨省级行政区域转移、是否以贮存或处置为目的、是否提出申请、是否获批、移出地与接受地部门身份、是否及时商经并取得同意、是否在规定期限内批准。"] },
   fun f =>
     { unapprovedTransferBreach := unapprovedStorageDisposalTransferBreach f
       consultationBreach := authorityConsultationBreach f
       approvalBreach := authorityApprovalBreach f }⟩

@[legal_model] def utilizationReportingBreach
    (f : CrossProvinceTransferFacts) : FactStatus :=
  dutyBreach (utilizationTransferTrigger f)
    [f.reportsInformationInAdvance, f.throughPlatformOrEquivalent,
     f.reportsToOriginDepartment, f.reportsToRecipientDepartment]

@[legal_model] def utilizationReportingModel :
    LegalModel (CrossProvinceTransferFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 476) "2"
        "转移固体废物出省、自治区、直辖市行政区域利用的，应当通过固体废物污染防治信息平台等提前将有关信息报送固体废物移出地和接受地省级人民政府生态环境主管部门。"
     methods := [.literal]
     conclusion := "第476条第2款：跨省级行政区域转移固体废物利用的，应通过固体废物污染防治信息平台等提前将有关信息报送移出地和接受地省级生态环境主管部门；四项报送要件任一已确定未履行即触发违反。"
     scopeNote := "只判断跨省级转移利用路线的信息报送义务；不适用第1款贮存、处置的申请审批要求，也不判断平台字段、提前期限或“等”项渠道的具体范围。"
     assumptions := ["“信息平台等”渠道与提前程度由外部事实核定。"]
     externalFacts := ["是否跨省级行政区域转移、是否以利用为目的、是否提前报送信息、是否通过平台或等效渠道、是否报送移出地和接受地省级部门。"] },
   utilizationReportingBreach⟩

theorem storageDisposalTransfer_iff (f : CrossProvinceTransferFacts) :
    let r := storageDisposalTransferModel.expected f
    (r.unapprovedTransferBreach = .established ↔
      f.transfersAcrossProvincialBoundary = .established ∧
        f.forStorageOrDisposal = .established ∧
        (f.applicationSubmittedToOriginDepartment = .negated ∨
         f.approvalGranted = .negated)) ∧
    (r.consultationBreach = .established ↔
      f.originProvincialEcologyDepartmentQualifies = .established ∧
        f.applicationSubmittedToOriginDepartment = .established ∧
        f.forStorageOrDisposal = .established ∧
        (f.consultsRecipientTimely = .negated ∨
         f.recipientConsentObtained = .negated)) ∧
    (r.approvalBreach = .established ↔
      f.originProvincialEcologyDepartmentQualifies = .established ∧
        f.applicationSubmittedToOriginDepartment = .established ∧
        f.forStorageOrDisposal = .established ∧
        f.recipientConsentObtained = .established ∧
        f.approvesWithinPrescribedPeriod = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [storageDisposalTransferModel, unapprovedStorageDisposalTransferBreach,
      storageDisposalTransferTrigger]
    rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  · dsimp only [storageDisposalTransferModel, authorityConsultationBreach,
      authorityConsultationTrigger]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · dsimp only [storageDisposalTransferModel, authorityApprovalBreach,
      authorityConsultationTrigger]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

theorem utilizationReporting_iff (f : CrossProvinceTransferFacts) :
    utilizationReportingModel.expected f = .established ↔
      f.transfersAcrossProvincialBoundary = .established ∧
        f.forUtilization = .established ∧
        (f.reportsInformationInAdvance = .negated ∨
         f.throughPlatformOrEquivalent = .negated ∨
         f.reportsToOriginDepartment = .negated ∨
         f.reportsToRecipientDepartment = .negated) := by
  dsimp only [utilizationReportingModel, utilizationReportingBreach,
    utilizationTransferTrigger]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem transfer_utilizationOnly_noApprovalDuty (f : CrossProvinceTransferFacts)
    (h : f.forStorageOrDisposal = .negated) :
    (storageDisposalTransferModel.expected f).unapprovedTransferBreach ≠ .established ∧
      (storageDisposalTransferModel.expected f).consultationBreach ≠ .established ∧
      (storageDisposalTransferModel.expected f).approvalBreach ≠ .established := by
  have hiff := storageDisposalTransfer_iff f
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    exact absurd (hiff.1.mp hb).2.1 (by simp [h])
  · intro hb
    exact absurd (hiff.2.1.mp hb).2.2.1 (by simp [h])
  · intro hb
    exact absurd (hiff.2.2.mp hb).2.2.1 (by simp [h])

theorem transfer_storageOnly_noReportingDuty (f : CrossProvinceTransferFacts)
    (h : f.forUtilization = .negated) :
    utilizationReportingModel.expected f ≠ .established := by
  intro hb
  have hiff := utilizationReporting_iff f
  rw [hiff] at hb
  exact absurd hb.2.1 (by simp [h])

theorem approvalDuty_requiresRecipientConsent (f : CrossProvinceTransferFacts)
    (h : f.recipientConsentObtained = .negated) :
    (storageDisposalTransferModel.expected f).approvalBreach ≠ .established := by
  intro hb
  have hiff := storageDisposalTransfer_iff f
  rw [hiff.2.2] at hb
  exact absurd hb.2.2.2.1 (by simp [h])

/-! ## 十、境外固体废物进境禁止（第477条） -/

@[legal_model] structure ForeignWasteEntryFacts where
  /-- 固体废物来自中华人民共和国境外。 -/
  originatesOutsideChina : FactStatus
  /-- 固体废物进境。 -/
  entersChina : FactStatus
  /-- 进境目的为倾倒。 -/
  purposeDumping : FactStatus
  /-- 进境目的为堆放。 -/
  purposeStacking : FactStatus
  /-- 进境目的为处置。 -/
  purposeDisposal : FactStatus

@[legal_model] def prohibitedEntryPurpose (f : ForeignWasteEntryFacts) : FactStatus :=
  f.purposeDumping.or (f.purposeStacking.or f.purposeDisposal)

@[legal_model] def foreignWasteEntryViolation (f : ForeignWasteEntryFacts) : FactStatus :=
  (f.originatesOutsideChina.and f.entersChina).and (prohibitedEntryPurpose f)

@[legal_model] def foreignWasteEntryModel :
    LegalModel (ForeignWasteEntryFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 477) "1"
        "禁止中华人民共和国境外的固体废物进境倾倒、堆放、处置。"
     methods := [.literal]
     conclusion := "第477条禁止中华人民共和国境外的固体废物进境倾倒、堆放、处置；固态废物境外来源、进境行为与倾倒、堆放或处置目的三项要件同时成立时禁止违反成立。"
     scopeNote := "只判断第477条境外固体废物进境倾倒、堆放、处置禁令；不判断固体废物属性鉴别（另见第479条）、海关监管程序、第478条零进口政策实施或具体罚则。"
     assumptions := ["境外来源、进境行为及三类目的由外部事实核定；三类目的按择一处理。"]
     externalFacts := ["固体废物是否来自境外、是否进境、进境目的是否为倾倒、堆放或者处置。"] },
   foreignWasteEntryViolation⟩

theorem foreignWasteEntry_iff (f : ForeignWasteEntryFacts) :
    foreignWasteEntryModel.expected f = .established ↔
      f.originatesOutsideChina = .established ∧
        f.entersChina = .established ∧
        (f.purposeDumping = .established ∨
         f.purposeStacking = .established ∨
         f.purposeDisposal = .established) := by
  dsimp only [foreignWasteEntryModel, foreignWasteEntryViolation,
    prohibitedEntryPurpose]
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  simp only [or_established_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 十一、固体废物零进口及组织实施（第478条） -/

@[legal_model] structure ZeroImportFacts where
  /-- 进口固体废物。 -/
  importsSolidWaste : FactStatus
  /-- 主体属于国务院生态环境主管部门。 -/
  nationalEcologyDepartment : FactStatus
  /-- 已会同国务院商务主管部门。 -/
  jointlyWithCommerce : FactStatus
  /-- 已会同国务院发展改革主管部门。 -/
  jointlyWithDevelopmentReform : FactStatus
  /-- 已会同海关。 -/
  jointlyWithCustoms : FactStatus
  /-- 已会同原文“等”字涵盖的其他有关部门。 -/
  jointlyWithOtherDepartments : FactStatus
  /-- 已组织实施。 -/
  organizesImplementation : FactStatus

@[legal_model] def zeroImportContravention (f : ZeroImportFacts) : FactStatus :=
  f.importsSolidWaste

@[legal_model] def zeroImportImplementationBreach (f : ZeroImportFacts) : FactStatus :=
  dutyBreach f.nationalEcologyDepartment
    [f.jointlyWithCommerce, f.jointlyWithDevelopmentReform, f.jointlyWithCustoms,
     f.jointlyWithOtherDepartments, f.organizesImplementation]

@[legal_model] structure ZeroImportResult where
  contravention : FactStatus
  implementationBreach : FactStatus

@[legal_model] def zeroImportModel :
    LegalModel (ZeroImportFacts → ZeroImportResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 478) "1"
        "国家实行固体废物零进口，由国务院生态环境主管部门会同国务院商务、发展改革、海关等有关部门组织实施。"
     methods := [.literal]
     conclusion := "第478条确立国家固体废物零进口，并由国务院生态环境主管部门会同国务院商务、发展改革、海关等有关部门组织实施；模型分别判断进口固体废物的零进口冲突状态与部门组织实施职责。"
     scopeNote := "只判断固体废物进口是否与零进口要求相冲突以及部门组织实施职责；“零进口”是否排除经属性鉴别不属于固体废物的货物、是否完全禁止任何进口以及具体监管措施，须结合第479条与法学复核确定。"
     assumptions := ["进口货物是否属于固体废物由外部事实（必要时经第479条鉴别）核定；部门会同与组织实施情况由外部事实核定。"]
     externalFacts := ["是否进口固体废物、主体是否为国务院生态环境主管部门、是否会同商务、发展改革、海关及其他部门、是否组织实施。"] },
   fun f =>
     { contravention := zeroImportContravention f
       implementationBreach := zeroImportImplementationBreach f }⟩

theorem zeroImport_iff (f : ZeroImportFacts) :
    let r := zeroImportModel.expected f
    (r.contravention = .established ↔ f.importsSolidWaste = .established) ∧
    (r.implementationBreach = .established ↔
      f.nationalEcologyDepartment = .established ∧
        (f.jointlyWithCommerce = .negated ∨
         f.jointlyWithDevelopmentReform = .negated ∨
         f.jointlyWithCustoms = .negated ∨
         f.jointlyWithOtherDepartments = .negated ∨
         f.organizesImplementation = .negated)) := by
  constructor
  · dsimp only [zeroImportModel, zeroImportContravention]
    constructor <;> intro h <;> exact h
  · dsimp only [zeroImportModel, zeroImportImplementationBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 十二、海关对疑似固体废物进口货物的属性鉴别与管理（第479条） -/

@[legal_model] structure CustomsIdentificationFacts where
  /-- 主体属于海关。 -/
  customsQualifies : FactStatus
  /-- 发现进口货物疑似固体废物。 -/
  discoversSuspectedSolidWasteImport : FactStatus
  /-- 委托专业机构开展属性鉴别。 -/
  commissionsProfessionalInstitution : FactStatus
  /-- 属性鉴别结论已经作出。 -/
  identificationConclusionExists : FactStatus
  /-- 根据鉴别结论依法管理。 -/
  managesAccordingToConclusion : FactStatus
  /-- 管理行为符合法律规定。 -/
  managesAccordingToLaw : FactStatus

@[legal_model] def customsCommissionAuthorized
    (f : CustomsIdentificationFacts) : FactStatus :=
  (f.customsQualifies.and f.discoversSuspectedSolidWasteImport).and
    f.commissionsProfessionalInstitution

@[legal_model] def customsManagementBreach
    (f : CustomsIdentificationFacts) : FactStatus :=
  dutyBreach (f.customsQualifies.and f.identificationConclusionExists)
    [f.managesAccordingToConclusion, f.managesAccordingToLaw]

@[legal_model] structure CustomsIdentificationResult where
  commissionAuthorized : FactStatus
  managementBreach : FactStatus

@[legal_model] def customsIdentificationModel :
    LegalModel (CustomsIdentificationFacts → CustomsIdentificationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 479) "1"
        "海关发现进口货物疑似固体废物的，可以委托专业机构开展属性鉴别，并根据鉴别结论依法管理。"
     methods := [.literal]
     conclusion := "第479条：海关发现进口货物疑似固体废物的，可以委托专业机构开展属性鉴别，并根据鉴别结论依法管理。“可以委托”为裁量授权而非强制义务；鉴别结论作出后，海关负有依结论依法管理的义务。"
     scopeNote := "只判断委托鉴别是否获得授权及鉴别结论作出后的管理义务；不判断“疑似”的判断标准、专业机构资质、鉴别程序或第478条零进口的具体适用。"
     assumptions := ["是否属于海关、是否发现疑似固体废物、是否委托鉴别、鉴别结论是否存在及是否依结论依法管理由外部事实核定；未作出鉴别结论时不触发依结论管理义务。"]
     externalFacts := ["主体是否为海关、是否发现进口货物疑似固体废物、是否委托专业机构开展属性鉴别、是否存在鉴别结论、是否根据鉴别结论依法管理。"] },
   fun f =>
     { commissionAuthorized := customsCommissionAuthorized f
       managementBreach := customsManagementBreach f }⟩

theorem customsIdentification_iff (f : CustomsIdentificationFacts) :
    let r := customsIdentificationModel.expected f
    (r.commissionAuthorized = .established ↔
      f.customsQualifies = .established ∧
        f.discoversSuspectedSolidWasteImport = .established ∧
        f.commissionsProfessionalInstitution = .established) ∧
    (r.managementBreach = .established ↔
      f.customsQualifies = .established ∧
        f.identificationConclusionExists = .established ∧
        (f.managesAccordingToConclusion = .negated ∨
         f.managesAccordingToLaw = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [customsIdentificationModel, customsCommissionAuthorized]
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  · dsimp only [customsIdentificationModel, customsManagementBreach]
    rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem customsManagement_requires_conclusion (f : CustomsIdentificationFacts)
    (h : f.identificationConclusionExists = .negated) :
    (customsIdentificationModel.expected f).managementBreach ≠ .established := by
  intro hb
  have hiff := (customsIdentification_iff f).2
  rw [hiff] at hb
  exact absurd hb.2.1 (by simp [h])

/-! ## 十三、国土空间规划与相关规划中的固废设施统筹和用地保障（第482条） -/

@[legal_model] structure SpatialPlanningFacts where
  /-- 主体属于各级人民政府及其有关部门。 -/
  governmentOrDepartmentQualifies : FactStatus
  /-- 正在编制国土空间规划。 -/
  compilesTerritorialSpatialPlan : FactStatus
  /-- 正在编制相关规划。 -/
  compilesRelatedPlan : FactStatus
  /-- 已统筹生活垃圾设施、场所建设需求。 -/
  coordinatesDomesticWasteFacilities : FactStatus
  /-- 已统筹建筑垃圾设施、场所建设需求。 -/
  coordinatesConstructionWasteFacilities : FactStatus
  /-- 已统筹危险废物设施、场所建设需求。 -/
  coordinatesHazardousWasteFacilities : FactStatus
  /-- 已统筹原文“等”字涵盖的其他固体废物设施、场所建设需求。 -/
  coordinatesOtherSolidWasteFacilities : FactStatus
  /-- 已统筹转运、集中处置设施、场所建设需求。 -/
  coordinatesTransferAndCentralizedDisposalFacilities : FactStatus
  /-- 已统筹原文“等”字涵盖的其他设施、场所类型。 -/
  coordinatesOtherFacilityTypes : FactStatus
  /-- 已保障转运、集中处置等设施、场所用地。 -/
  safeguardsFacilityLand : FactStatus

@[legal_model] def spatialPlanningTrigger (f : SpatialPlanningFacts) : FactStatus :=
  f.governmentOrDepartmentQualifies.and
    (f.compilesTerritorialSpatialPlan.or f.compilesRelatedPlan)

@[legal_model] def spatialPlanningBreach (f : SpatialPlanningFacts) : FactStatus :=
  dutyBreach (spatialPlanningTrigger f)
    [f.coordinatesDomesticWasteFacilities, f.coordinatesConstructionWasteFacilities,
     f.coordinatesHazardousWasteFacilities, f.coordinatesOtherSolidWasteFacilities,
     f.coordinatesTransferAndCentralizedDisposalFacilities,
     f.coordinatesOtherFacilityTypes, f.safeguardsFacilityLand]

@[legal_model] def spatialPlanningModel :
    LegalModel (SpatialPlanningFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 482) "1"
        "各级人民政府及其有关部门编制国土空间规划和相关规划，应当统筹生活垃圾、建筑垃圾、危险废物等固体废物转运、集中处置等设施、场所建设需求，保障转运、集中处置等设施、场所用地。"
     methods := [.literal]
     conclusion := "第482条以正在编制国土空间规划或相关规划的各级人民政府及其有关部门为义务主体，要求统筹生活垃圾、建筑垃圾、危险废物等固体废物转运、集中处置等设施、场所建设需求并保障用地；编制行为与主体条件成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断规划编制中设施建设需求统筹与用地保障义务；不判断国土空间规划审批、规划期限、用地指标、设施选址或“等”项废物和设施类型的具体范围。"
     assumptions := ["正在编制国土空间规划或相关规划为触发条件，未进行规划编制时本条义务不触发；“等固体废物”“等设施、场所”由外部核定。"]
     externalFacts := ["主体是否为各级人民政府及其有关部门、是否正在编制国土空间规划或相关规划、是否统筹三类及“等”项固体废物设施建设需求、是否统筹转运和集中处置及其他设施类型、是否保障用地。"] },
   spatialPlanningBreach⟩

theorem spatialPlanning_iff (f : SpatialPlanningFacts) :
    spatialPlanningModel.expected f = .established ↔
      f.governmentOrDepartmentQualifies = .established ∧
        (f.compilesTerritorialSpatialPlan = .established ∨
         f.compilesRelatedPlan = .established) ∧
        (f.coordinatesDomesticWasteFacilities = .negated ∨
         f.coordinatesConstructionWasteFacilities = .negated ∨
         f.coordinatesHazardousWasteFacilities = .negated ∨
         f.coordinatesOtherSolidWasteFacilities = .negated ∨
         f.coordinatesTransferAndCentralizedDisposalFacilities = .negated ∨
         f.coordinatesOtherFacilityTypes = .negated ∨
         f.safeguardsFacilityLand = .negated) := by
  dsimp only [spatialPlanningModel, spatialPlanningBreach, spatialPlanningTrigger]
  rw [dutyBreach_iff]
  simp only [FactStatus.and_eq_established_iff, or_established_iff,
    negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem spatialPlanning_notTriggeredWithoutPlan (f : SpatialPlanningFacts)
    (h1 : f.compilesTerritorialSpatialPlan = .negated)
    (h2 : f.compilesRelatedPlan = .negated) :
    spatialPlanningModel.expected f ≠ .established := by
  intro hb
  have hiff := spatialPlanning_iff f
  rw [hiff] at hb
  rcases hb.2.1 with hp | hp <;> simp [h1, h2] at hp

/-! ## 十四、各级人民政府固体废物污染防治资金用途（第483条） -/

/-- 第483条明列的政府安排固体废物污染防治资金用途；第五项为政府规定的开放事项。 -/
@[legal_model, legal_non_action] inductive FundingPurpose where
  | techResearch
  | classification
  | facilityConstruction
  | emergencyMedicalWasteDisposal
  | otherGovernmentPrescribed
  deriving DecidableEq, Repr

@[legal_model] def fundingPurposes : LegalModel (List FundingPurpose) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 483) "1"
        "各级人民政府应当加强固体废物污染防治，安排必要的资金用于下列事项：（一）固体废物污染防治的科学技术研究开发；（二）生活垃圾分类；（三）固体废物贮存、利用、集中处置等设施建设；（四）重大传染病疫情等突发事件产生的医疗废物等危险废物应急处置；（五）各级人民政府规定的涉及固体废物污染防治的其他事项。"
     methods := [.literal]
     conclusion := "第483条明列五类固体废物污染防治资金用途：科学技术研究开发；生活垃圾分类；固体废物贮存、利用、集中处置等设施建设；重大传染病疫情等突发事件产生的医疗废物等危险废物应急处置；以及各级人民政府规定的其他事项。"
     scopeNote := "只登记五类用途；第五项“其他事项”由各级人民政府规定，属开放事项。"
     externalFacts := ["资金用于哪一类事项；第五项事项是否经各级人民政府规定。"] },
   [.techResearch, .classification, .facilityConstruction,
     .emergencyMedicalWasteDisposal, .otherGovernmentPrescribed]⟩

@[legal_model] def fundingPurposeMapping : LegalModel.EnumerationMapping fundingPurposes :=
  { entries :=
      [("固体废物污染防治的科学技术研究开发", [.techResearch]),
       ("生活垃圾分类", [.classification]),
       ("固体废物贮存、利用、集中处置等设施建设", [.facilityConstruction]),
       ("重大传染病疫情等突发事件产生的医疗废物等危险废物应急处置",
        [.emergencyMedicalWasteDisposal]),
       ("各级人民政府规定的涉及固体废物污染防治的其他事项",
        [.otherGovernmentPrescribed])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def fundingPurposeQualifies (p : FundingPurpose)
    (otherPrescribedByGovernment : FactStatus) : FactStatus :=
  match p with
  | .techResearch | .classification | .facilityConstruction
  | .emergencyMedicalWasteDisposal => .established
  | .otherGovernmentPrescribed => otherPrescribedByGovernment

@[legal_model] structure SolidWasteFundingFacts where
  /-- 主体属于各级人民政府。 -/
  localGovernmentQualifies : FactStatus
  /-- 已安排必要的资金。 -/
  arrangesNecessaryFunds : FactStatus
  /-- 资金拟用于的用途。 -/
  purpose : FundingPurpose
  /-- 第五项“其他事项”已经各级人民政府规定。 -/
  otherPurposePrescribedByGovernment : FactStatus

@[legal_model] def solidWasteFundingBreach (f : SolidWasteFundingFacts) : FactStatus :=
  dutyBreach f.localGovernmentQualifies
    [f.arrangesNecessaryFunds,
     fundingPurposeQualifies f.purpose f.otherPurposePrescribedByGovernment]

@[legal_model] def solidWasteFundingModel :
    LegalModel (SolidWasteFundingFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 483) "1"
        "各级人民政府应当加强固体废物污染防治，安排必要的资金用于下列事项：（一）固体废物污染防治的科学技术研究开发；（二）生活垃圾分类；（三）固体废物贮存、利用、集中处置等设施建设；（四）重大传染病疫情等突发事件产生的医疗废物等危险废物应急处置；（五）各级人民政府规定的涉及固体废物污染防治的其他事项。"
     methods := [.literal]
     conclusion := "第483条要求各级人民政府加强固体废物污染防治，安排必要资金用于五类法定事项。模型检验资金安排义务及资金用途是否落入法定范围；未安排必要资金或者用于法定范围外事项且主体成立时触发违反。"
     scopeNote := "只判断资金安排与用途范围；不判断“必要资金”的具体数额、预算程序、“加强固体废物污染防治”的一般政策性表述或其他财政条款。"
     assumptions := ["资金是否必要及用途性质由外部事实核定；第五项“其他事项”须经各级人民政府规定。"]
     externalFacts := ["主体是否为各级人民政府、是否安排必要资金、资金用途类别、第五项事项是否经各级人民政府规定。"] },
   solidWasteFundingBreach⟩

theorem solidWasteFunding_iff (f : SolidWasteFundingFacts) :
    solidWasteFundingModel.expected f = .established ↔
      f.localGovernmentQualifies = .established ∧
        (f.arrangesNecessaryFunds = .negated ∨
         fundingPurposeQualifies f.purpose f.otherPurposePrescribedByGovernment = .negated) := by
  dsimp only [solidWasteFundingModel, solidWasteFundingBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 十五、危险废物单位环境污染责任强制保险与实施办法（第484条） -/

@[legal_model] structure EnvironmentalInsuranceFacts where
  /-- 主体属于收集、贮存、运输、利用、处置危险废物的单位。 -/
  dangerousWasteUnitQualifies : FactStatus
  /-- 已按照规定投保环境污染责任强制保险。 -/
  insuresCompulsoryEnvironmentalLiabilityInsurance : FactStatus
  /-- 主体属于国务院金融监督管理机构。 -/
  nationalFinancialRegulatoryAuthority : FactStatus
  /-- 已会同国务院生态环境主管部门。 -/
  jointlyWithNationalEcologyDepartment : FactStatus
  /-- 已制定环境污染责任强制保险制度具体实施办法。 -/
  formulatesSpecificImplementationMeasures : FactStatus

@[legal_model] def unitInsuranceBreach (f : EnvironmentalInsuranceFacts) : FactStatus :=
  dutyBreach f.dangerousWasteUnitQualifies
    [f.insuresCompulsoryEnvironmentalLiabilityInsurance]

@[legal_model] def insuranceImplementationBreach
    (f : EnvironmentalInsuranceFacts) : FactStatus :=
  dutyBreach f.nationalFinancialRegulatoryAuthority
    [f.jointlyWithNationalEcologyDepartment, f.formulatesSpecificImplementationMeasures]

@[legal_model] structure EnvironmentalInsuranceResult where
  unitInsuranceBreach : FactStatus
  insuranceImplementationBreach : FactStatus

@[legal_model] def environmentalInsuranceModel :
    LegalModel (EnvironmentalInsuranceFacts → EnvironmentalInsuranceResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 484) "1"
        "收集、贮存、运输、利用、处置危险废物的单位，应当按照规定投保环境污染责任强制保险。环境污染责任强制保险制度的具体实施办法，由国务院金融监督管理机构会同国务院生态环境主管部门制定。"
     methods := [.literal]
     conclusion := "第484条第一句要求收集、贮存、运输、利用、处置危险废物的单位按照规定投保环境污染责任强制保险；第二句要求国务院金融监督管理机构会同国务院生态环境主管部门制定具体实施办法。两项义务分别判断。"
     scopeNote := "只判断危险废物单位的投保义务与实施办法制定职责；不判断保险金额、费率、承保范围、投保程序或“按照规定”所指具体规范。"
     assumptions := ["单位是否属于五类危险废物活动主体、是否按规定投保、机关身份、是否会同及是否制定实施办法由外部事实核定。"]
     externalFacts := ["主体是否属于收集、贮存、运输、利用、处置危险废物的单位、是否按规定投保、是否属于国务院金融监督管理机构、是否会同国务院生态环境主管部门、是否制定具体实施办法。"] },
   fun f =>
     { unitInsuranceBreach := unitInsuranceBreach f
       insuranceImplementationBreach := insuranceImplementationBreach f }⟩

theorem insurance_iff (f : EnvironmentalInsuranceFacts) :
    let r := environmentalInsuranceModel.expected f
    (r.unitInsuranceBreach = .established ↔
      f.dangerousWasteUnitQualifies = .established ∧
        f.insuresCompulsoryEnvironmentalLiabilityInsurance = .negated) ∧
    (r.insuranceImplementationBreach = .established ↔
      f.nationalFinancialRegulatoryAuthority = .established ∧
        (f.jointlyWithNationalEcologyDepartment = .negated ∨
         f.formulatesSpecificImplementationMeasures = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [environmentalInsuranceModel, unitInsuranceBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [environmentalInsuranceModel, insuranceImplementationBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem insurance_notRequiredForNonHazardousUnit (f : EnvironmentalInsuranceFacts)
    (h : f.dangerousWasteUnitQualifies = .negated) :
    (environmentalInsuranceModel.expected f).unitInsuranceBreach ≠ .established := by
  intro hb
  have hiff := (insurance_iff f).1
  rw [hiff] at hb
  exact absurd hb.1 (by simp [h])

/-! ## 十六、固体废物污染防治信息公开和设施开放（第485条） -/

@[legal_model] structure SolidWasteDisclosureFacts where
  /-- 主体属于设区的市级人民政府生态环境主管部门。 -/
  cityEcologyDepartmentQualifies : FactStatus
  /-- 已会同住房城乡建设主管部门。 -/
  jointlyWithHousingRuralDepartment : FactStatus
  /-- 已会同农业农村主管部门。 -/
  jointlyWithAgricultureRuralDepartment : FactStatus
  /-- 已会同卫生健康主管部门。 -/
  jointlyWithHealthDepartment : FactStatus
  /-- 已会同原文“等”字涵盖的其他有关部门。 -/
  jointlyWithOtherDepartments : FactStatus
  /-- 已定期向社会公开。 -/
  periodicallyDiscloses : FactStatus
  /-- 已公开固体废物种类。 -/
  disclosesWasteTypes : FactStatus
  /-- 已公开固体废物产生量。 -/
  disclosesGenerationAmount : FactStatus
  /-- 已公开处置能力。 -/
  disclosesDisposalCapacity : FactStatus
  /-- 已公开利用处置状况。 -/
  disclosesUtilizationDisposalStatus : FactStatus
  /-- 已公开原文“等”字涵盖的其他信息。 -/
  disclosesOtherInformation : FactStatus
  /-- 主体属于产生、收集、贮存、运输、利用、处置固体废物的单位。 -/
  solidWasteUnitQualifies : FactStatus
  /-- 已依法及时向社会公开固体废物污染防治信息。 -/
  disclosesPollutionPreventionInformationTimelyAccordingToLaw : FactStatus
  /-- 已接受社会监督。 -/
  acceptsSocialSupervision : FactStatus
  /-- 主体属于利用、处置固体废物的单位。 -/
  utilizingOrDisposingUnitQualifies : FactStatus
  /-- 已依法向公众开放设施、场所。 -/
  opensFacilitiesAndPlacesAccordingToLaw : FactStatus
  /-- 已提高公众生态环境保护意识和参与程度。 -/
  raisesPublicEcoAwarenessAndParticipation : FactStatus

@[legal_model] def authorityDisclosureBreach
    (f : SolidWasteDisclosureFacts) : FactStatus :=
  dutyBreach f.cityEcologyDepartmentQualifies
    [f.jointlyWithHousingRuralDepartment, f.jointlyWithAgricultureRuralDepartment,
     f.jointlyWithHealthDepartment, f.jointlyWithOtherDepartments,
     f.periodicallyDiscloses, f.disclosesWasteTypes, f.disclosesGenerationAmount,
     f.disclosesDisposalCapacity, f.disclosesUtilizationDisposalStatus,
     f.disclosesOtherInformation]

@[legal_model] def authorityDisclosureModel :
    LegalModel (SolidWasteDisclosureFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 485) "1"
        "设区的市级人民政府生态环境主管部门会同住房城乡建设、农业农村、卫生健康等有关部门，定期向社会公开固体废物的种类、产生量、处置能力、利用处置状况等信息。"
     methods := [.literal]
     conclusion := "第485条第1款要求设区的市级人民政府生态环境主管部门会同住房城乡建设、农业农村、卫生健康等有关部门，定期向社会公开固体废物种类、产生量、处置能力、利用处置状况等信息；主体成立且任一已确定为未履行即触发违反。"
     scopeNote := "只判断设区的市级生态环境主管部门会同有关部门定期公开法定信息的职责；不判断公开渠道、数据精度、公开频次或“等”项信息的范围。"
     assumptions := ["“等有关部门”“等信息”由外部核定；定期与公开内容分别核定。"]
     externalFacts := ["主体是否为设区的市级人民政府生态环境主管部门、是否会同住房城乡建设、农业农村、卫生健康及其他部门、是否定期公开、是否公开种类、产生量、处置能力、利用处置状况及其他信息。"] },
   authorityDisclosureBreach⟩

@[legal_model] def unitDisclosureBreach (f : SolidWasteDisclosureFacts) : FactStatus :=
  dutyBreach f.solidWasteUnitQualifies
    [f.disclosesPollutionPreventionInformationTimelyAccordingToLaw,
     f.acceptsSocialSupervision]

@[legal_model] def unitDisclosureModel :
    LegalModel (SolidWasteDisclosureFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 485) "2"
        "产生、收集、贮存、运输、利用、处置固体废物的单位，应当依法及时向社会公开固体废物污染防治信息，接受社会监督。"
     methods := [.literal]
     conclusion := "第485条第2款要求产生、收集、贮存、运输、利用、处置固体废物的单位依法及时向社会公开固体废物污染防治信息并接受社会监督；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断六环节单位的依法及时公开和接受社会监督义务；不判断“依法”“及时”的具体时限、公开内容清单或监督渠道。"
     assumptions := ["“依法”“及时”及接受社会监督的履行状态由外部事实核定。"]
     externalFacts := ["主体是否属于产生至处置六环节单位、是否依法及时公开污染防治信息、是否接受社会监督。"] },
   unitDisclosureBreach⟩

@[legal_model] def facilityOpeningBreach (f : SolidWasteDisclosureFacts) : FactStatus :=
  dutyBreach f.utilizingOrDisposingUnitQualifies
    [f.opensFacilitiesAndPlacesAccordingToLaw,
     f.raisesPublicEcoAwarenessAndParticipation]

@[legal_model] def facilityOpeningModel :
    LegalModel (SolidWasteDisclosureFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 485) "3"
        "利用、处置固体废物的单位，应当依法向公众开放设施、场所，提高公众生态环境保护意识和参与程度。"
     methods := [.literal]
     conclusion := "第485条第3款要求利用、处置固体废物的单位依法向公众开放设施、场所，并提高公众生态环境保护意识和参与程度；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断利用、处置固体废物单位的公众开放与公众意识参与提升义务；不判断开放时间、预约方式、安全限制或宣传形式。"
     assumptions := ["开放行为及公众意识与参与提升情况由外部事实核定；不将产生、收集、贮存、运输单位纳入本款义务主体。"]
     externalFacts := ["主体是否属于利用、处置固体废物的单位、是否依法向公众开放设施场所、是否提高公众生态环境保护意识和参与程度。"] },
   facilityOpeningBreach⟩

theorem authorityDisclosure_iff (f : SolidWasteDisclosureFacts) :
    authorityDisclosureModel.expected f = .established ↔
      f.cityEcologyDepartmentQualifies = .established ∧
        (f.jointlyWithHousingRuralDepartment = .negated ∨
         f.jointlyWithAgricultureRuralDepartment = .negated ∨
         f.jointlyWithHealthDepartment = .negated ∨
         f.jointlyWithOtherDepartments = .negated ∨
         f.periodicallyDiscloses = .negated ∨
         f.disclosesWasteTypes = .negated ∨
         f.disclosesGenerationAmount = .negated ∨
         f.disclosesDisposalCapacity = .negated ∨
         f.disclosesUtilizationDisposalStatus = .negated ∨
         f.disclosesOtherInformation = .negated) := by
  dsimp only [authorityDisclosureModel, authorityDisclosureBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem unitDisclosure_iff (f : SolidWasteDisclosureFacts) :
    unitDisclosureModel.expected f = .established ↔
      f.solidWasteUnitQualifies = .established ∧
        (f.disclosesPollutionPreventionInformationTimelyAccordingToLaw = .negated ∨
         f.acceptsSocialSupervision = .negated) := by
  dsimp only [unitDisclosureModel, unitDisclosureBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem facilityOpening_iff (f : SolidWasteDisclosureFacts) :
    facilityOpeningModel.expected f = .established ↔
      f.utilizingOrDisposingUnitQualifies = .established ∧
        (f.opensFacilitiesAndPlacesAccordingToLaw = .negated ∨
         f.raisesPublicEcoAwarenessAndParticipation = .negated) := by
  dsimp only [facilityOpeningModel, facilityOpeningBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 十七、工业固体废物危害界定、技术政策与定义（第487条） -/

@[legal_model] structure IndustrialWastePolicyFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  nationalEcologyDepartment : FactStatus
  /-- 已会同国务院发展改革主管部门。 -/
  jointlyWithDevelopmentReform : FactStatus
  /-- 已会同国务院工业和信息化主管部门。 -/
  jointlyWithIndustryAndInformation : FactStatus
  /-- 已会同原文“等”字涵盖的其他有关部门。 -/
  jointlyWithOtherDepartments : FactStatus
  /-- 已对公众健康、生态环境的危害和影响程度等作出界定。 -/
  definesHarmAndImpactDegree : FactStatus
  /-- 已对原文“等”字涵盖的其他事项作出界定。 -/
  definesOtherMatters : FactStatus
  /-- 已制定防治工业固体废物污染的技术政策。 -/
  formulatesTechnicalPolicy : FactStatus
  /-- 已组织推广先进的防治工业固体废物污染的生产工艺和设备。 -/
  organizesPromotionOfAdvancedProcessesAndEquipment : FactStatus

@[legal_model] def industrialWastePolicyBreach
    (f : IndustrialWastePolicyFacts) : FactStatus :=
  dutyBreach f.nationalEcologyDepartment
    [f.jointlyWithDevelopmentReform, f.jointlyWithIndustryAndInformation,
     f.jointlyWithOtherDepartments, f.definesHarmAndImpactDegree,
     f.definesOtherMatters, f.formulatesTechnicalPolicy,
     f.organizesPromotionOfAdvancedProcessesAndEquipment]

@[legal_model] def industrialWastePolicyModel :
    LegalModel (IndustrialWastePolicyFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 487) "1"
        "国务院生态环境主管部门会同国务院发展改革、工业和信息化等有关部门对工业固体废物对公众健康、生态环境的危害和影响程度等作出界定，制定防治工业固体废物污染的技术政策，组织推广先进的防治工业固体废物污染的生产工艺和设备。"
     methods := [.literal]
     conclusion := "第487条第1款要求国务院生态环境主管部门会同国务院发展改革、工业和信息化等有关部门，对工业固体废物危害和影响程度等作出界定、制定防治技术政策、组织推广先进生产工艺和设备；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断危害和影响程度界定、技术政策制定与先进工艺设备推广职责；不判断界定方法、技术政策内容、推广范围或“等”项部门与事项。"
     assumptions := ["“等有关部门”“危害和影响程度等”由外部核定；界定、政策制定与推广情况由外部事实核定。"]
     externalFacts := ["主体是否为国务院生态环境主管部门、是否会同发展改革、工业和信息化及其他部门、是否界定危害和影响程度及其他事项、是否制定技术政策、是否组织推广先进工艺和设备。"] },
   industrialWastePolicyBreach⟩

@[legal_model] structure IndustrialWasteDefinitionFacts where
  /-- 固体废物在工业生产活动中产生。 -/
  producedInIndustrialProductionActivity : FactStatus

@[legal_model] def industrialWasteDefinition
    (f : IndustrialWasteDefinitionFacts) : FactStatus :=
  f.producedInIndustrialProductionActivity

@[legal_model] def industrialWasteDefinitionModel :
    LegalModel (IndustrialWasteDefinitionFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 487) "2"
        "本法所称工业固体废物，是指在工业生产活动中产生的固体废物。"
     methods := [.literal]
     conclusion := "第487条第2款将工业固体废物界定为在工业生产活动中产生的固体废物；产生活动是否属于工业生产活动构成判断工业固体废物属性的必要且充分条件。"
     scopeNote := "只判断是否属于工业生产活动中产生的固体废物；不判断工业生产活动的具体行业目录、其他活动中伴生废物属性或危险废物名录。"
     assumptions := ["产生活动是否属于工业生产活动由外部事实核定；本定义不改变第465条固体废物一般定义。"]
     externalFacts := ["被判断物质是否在工业生产活动中产生。"] },
   industrialWasteDefinition⟩

theorem industrialWastePolicy_iff (f : IndustrialWastePolicyFacts) :
    industrialWastePolicyModel.expected f = .established ↔
      f.nationalEcologyDepartment = .established ∧
        (f.jointlyWithDevelopmentReform = .negated ∨
         f.jointlyWithIndustryAndInformation = .negated ∨
         f.jointlyWithOtherDepartments = .negated ∨
         f.definesHarmAndImpactDegree = .negated ∨
         f.definesOtherMatters = .negated ∨
         f.formulatesTechnicalPolicy = .negated ∨
         f.organizesPromotionOfAdvancedProcessesAndEquipment = .negated) := by
  dsimp only [industrialWastePolicyModel, industrialWastePolicyBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem industrialWasteDefinition_iff (f : IndustrialWasteDefinitionFacts) :
    (industrialWasteDefinitionModel.expected f = .established ↔
      f.producedInIndustrialProductionActivity = .established) ∧
    (industrialWasteDefinitionModel.expected f = .negated ↔
      f.producedInIndustrialProductionActivity = .negated) := by
  dsimp only [industrialWasteDefinitionModel, industrialWasteDefinition]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## 十八、工业固体废物限额淘汰名录与淘汰义务（第488条） -/

@[legal_model] structure EliminationCatalogueFacts where
  /-- 主体属于国务院工业和信息化主管部门。 -/
  nationalIndustryInformationDepartment : FactStatus
  /-- 已会同有关部门。 -/
  jointlyWithRelevantDepartments : FactStatus
  /-- 已组织研究开发减少产生量和降低危害性的生产工艺和设备。 -/
  organizesResearchAndDevelopment : FactStatus
  /-- 已推广减少产生量和降低危害性的生产工艺和设备。 -/
  promotesReductionProcessesAndEquipment : FactStatus
  /-- 已制定公布限期淘汰落后生产工艺、设备的名录。 -/
  formulatesAndPublishesEliminationCatalogue : FactStatus

@[legal_model] def eliminationCatalogueBreach
    (f : EliminationCatalogueFacts) : FactStatus :=
  dutyBreach f.nationalIndustryInformationDepartment
    [f.jointlyWithRelevantDepartments, f.organizesResearchAndDevelopment,
     f.promotesReductionProcessesAndEquipment,
     f.formulatesAndPublishesEliminationCatalogue]

@[legal_model] def eliminationCatalogueModel :
    LegalModel (EliminationCatalogueFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 488) "1"
        "国务院工业和信息化主管部门会同有关部门组织研究开发、推广减少工业固体废物产生量和降低工业固体废物危害性的生产工艺和设备，制定公布限期淘汰产生严重污染环境的工业固体废物的落后生产工艺、设备的名录。"
     methods := [.literal]
     conclusion := "第488条第1款要求国务院工业和信息化主管部门会同有关部门组织研究开发、推广减少工业固体废物产生量和降低危害性的生产工艺和设备，并制定公布限期淘汰落后生产工艺、设备名录；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断研究开发推广与名录制定公布职责；不判断名录具体内容、淘汰期限、落后工艺设备识别标准或“有关部门”范围。"
     assumptions := ["“有关部门”及“严重污染环境”的识别由外部核定。"]
     externalFacts := ["主体是否为国务院工业和信息化主管部门、是否会同有关部门、是否组织研究开发、是否推广、是否制定并公布名录。"] },
   eliminationCatalogueBreach⟩

@[legal_model] structure PhaseOutFacts where
  /-- 主体属于生产者、进口者、销售者、使用者。 -/
  equipmentActorQualifies : FactStatus
  /-- 设备列入前款规定名录。 -/
  equipmentListedInCatalogue : FactStatus
  /-- 已在规定期限内停止生产、进口、销售、使用名录中的设备。 -/
  stopsEquipmentActivityWithinPeriod : FactStatus
  /-- 主体属于生产工艺的采用者。 -/
  processAdopterQualifies : FactStatus
  /-- 工艺列入前款规定名录。 -/
  processListedInCatalogue : FactStatus
  /-- 已在规定期限内停止采用名录中的工艺。 -/
  stopsAdoptingProcessWithinPeriod : FactStatus

@[legal_model] def equipmentPhaseOutBreach (f : PhaseOutFacts) : FactStatus :=
  dutyBreach (f.equipmentActorQualifies.and f.equipmentListedInCatalogue)
    [f.stopsEquipmentActivityWithinPeriod]

@[legal_model] def processPhaseOutBreach (f : PhaseOutFacts) : FactStatus :=
  dutyBreach (f.processAdopterQualifies.and f.processListedInCatalogue)
    [f.stopsAdoptingProcessWithinPeriod]

@[legal_model] structure PhaseOutResult where
  equipmentPhaseOutBreach : FactStatus
  processPhaseOutBreach : FactStatus

@[legal_model] def phaseOutModel :
    LegalModel (PhaseOutFacts → PhaseOutResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 488) "2"
        "生产者、进口者、销售者、使用者应当在国务院工业和信息化主管部门会同有关部门规定的期限内停止生产、进口、销售、使用列入前款规定名录中的设备。生产工艺的采用者应当在国务院工业和信息化主管部门会同有关部门规定的期限内停止采用列入前款规定名录中的工艺。"
     methods := [.literal]
     conclusion := "第488条第2款要求生产者、进口者、销售者、使用者在规定期限内停止生产、进口、销售、使用名录中的设备，生产工艺采用者在规定期限内停止采用名录中的工艺；设备主体与工艺采用者义务分别判断。"
     scopeNote := "只判断名录中设备和工艺的限期停止义务；不判断规定期限的具体日期、名录更新时点或未列入名录设备工艺的其他规范。"
     assumptions := ["设备或工艺是否列入名录、主体角色及是否在规定期限内停止由外部事实核定。"]
     externalFacts := ["主体是否属于生产者、进口者、销售者、使用者或工艺采用者、设备或工艺是否列入名录、是否在规定期限内停止相应行为。"] },
   fun f =>
     { equipmentPhaseOutBreach := equipmentPhaseOutBreach f
       processPhaseOutBreach := processPhaseOutBreach f }⟩

@[legal_model] structure PhaseOutTransferBanFacts where
  /-- 对象属于列入限期淘汰名录被淘汰的设备。 -/
  isListedEliminatedEquipment : FactStatus
  /-- 转让给他人使用。 -/
  transfersToOthersForUse : FactStatus

@[legal_model] def phaseOutTransferBanViolation
    (f : PhaseOutTransferBanFacts) : FactStatus :=
  f.isListedEliminatedEquipment.and f.transfersToOthersForUse

@[legal_model] def phaseOutTransferBanModel :
    LegalModel (PhaseOutTransferBanFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 488) "3"
        "列入限期淘汰名录被淘汰的设备，不得转让给他人使用。"
     methods := [.literal]
     conclusion := "第488条第3款禁止将列入限期淘汰名录被淘汰的设备转让给他人使用；设备属性和转让给他人使用行为同时成立时禁止违反成立。"
     scopeNote := "只判断被淘汰设备转让禁令；不判断转让合同效力、受让方主观状态、租赁或赠与等其他处分方式是否受其他条款约束。"
     assumptions := ["设备是否属于列入名录被淘汰的设备及是否转让给他人使用由外部事实核定。"]
     externalFacts := ["设备是否列入限期淘汰名录并被淘汰、是否转让给他人使用。"] },
   phaseOutTransferBanViolation⟩

theorem eliminationCatalogue_iff (f : EliminationCatalogueFacts) :
    eliminationCatalogueModel.expected f = .established ↔
      f.nationalIndustryInformationDepartment = .established ∧
        (f.jointlyWithRelevantDepartments = .negated ∨
         f.organizesResearchAndDevelopment = .negated ∨
         f.promotesReductionProcessesAndEquipment = .negated ∨
         f.formulatesAndPublishesEliminationCatalogue = .negated) := by
  dsimp only [eliminationCatalogueModel, eliminationCatalogueBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem phaseOutObligations_iff (f : PhaseOutFacts) :
    let r := phaseOutModel.expected f
    (r.equipmentPhaseOutBreach = .established ↔
      f.equipmentActorQualifies = .established ∧
        f.equipmentListedInCatalogue = .established ∧
        f.stopsEquipmentActivityWithinPeriod = .negated) ∧
    (r.processPhaseOutBreach = .established ↔
      f.processAdopterQualifies = .established ∧
        f.processListedInCatalogue = .established ∧
        f.stopsAdoptingProcessWithinPeriod = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [phaseOutModel, equipmentPhaseOutBreach]
    rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  · dsimp only [phaseOutModel, processPhaseOutBreach]
    rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem phaseOutTransferBan_iff (f : PhaseOutTransferBanFacts) :
    phaseOutTransferBanModel.expected f = .established ↔
      f.isListedEliminatedEquipment = .established ∧
        f.transfersToOthersForUse = .established := by
  dsimp only [phaseOutTransferBanModel, phaseOutTransferBanViolation]
  exact FactStatus.and_eq_established_iff _ _

theorem phaseOut_unlistedNotBreached (f : PhaseOutFacts)
    (he : f.equipmentListedInCatalogue = .negated)
    (hp : f.processListedInCatalogue = .negated) :
    (phaseOutModel.expected f).equipmentPhaseOutBreach ≠ .established ∧
      (phaseOutModel.expected f).processPhaseOutBreach ≠ .established := by
  have hiff := phaseOutObligations_iff f
  constructor
  · intro hb
    exact absurd (hiff.1.mp hb).2.1 (by simp [he])
  · intro hb
    exact absurd (hiff.2.mp hb).2.1 (by simp [hp])

/-! ## 十九、工业固体废物全过程责任制度、管理台账与禁止投放（第489条） -/

@[legal_model] structure IndustrialWasteLedgerFacts where
  /-- 主体属于产生工业固体废物的单位。 -/
  industrialWasteGeneratorQualifies : FactStatus
  /-- 已建立健全全过程污染防治责任制度。 -/
  establishesFullProcessResponsibilitySystem : FactStatus
  /-- 已建立工业固体废物管理台账。 -/
  establishesManagementLedger : FactStatus
  /-- 已如实记录种类、数量、流向、贮存、利用、处置等信息。 -/
  truthfullyRecordsStatutoryInformation : FactStatus
  /-- 已实现可追溯、可查询。 -/
  achievesTraceabilityAndQueryability : FactStatus
  /-- 已采取防治工业固体废物污染的措施。 -/
  takesPollutionPreventionMeasures : FactStatus
  /-- 投放工业固体废物。 -/
  putsIndustrialSolidWaste : FactStatus
  /-- 投放对象为生活垃圾收集设施。 -/
  intoDomesticWasteCollectionFacility : FactStatus

@[legal_model] def industrialWasteLedgerBreach
    (f : IndustrialWasteLedgerFacts) : FactStatus :=
  dutyBreach f.industrialWasteGeneratorQualifies
    [f.establishesFullProcessResponsibilitySystem, f.establishesManagementLedger,
     f.truthfullyRecordsStatutoryInformation, f.achievesTraceabilityAndQueryability,
     f.takesPollutionPreventionMeasures]

@[legal_model] def industrialWasteLedgerModel :
    LegalModel (IndustrialWasteLedgerFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 489) "1"
        "产生工业固体废物的单位应当建立健全工业固体废物产生、收集、贮存、运输、利用、处置全过程的污染防治责任制度，建立工业固体废物管理台账，如实记录产生工业固体废物的种类、数量、流向、贮存、利用、处置等信息，实现工业固体废物可追溯、可查询，并采取防治工业固体废物污染的措施。"
     methods := [.literal]
     conclusion := "第489条第1款要求产生工业固体废物的单位建立健全六环节全过程污染防治责任制度、建立管理台账、如实记录法定信息、实现可追溯可查询并采取防治污染措施；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断责任制度、台账、如实记录、可追溯可查询与防治措施义务；不判断台账格式、保存期限、信息技术系统或记录信息的具体字段。"
     assumptions := ["全过程六环节与“等信息”作为记录内容的外部事实核定；台账真实性由外部事实核定。"]
     externalFacts := ["主体是否为产生工业固体废物的单位、是否建立健全全过程责任制度、是否建立管理台账、是否如实记录法定信息、是否实现可追溯可查询、是否采取防治污染措施。"] },
   industrialWasteLedgerBreach⟩

@[legal_model] def industrialWasteDisposalBanViolation
    (f : IndustrialWasteLedgerFacts) : FactStatus :=
  f.putsIndustrialSolidWaste.and f.intoDomesticWasteCollectionFacility

@[legal_model] def industrialWasteDisposalBanModel :
    LegalModel (IndustrialWasteLedgerFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 489) "2"
        "禁止向生活垃圾收集设施中投放工业固体废物。"
     methods := [.literal]
     conclusion := "第489条第2款禁止向生活垃圾收集设施中投放工业固体废物；投放行为与对象为生活垃圾收集设施同时成立时禁止违反成立，不要求投放者具有工业固体废物产生单位身份。"
     scopeNote := "只判断工业固体废物投放生活垃圾收集设施的禁止要件；不判断生活垃圾收集设施范围、投放数量、混合程度或与第475条擅自处置禁止的竞合。"
     assumptions := ["投放物是否为工业固体废物及投放对象是否为生活垃圾收集设施由外部事实核定。"]
     externalFacts := ["是否投放工业固体废物、投放对象是否为生活垃圾收集设施。"] },
   industrialWasteDisposalBanViolation⟩

theorem industrialWasteLedger_iff (f : IndustrialWasteLedgerFacts) :
    industrialWasteLedgerModel.expected f = .established ↔
      f.industrialWasteGeneratorQualifies = .established ∧
        (f.establishesFullProcessResponsibilitySystem = .negated ∨
         f.establishesManagementLedger = .negated ∨
         f.truthfullyRecordsStatutoryInformation = .negated ∨
         f.achievesTraceabilityAndQueryability = .negated ∨
         f.takesPollutionPreventionMeasures = .negated) := by
  dsimp only [industrialWasteLedgerModel, industrialWasteLedgerBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem industrialWasteDisposalBan_iff (f : IndustrialWasteLedgerFacts) :
    industrialWasteDisposalBanModel.expected f = .established ↔
      f.putsIndustrialSolidWaste = .established ∧
        f.intoDomesticWasteCollectionFacility = .established := by
  dsimp only [industrialWasteDisposalBanModel, industrialWasteDisposalBanViolation]
  exact FactStatus.and_eq_established_iff _ _

/-! ## 二十、工业固体废物委托运输、利用、处置的核实与受托义务（第490条） -/

@[legal_model] structure EntrustingGeneratorFacts where
  /-- 主体属于产生工业固体废物的单位。 -/
  industrialWasteGeneratorQualifies : FactStatus
  /-- 委托他人运输、利用、处置工业固体废物。 -/
  entrustsOthersForTransportUtilizationDisposal : FactStatus
  /-- 已核实受托方主体资格。 -/
  verifiesTrusteeQualification : FactStatus
  /-- 已核实受托方技术能力。 -/
  verifiesTrusteeTechnicalCapability : FactStatus
  /-- 已依法签订书面合同。 -/
  signsWrittenContractAccordingToLaw : FactStatus
  /-- 已在合同中约定污染防治要求。 -/
  stipulatesPollutionPreventionRequirementsInContract : FactStatus
  /-- 主体属于受托方，运输、利用、处置工业固体废物。 -/
  trusteeQualifies : FactStatus
  /-- 已依照法律法规规定和合同约定履行污染防治要求。 -/
  performsPollutionPreventionPerLawsAndContract : FactStatus
  /-- 已将运输、利用、处置情况告知产生工业固体废物的单位。 -/
  informsGeneratorOfHandlingSituation : FactStatus

@[legal_model] def entrustingGeneratorBreach
    (f : EntrustingGeneratorFacts) : FactStatus :=
  dutyBreach
    (f.industrialWasteGeneratorQualifies.and
      f.entrustsOthersForTransportUtilizationDisposal)
    [f.verifiesTrusteeQualification, f.verifiesTrusteeTechnicalCapability,
     f.signsWrittenContractAccordingToLaw,
     f.stipulatesPollutionPreventionRequirementsInContract]

@[legal_model] def entrustingGeneratorModel :
    LegalModel (EntrustingGeneratorFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 490) "1"
        "产生工业固体废物的单位委托他人运输、利用、处置工业固体废物的，应当对受托方的主体资格和技术能力进行核实，依法签订书面合同，在合同中约定污染防治要求。"
     methods := [.literal]
     conclusion := "第490条第1款以产生工业固体废物的单位委托他人运输、利用、处置为触发，要求核实受托方主体资格和技术能力、依法签订书面合同并在合同中约定污染防治要求；任一已确定未履行即触发违反。"
     scopeNote := "只判断委托方核实、书面合同与约定污染防治要求义务；不判断受托方资质许可种类、合同效力、核实方式或具体污染防治条款内容。"
     assumptions := ["委托关系、受托方资格与技术能力、书面合同及合同条款由外部事实核定。"]
     externalFacts := ["主体是否为产生工业固体废物的单位、是否委托他人运输利用处置、是否核实主体资格和技术能力、是否依法签订书面合同、是否在合同中约定污染防治要求。"] },
   entrustingGeneratorBreach⟩

@[legal_model] def trusteeObligationBreach (f : EntrustingGeneratorFacts) : FactStatus :=
  dutyBreach f.trusteeQualifies
    [f.performsPollutionPreventionPerLawsAndContract, f.informsGeneratorOfHandlingSituation]

@[legal_model] def trusteeObligationModel :
    LegalModel (EntrustingGeneratorFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 490) "2"
        "受托方运输、利用、处置工业固体废物，应当依照法律法规规定和合同约定履行污染防治要求，并将运输、利用、处置情况告知产生工业固体废物的单位。"
     methods := [.literal]
     conclusion := "第490条第2款要求受托方运输、利用、处置工业固体废物时，依照法律法规规定和合同约定履行污染防治要求，并将运输、利用、处置情况告知产生工业固体废物的单位；任一已确定未履行即触发违反。"
     scopeNote := "只判断受托方履行污染防治要求与告知义务；不判断告知时限、告知方式、合同约定与法定要求冲突时的具体规则或委托方责任分担。"
     assumptions := ["受托关系、履行情况及是否告知由外部事实核定。"]
     externalFacts := ["主体是否为受托方、是否依照法律法规和合同履行污染防治要求、是否将运输利用处置情况告知产生单位。"] },
   trusteeObligationBreach⟩

theorem entrustingGenerator_iff (f : EntrustingGeneratorFacts) :
    entrustingGeneratorModel.expected f = .established ↔
      f.industrialWasteGeneratorQualifies = .established ∧
        f.entrustsOthersForTransportUtilizationDisposal = .established ∧
        (f.verifiesTrusteeQualification = .negated ∨
         f.verifiesTrusteeTechnicalCapability = .negated ∨
         f.signsWrittenContractAccordingToLaw = .negated ∨
         f.stipulatesPollutionPreventionRequirementsInContract = .negated) := by
  dsimp only [entrustingGeneratorModel, entrustingGeneratorBreach]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem trusteeObligation_iff (f : EntrustingGeneratorFacts) :
    trusteeObligationModel.expected f = .established ↔
      f.trusteeQualifies = .established ∧
        (f.performsPollutionPreventionPerLawsAndContract = .negated ∨
         f.informsGeneratorOfHandlingSituation = .negated) := by
  dsimp only [trusteeObligationModel, trusteeObligationBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二十一、排污许可证记载工业固体废物贮存、利用、处置要求（第491条） -/

@[legal_model] structure PermitRecordFacts where
  /-- 主体属于实行排污许可管理的产生工业固体废物的单位。 -/
  industrialWasteGeneratorUnderPermitManagement : FactStatus
  /-- 排污许可证记载贮存要求。 -/
  permitRecordsStorageRequirements : FactStatus
  /-- 排污许可证记载利用要求。 -/
  permitRecordsUtilizationRequirements : FactStatus
  /-- 排污许可证记载处置要求。 -/
  permitRecordsDisposalRequirements : FactStatus
  /-- 排污许可证记载原文“等”字涵盖的其他信息。 -/
  permitRecordsOtherInformation : FactStatus

@[legal_model] def permitRecordBreach (f : PermitRecordFacts) : FactStatus :=
  dutyBreach f.industrialWasteGeneratorUnderPermitManagement
    [f.permitRecordsStorageRequirements, f.permitRecordsUtilizationRequirements,
     f.permitRecordsDisposalRequirements, f.permitRecordsOtherInformation]

@[legal_model] def permitRecordModel :
    LegalModel (PermitRecordFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 491) "1"
        "实行排污许可管理的产生工业固体废物的单位的排污许可证中应当记载工业固体废物的贮存、利用、处置要求等信息。"
     methods := [.literal]
     conclusion := "第491条以实行排污许可管理的产生工业固体废物的单位为义务主体，要求其排污许可证记载贮存、利用、处置要求等信息；主体成立且任一已确定未记载即触发违反。"
     scopeNote := "只判断排污许可证记载事项义务；不判断排污许可证核发程序、许可条件、记载格式或其他许可证内容，也不将本款解释为对未实行排污许可管理单位的记载要求。"
     assumptions := ["是否实行排污许可管理、是否产生工业固体废物及许可证记载内容由外部事实核定。"]
     externalFacts := ["主体是否实行排污许可管理并产生工业固体废物、排污许可证是否记载贮存利用处置要求及其他信息。"] },
   permitRecordBreach⟩

theorem permitRecord_iff (f : PermitRecordFacts) :
    permitRecordModel.expected f = .established ↔
      f.industrialWasteGeneratorUnderPermitManagement = .established ∧
        (f.permitRecordsStorageRequirements = .negated ∨
         f.permitRecordsUtilizationRequirements = .negated ∨
         f.permitRecordsDisposalRequirements = .negated ∨
         f.permitRecordsOtherInformation = .negated) := by
  dsimp only [permitRecordModel, permitRecordBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem permitRecord_requiresPermitManagement (f : PermitRecordFacts)
    (h : f.industrialWasteGeneratorUnderPermitManagement = .negated) :
    permitRecordModel.expected f ≠ .established := by
  intro hb
  have hiff := permitRecord_iff f
  rw [hiff] at hb
  exact absurd hb.1 (by simp [h])

/-! ## 二十二、向所在地生态环境主管部门提供工业固体废物资料与措施（第492条） -/

@[legal_model] structure SubmissionFacts where
  /-- 主体属于产生工业固体废物的单位。 -/
  industrialWasteGeneratorQualifies : FactStatus
  /-- 已向所在地生态环境主管部门提供。 -/
  providesToLocalEcologyDepartment : FactStatus
  /-- 已提供工业固体废物种类。 -/
  providesTypes : FactStatus
  /-- 已提供工业固体废物数量。 -/
  providesQuantities : FactStatus
  /-- 已提供工业固体废物流向。 -/
  providesFlow : FactStatus
  /-- 已提供贮存情况。 -/
  providesStorage : FactStatus
  /-- 已提供利用情况。 -/
  providesUtilization : FactStatus
  /-- 已提供处置情况。 -/
  providesDisposal : FactStatus
  /-- 已提供原文“等”字涵盖的其他有关资料。 -/
  providesOtherRelevantInformation : FactStatus
  /-- 已提供减少工业固体废物产生的具体措施。 -/
  providesMeasuresToReduceGeneration : FactStatus
  /-- 已提供促进综合利用的具体措施。 -/
  providesMeasuresToPromoteComprehensiveUtilization : FactStatus

@[legal_model] def submissionBreach (f : SubmissionFacts) : FactStatus :=
  dutyBreach f.industrialWasteGeneratorQualifies
    [f.providesToLocalEcologyDepartment, f.providesTypes, f.providesQuantities,
     f.providesFlow, f.providesStorage, f.providesUtilization, f.providesDisposal,
     f.providesOtherRelevantInformation, f.providesMeasuresToReduceGeneration,
     f.providesMeasuresToPromoteComprehensiveUtilization]

@[legal_model] def submissionModel :
    LegalModel (SubmissionFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 492) "1"
        "产生工业固体废物的单位应当向所在地生态环境主管部门提供工业固体废物的种类、数量、流向、贮存、利用、处置等有关资料，以及减少工业固体废物产生、促进综合利用的具体措施。"
     methods := [.literal]
     conclusion := "第492条要求产生工业固体废物的单位向所在地生态环境主管部门提供种类、数量、流向、贮存、利用、处置等有关资料，以及减少产生、促进综合利用的具体措施；主体成立且任一已确定未提供即触发违反。"
     scopeNote := "只判断提供资料与具体措施义务；不判断提供时限、材料格式、报送系统、资料真实性审查或“等有关资料”的具体范围。"
     assumptions := ["“等有关资料”与“具体措施”的具体内容由外部核定；是否提供由外部事实核定。"]
     externalFacts := ["主体是否为产生工业固体废物的单位、是否向所在地生态环境主管部门提供、是否提供七类资料及其他资料、是否提供减少产生和促进综合利用的具体措施。"] },
   submissionBreach⟩

theorem submission_iff (f : SubmissionFacts) :
    submissionModel.expected f = .established ↔
      f.industrialWasteGeneratorQualifies = .established ∧
        (f.providesToLocalEcologyDepartment = .negated ∨
         f.providesTypes = .negated ∨
         f.providesQuantities = .negated ∨
         f.providesFlow = .negated ∨
         f.providesStorage = .negated ∨
         f.providesUtilization = .negated ∨
         f.providesDisposal = .negated ∨
         f.providesOtherRelevantInformation = .negated ∨
         f.providesMeasuresToReduceGeneration = .negated ∨
         f.providesMeasuresToPromoteComprehensiveUtilization = .negated) := by
  dsimp only [submissionModel, submissionBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二十三、工业固体废物检测、监测与分类管理措施（第493条） -/

@[legal_model] structure IndustrialWasteMonitoringFacts where
  /-- 主体属于产生、贮存、利用、处置工业固体废物的单位。 -/
  industrialWasteActivityUnitQualifies : FactStatus
  /-- 已按照国家规定对工业固体废物进行检测、监测。 -/
  testsAndMonitorsAccordingToNationalRules : FactStatus
  /-- 已按照分类管理要求采取必要措施。 -/
  takesNecessaryMeasuresPerClassifiedManagement : FactStatus
  /-- 已防止工业固体废物污染。 -/
  preventsIndustrialWastePollution : FactStatus

@[legal_model] def industrialWasteMonitoringBreach
    (f : IndustrialWasteMonitoringFacts) : FactStatus :=
  dutyBreach f.industrialWasteActivityUnitQualifies
    [f.testsAndMonitorsAccordingToNationalRules,
     f.takesNecessaryMeasuresPerClassifiedManagement,
     f.preventsIndustrialWastePollution]

@[legal_model] def industrialWasteMonitoringModel :
    LegalModel (IndustrialWasteMonitoringFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 493) "1"
        "产生、贮存、利用、处置工业固体废物的单位应当按照国家规定，对工业固体废物进行检测、监测，并按照分类管理要求采取必要措施，防止工业固体废物污染。"
     methods := [.literal]
     conclusion := "第493条以产生、贮存、利用、处置工业固体废物的单位为义务主体，要求按国家规定检测、监测，按分类管理要求采取必要措施并防止污染；主体成立且任一已确定未履行即触发违反。"
     scopeNote := "只判断检测监测、分类管理和防止污染义务；不判断检测监测项目、频次、资质、分类管理目录或污染认定标准。"
     assumptions := ["国家规定、分类管理要求及是否防止污染均由外部事实核定。"]
     externalFacts := ["主体是否从事产生、贮存、利用、处置工业固体废物活动、是否按国家规定检测监测、是否按分类管理要求采取必要措施、是否防止污染。"] },
   industrialWasteMonitoringBreach⟩

theorem monitoring_iff (f : IndustrialWasteMonitoringFacts) :
    industrialWasteMonitoringModel.expected f = .established ↔
      f.industrialWasteActivityUnitQualifies = .established ∧
        (f.testsAndMonitorsAccordingToNationalRules = .negated ∨
         f.takesNecessaryMeasuresPerClassifiedManagement = .negated ∨
         f.preventsIndustrialWastePollution = .negated) := by
  dsimp only [industrialWasteMonitoringModel, industrialWasteMonitoringBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二十四、工业固体废物利用、贮存防护与设施建设标准（第494条） -/

@[legal_model] structure IndustrialWasteUtilizationFacts where
  /-- 主体属于产生工业固体废物的单位。 -/
  industrialWasteGeneratorQualifies : FactStatus
  /-- 已根据经济、技术条件对工业固体废物加以利用。 -/
  utilizesIndustrialSolidWaste : FactStatus
  /-- 暂时不利用或者不能利用。 -/
  temporarilyOrCannotUtilize : FactStatus
  /-- 已按国务院生态环境等有关部门规定建设贮存设施、场所。 -/
  buildsStorageFacilityPerRules : FactStatus
  /-- 已安全分类存放。 -/
  safelyStoresByClassification : FactStatus
  /-- 已采取无害化处置措施。 -/
  takesHarmlessDisposalMeasures : FactStatus
  /-- 贮存工业固体废物。 -/
  storesIndustrialSolidWaste : FactStatus
  /-- 贮存防护措施符合国家生态环境保护标准。 -/
  storageProtectiveMeasuresMeetNationalStandards : FactStatus
  /-- 建设工业固体废物贮存、处置设施、场所。 -/
  constructsStorageOrDisposalFacilityOrPlace : FactStatus
  /-- 建设符合国家生态环境保护标准。 -/
  meetsNationalEcologyAndEnvironmentStandards : FactStatus

@[legal_model] def storageRouteCompliant (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  f.buildsStorageFacilityPerRules.and f.safelyStoresByClassification

@[legal_model] def fallbackRouteCompliant (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  (storageRouteCompliant f).or f.takesHarmlessDisposalMeasures

@[legal_model] def utilizationOrFallbackCompliant
    (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  f.utilizesIndustrialSolidWaste.or
    (f.temporarilyOrCannotUtilize.and (fallbackRouteCompliant f))

@[legal_model] def utilizationFallbackBreach
    (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  dutyBreach f.industrialWasteGeneratorQualifies [utilizationOrFallbackCompliant f]

@[legal_model] def storageProtectionBreach
    (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  dutyBreach f.storesIndustrialSolidWaste
    [f.storageProtectiveMeasuresMeetNationalStandards]

@[legal_model] structure IndustrialWasteUtilizationResult where
  utilizationFallbackBreach : FactStatus
  storageProtectionBreach : FactStatus

@[legal_model] def industrialWasteUtilizationModel :
    LegalModel (IndustrialWasteUtilizationFacts → IndustrialWasteUtilizationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 494) "1"
        "产生工业固体废物的单位应当根据经济、技术条件对工业固体废物加以利用；对暂时不利用或者不能利用的，应当按照国务院生态环境等有关部门的规定建设贮存设施、场所，安全分类存放，或者采取无害化处置措施。贮存工业固体废物应当采取符合国家生态环境保护标准的防护措施。"
     methods := [.literal]
     conclusion := "第494条第1款要求产生工业固体废物的单位根据经济、技术条件加以利用；对暂时不利用或者不能利用的，应按规定建设贮存设施、场所并安全分类存放，或者采取无害化处置措施；贮存工业固体废物应采取符合国家生态环境保护标准的防护措施。利用或合规替代路径、贮存防护分别判断。"
     scopeNote := "只判断利用与暂时不利用、不能利用时的贮存或无害化处置替代路径，以及贮存防护措施标准；不判断经济、技术条件的具体评估方法、处置或贮存设施技术规范或“国务院生态环境等有关部门规定”的具体内容。"
     assumptions := ["是否暂时不利用或不能利用、是否按经济、技术条件利用、是否建设设施并按分类安全存放、是否无害化处置及防护措施是否符合标准均由外部事实核定。"]
     externalFacts := ["主体是否为产生工业固体废物的单位、是否已利用、是否暂时不利用或不能利用、是否按规定建设贮存设施场所、是否安全分类存放、是否采取无害化处置措施、是否贮存工业固体废物、贮存防护措施是否符合国家标准。"] },
   fun f =>
     { utilizationFallbackBreach := utilizationFallbackBreach f
       storageProtectionBreach := storageProtectionBreach f }⟩

@[legal_model] def facilityConstructionStandardsBreach
    (f : IndustrialWasteUtilizationFacts) : FactStatus :=
  dutyBreach f.constructsStorageOrDisposalFacilityOrPlace
    [f.meetsNationalEcologyAndEnvironmentStandards]

@[legal_model] def facilityConstructionStandardsModel :
    LegalModel (IndustrialWasteUtilizationFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 494) "2"
        "建设工业固体废物贮存、处置的设施、场所，应当符合国家生态环境保护标准。"
     methods := [.literal]
     conclusion := "第494条第2款要求建设工业固体废物贮存、处置设施、场所符合国家生态环境保护标准；建设行为成立且不符合标准时触发违反。"
     scopeNote := "只判断贮存、处置设施场所建设是否符合国家生态环境保护标准；不判断具体标准数值、建设审批程序或设施运营要求。"
     assumptions := ["是否建设贮存或处置设施、场所及是否符合国家生态环境保护标准由外部事实核定。"]
     externalFacts := ["是否建设工业固体废物贮存、处置的设施、场所、建设是否符合国家生态环境保护标准。"] },
   facilityConstructionStandardsBreach⟩

theorem utilizationAndStorage_iff (f : IndustrialWasteUtilizationFacts) :
    let r := industrialWasteUtilizationModel.expected f
    (r.utilizationFallbackBreach = .established ↔
      f.industrialWasteGeneratorQualifies = .established ∧
        utilizationOrFallbackCompliant f = .negated) ∧
    (r.storageProtectionBreach = .established ↔
      f.storesIndustrialSolidWaste = .established ∧
        f.storageProtectiveMeasuresMeetNationalStandards = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [industrialWasteUtilizationModel, utilizationFallbackBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [industrialWasteUtilizationModel, storageProtectionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem utilizationFallback_negated_iff (f : IndustrialWasteUtilizationFacts) :
    utilizationOrFallbackCompliant f = .negated ↔
      f.utilizesIndustrialSolidWaste = .negated ∧
        (f.temporarilyOrCannotUtilize = .negated ∨
         ((f.buildsStorageFacilityPerRules = .negated ∨
           f.safelyStoresByClassification = .negated) ∧
          f.takesHarmlessDisposalMeasures = .negated)) := by
  dsimp only [utilizationOrFallbackCompliant, fallbackRouteCompliant,
    storageRouteCompliant]
  rw [FactStatus.or_eq_negated_iff, and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, and_eq_negated_iff]

theorem facilityConstructionStandards_iff (f : IndustrialWasteUtilizationFacts) :
    facilityConstructionStandardsModel.expected f = .established ↔
      f.constructsStorageOrDisposalFacilityOrPlace = .established ∧
        f.meetsNationalEcologyAndEnvironmentStandards = .negated := by
  dsimp only [facilityConstructionStandardsModel, facilityConstructionStandardsBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二十五、产生单位终止、变更后的污染防治义务（第495条） -/

@[legal_model] structure TerminationObligationFacts where
  /-- 产生工业固体废物的单位终止。 -/
  industrialWasteGeneratorTerminates : FactStatus
  /-- 已在终止前对贮存、处置设施、场所采取污染防治措施。 -/
  takesPreTerminationPollutionPreventionMeasures : FactStatus
  /-- 已在终止前对未处置的工业固体废物作出妥善处置。 -/
  properlyDisposesUntreatedIndustrialWasteBeforeTermination : FactStatus
  /-- 已防止污染环境。 -/
  preventsEnvironmentalPollution : FactStatus

@[legal_model] def terminationObligationBreach
    (f : TerminationObligationFacts) : FactStatus :=
  dutyBreach f.industrialWasteGeneratorTerminates
    [f.takesPreTerminationPollutionPreventionMeasures,
     f.properlyDisposesUntreatedIndustrialWasteBeforeTermination,
     f.preventsEnvironmentalPollution]

@[legal_model] def terminationObligationModel :
    LegalModel (TerminationObligationFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 495) "1"
        "产生工业固体废物的单位终止的，应当在终止前对工业固体废物的贮存、处置的设施、场所采取污染防治措施，并对未处置的工业固体废物作出妥善处置，防止污染环境。"
     methods := [.literal]
     conclusion := "第495条第1款以产生工业固体废物的单位终止为触发，要求在终止前对贮存、处置设施场所采取污染防治措施、妥善处置未处置工业固体废物并防止污染环境；任一已确定未履行即触发违反。"
     scopeNote := "只判断终止前污染防治措施、未处置废物妥善处置与防止污染义务；不判断终止清算程序、注销登记或责任主体继承。"
     assumptions := ["单位是否终止、是否在终止前采取措施、妥善处置及防止污染由外部事实核定。"]
     externalFacts := ["主体是否为产生工业固体废物的单位且终止、终止前是否采取污染防治措施、是否妥善处置未处置废物、是否防止污染环境。"] },
   terminationObligationBreach⟩

@[legal_model] structure ChangeObligationFacts where
  /-- 产生工业固体废物的单位发生变更。 -/
  industrialWasteGeneratorChanges : FactStatus
  /-- 变更后的单位属于本条义务主体。 -/
  changedUnitQualifies : FactStatus
  /-- 变更后单位已对未处置工业固体废物及其设施、场所进行安全处置。 -/
  safelyDisposesUntreatedWasteAndFacilities : FactStatus
  /-- 变更后单位已采取有效措施保证设施、场所安全运行。 -/
  takesEffectiveMeasuresToEnsureSafeOperation : FactStatus
  /-- 变更前当事人对污染防治责任另有约定。 -/
  preChangeAgreementExists : FactStatus
  /-- 约定对污染防治责任作出不同安排。 -/
  preChangeAgreementSpecifiesDifferentResponsibility : FactStatus
  /-- 约定试图免除当事人的污染防治义务。 -/
  agreementPurportsToExemptPollutionPreventionObligation : FactStatus

@[legal_model] def changedUnitRouteCompliant (f : ChangeObligationFacts) : FactStatus :=
  f.safelyDisposesUntreatedWasteAndFacilities.or
    f.takesEffectiveMeasuresToEnsureSafeOperation

@[legal_model] def postChangeObligationBreach (f : ChangeObligationFacts) : FactStatus :=
  dutyBreach (f.industrialWasteGeneratorChanges.and f.changedUnitQualifies)
    [changedUnitRouteCompliant f]

/-- 约定免除污染防治义务的效力：无论是否提出免除约定，均不得产生免除效果；
提出情况未核定时保留未定。 -/
@[legal_model] def exemptionEffective (f : ChangeObligationFacts) : FactStatus :=
  match f.agreementPurportsToExemptPollutionPreventionObligation with
  | .established => .negated
  | .negated => .negated
  | .undetermined => .undetermined

@[legal_model] def agreementAllocationApplies (f : ChangeObligationFacts) : FactStatus :=
  (f.preChangeAgreementExists.and
    f.preChangeAgreementSpecifiesDifferentResponsibility).and
    (exemptionEffective f).not

@[legal_model] structure ChangeObligationResult where
  postChangeBreach : FactStatus
  exemptionEffective : FactStatus
  agreementAllocationApplies : FactStatus

@[legal_model] def changeObligationModel :
    LegalModel (ChangeObligationFacts → ChangeObligationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 495) "2"
        "产生工业固体废物的单位发生变更的，变更后的单位应当按照国家有关生态环境保护的规定对未处置的工业固体废物及其贮存、处置的设施、场所进行安全处置或者采取有效措施保证该设施、场所安全运行。变更前当事人对工业固体废物及其贮存、处置的设施、场所的污染防治责任另有约定的，从其约定。但是，不得免除当事人的污染防治义务。"
     methods := [.literal]
     conclusion := "第495条第2款：产生工业固体废物的单位变更的，变更后单位应按国家规定安全处置未处置废物及设施场所，或采取有效措施保证设施场所安全运行；变更前当事人另有约定的从其约定，但不得免除污染防治义务。安全处置与保证安全运行按替代路径判断，约定免除永不生效。"
     scopeNote := "只判断变更后单位的安全处置或保证安全运行路径、约定能否免除污染防治义务及约定责任分配的适用；不判断“国家有关生态环境保护等规定”具体内容、变更登记程序、约定效力争议或超出污染防治义务范围的合同安排。"
     assumptions := ["变更事实、变更后单位身份、安全处置与安全运行措施、约定存在及内容由外部事实核定；“从其约定”不改变不得免除污染防治义务的底线。"]
     externalFacts := ["产生工业固体废物的单位是否变更、变更后单位是否安全处置或保证安全运行、变更前是否存在不同约定、约定是否试图免除污染防治义务。"] },
   fun f =>
     { postChangeBreach := postChangeObligationBreach f
       exemptionEffective := exemptionEffective f
       agreementAllocationApplies := agreementAllocationApplies f }⟩

theorem terminationObligation_iff (f : TerminationObligationFacts) :
    terminationObligationModel.expected f = .established ↔
      f.industrialWasteGeneratorTerminates = .established ∧
        (f.takesPreTerminationPollutionPreventionMeasures = .negated ∨
         f.properlyDisposesUntreatedIndustrialWasteBeforeTermination = .negated ∨
         f.preventsEnvironmentalPollution = .negated) := by
  dsimp only [terminationObligationModel, terminationObligationBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem changeObligation_iff (f : ChangeObligationFacts) :
    (changeObligationModel.expected f).postChangeBreach = .established ↔
      f.industrialWasteGeneratorChanges = .established ∧
        f.changedUnitQualifies = .established ∧
        (f.safelyDisposesUntreatedWasteAndFacilities = .negated ∧
         f.takesEffectiveMeasuresToEnsureSafeOperation = .negated) := by
  dsimp only [changeObligationModel, postChangeObligationBreach,
    changedUnitRouteCompliant]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  rw [FactStatus.or_eq_negated_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem exemptionEffective_never_established (f : ChangeObligationFacts) :
    (changeObligationModel.expected f).exemptionEffective ≠ .established := by
  dsimp only [changeObligationModel, exemptionEffective]
  cases f.agreementPurportsToExemptPollutionPreventionObligation <;> decide

theorem agreementAllocation_iff (f : ChangeObligationFacts) :
    (changeObligationModel.expected f).agreementAllocationApplies = .established ↔
      f.preChangeAgreementExists = .established ∧
        f.preChangeAgreementSpecifiesDifferentResponsibility = .established ∧
        (changeObligationModel.expected f).exemptionEffective = .negated := by
  dsimp only [changeObligationModel, agreementAllocationApplies]
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    not_established_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 二十六、矿产资源勘查开采与矿业固体废物贮存设施封场（第496条） -/

@[legal_model] structure MiningMethodsFacts where
  /-- 正在进行矿产资源勘查、开采。 -/
  mineralExplorationOrMiningOccurs : FactStatus
  /-- 已采用有利于保护生态环境的勘查、开采方法和工艺技术。 -/
  adoptsEcologyProtectingMethodsAndTechnologies : FactStatus
  /-- 已采用有利于防止固体废物污染的勘查、开采方法和工艺技术。 -/
  adoptsSolidWastePollutionPreventingMethodsAndTechnologies : FactStatus
  /-- 已减少矿业固体废物产生量。 -/
  reducesMiningWasteGeneration : FactStatus
  /-- 已减少矿业固体废物贮存量。 -/
  reducesMiningWasteStorage : FactStatus

@[legal_model] def miningMethodsBreach (f : MiningMethodsFacts) : FactStatus :=
  dutyBreach f.mineralExplorationOrMiningOccurs
    [f.adoptsEcologyProtectingMethodsAndTechnologies,
     f.adoptsSolidWastePollutionPreventingMethodsAndTechnologies,
     f.reducesMiningWasteGeneration, f.reducesMiningWasteStorage]

@[legal_model] def miningMethodsModel :
    LegalModel (MiningMethodsFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 496) "1"
        "矿产资源的勘查、开采，应当采用有利于保护生态环境和防止固体废物污染的勘查、开采方法和工艺技术，减少尾矿、煤矸石、废石等矿业固体废物的产生量和贮存量。"
     methods := [.literal]
     conclusion := "第496条第1款要求矿产资源勘查、开采采用有利于保护生态环境和防止固体废物污染的方法和工艺技术，减少尾矿、煤矸石、废石等矿业固体废物的产生量和贮存量；任一已确定未履行即触发违反。"
     scopeNote := "只判断勘查、开采方法工艺与减量减存义务；“尾矿、煤矸石、废石等”为开放列举，具体废物类别由外部核定；不判断采矿许可、矿山环评或闭矿方案审批。"
     assumptions := ["是否从事勘查开采、采用的方法工艺及是否减少产生和贮存由外部事实核定。"]
     externalFacts := ["是否进行矿产资源勘查或开采、是否采用有利于保护生态环境和防止固体废物污染的方法工艺、是否减少矿业固体废物产生量和贮存量。"] },
   miningMethodsBreach⟩

@[legal_model] structure MineClosureFacts where
  /-- 矿业固体废物贮存设施停止使用。 -/
  miningWasteStorageFacilityStoppedUse : FactStatus
  /-- 主体属于矿山企业。 -/
  miningEnterpriseQualifies : FactStatus
  /-- 已按照国家有关生态环境保护等规定封场。 -/
  closesSitePerNationalEcologyRules : FactStatus
  /-- 已防止造成环境污染和生态破坏。 -/
  preventsPollutionAndEcologicalDamage : FactStatus

@[legal_model] def mineClosureBreach (f : MineClosureFacts) : FactStatus :=
  dutyBreach (f.miningWasteStorageFacilityStoppedUse.and f.miningEnterpriseQualifies)
    [f.closesSitePerNationalEcologyRules, f.preventsPollutionAndEcologicalDamage]

@[legal_model] def mineClosureModel :
    LegalModel (MineClosureFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 496) "2"
        "尾矿、煤矸石、废石等矿业固体废物贮存设施停止使用后，矿山企业应当按照国家有关生态环境保护等规定进行封场，防止造成环境污染和生态破坏。"
     methods := [.literal]
     conclusion := "第496条第2款以尾矿、煤矸石、废石等矿业固体废物贮存设施停止使用为触发，要求矿山企业按照国家有关生态环境保护等规定封场并防止污染和生态破坏；任一已确定未履行即触发违反。"
     scopeNote := "只判断矿业固体废物贮存设施停止使用后的封场与防污染防生态破坏义务；不判断封场标准、验收程序、土地复垦要求或“等规定”的具体范围。"
     assumptions := ["设施是否停止使用、主体是否为矿山企业、是否按规定封场及是否防止污染和生态破坏由外部事实核定。"]
     externalFacts := ["矿业固体废物贮存设施是否停止使用、主体是否为矿山企业、是否按国家有关生态环境保护等规定封场、是否防止环境污染和生态破坏。"] },
   mineClosureBreach⟩

theorem miningMethods_iff (f : MiningMethodsFacts) :
    miningMethodsModel.expected f = .established ↔
      f.mineralExplorationOrMiningOccurs = .established ∧
        (f.adoptsEcologyProtectingMethodsAndTechnologies = .negated ∨
         f.adoptsSolidWastePollutionPreventingMethodsAndTechnologies = .negated ∨
         f.reducesMiningWasteGeneration = .negated ∨
         f.reducesMiningWasteStorage = .negated) := by
  dsimp only [miningMethodsModel, miningMethodsBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem mineClosure_iff (f : MineClosureFacts) :
    mineClosureModel.expected f = .established ↔
      f.miningWasteStorageFacilityStoppedUse = .established ∧
        f.miningEnterpriseQualifies = .established ∧
        (f.closesSitePerNationalEcologyRules = .negated ∨
         f.preventsPollutionAndEcologicalDamage = .negated) := by
  dsimp only [mineClosureModel, mineClosureBreach]
  rw [dutyBreach_iff, FactStatus.and_eq_established_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem mineClosure_requiresStoppedUse (f : MineClosureFacts)
    (h : f.miningWasteStorageFacilityStoppedUse = .negated) :
    mineClosureModel.expected f ≠ .established := by
  intro hb
  have hiff := mineClosure_iff f
  rw [hiff] at hb
  exact absurd hb.1 (by simp [h])

end CnLaw.Semantics.Ecology.EcologicalCode.SolidWasteSupp
