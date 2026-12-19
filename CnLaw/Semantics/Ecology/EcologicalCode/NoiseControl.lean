import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》噪声污染防治核心规则

2026-08-15 施行，`cn_07_001`（`CnLawNational.S.Ecology.S001`）。条文逐字取自
`lexifina/china-law@8cfb75cfc5` 锚点镜像。本专题只核第547、553、558、566、569、571、572、575条中
可判定的定义、义务、禁止与例外；不形式化已废止的单行《噪声污染防治法》，也不触及开放 PR
已覆盖的第102、106、107条。

所有输入事实使用三值 `FactStatus`：`undetermined` 表示尚未核定，不推定为合规或已违反。
同一次排放、同一个建设项目、同一合同和同一夜间时段分别核对。标准、距离、监测联网要求、
“可能造成严重污染”“特殊需要”等开放要件均留给外部核定，不发明数值阈值。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.NoiseControl
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑等价式 -/

@[legal_auxiliary "三值逻辑析取为肯定的纯逻辑等价辅助，不含新的法律判断"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为肯定的纯逻辑等价辅助，不含新的法律判断"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定的纯逻辑等价辅助，不含新的法律判断"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为否定的纯逻辑等价辅助，不含新的法律判断"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第547条：噪声污染定义

定义由活动领域、产生噪声、（超过排放标准或未依法采取防控措施）以及干扰正常生活、工作、
学习四项要素构成。超标准和未采取防控措施是择一路径，干扰要件对两条路径均须成立；
只超标准而未干扰不当然落入本定义，反之亦然。 -/

@[legal_model] structure NoisePollutionFacts where
  /-- 发生于工业生产、建筑施工、交通运输或社会生活中。 -/
  listedDomain : FactStatus
  /-- 产生噪声。 -/
  generatesNoise : FactStatus
  /-- 超过噪声排放标准。 -/
  exceedsDischargeStandard : FactStatus
  /-- 未依法采取防控措施。 -/
  failedPreventiveMeasures : FactStatus
  /-- 干扰他人正常生活、工作和学习。 -/
  interferesWithNormalLifeWorkStudy : FactStatus

@[legal_model] def noisePollution (f : NoisePollutionFacts) : FactStatus :=
  f.listedDomain.and (f.generatesNoise.and
    ((f.exceedsDischargeStandard.or f.failedPreventiveMeasures).and
      f.interferesWithNormalLifeWorkStudy))

@[legal_source] def art547 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 547, "1"⟩
  quotation := "本法所称噪声污染，是指在工业生产、建筑施工、交通运输和社会生活中超过噪声排放标准或者未依法采取防控措施产生噪声，并干扰他人正常生活、工作和学习的现象。"

@[legal_model] def noisePollutionModel : LegalModel (NoisePollutionFacts → FactStatus) :=
  ⟨{ source := art547
     methods := [.literal]
     conclusion := "噪声污染须同时具备所列活动领域、产生噪声、法律事实竞合与干扰要件；超过排放标准与未依法采取防控措施为择一路径，干扰要件对二者均不可或缺。"
     scopeNote := "仅判断是否符合第547条定义，不判断行政责任、是否超标具体数值或其他法律后果；超过标准与未采取防控措施可以同时成立。"
     assumptions := ["所列活动领域作为单一外部事实核定，不分别展开四类领域的边界。"]
     externalFacts := ["活动是否属于所列领域、是否产生噪声、超过排放标准、未依法采取防控措施、是否干扰正常生活工作和学习。"] },
   noisePollution⟩

theorem noisePollution_iff (f : NoisePollutionFacts) :
    noisePollution f = .established ↔
      f.listedDomain = .established ∧ f.generatesNoise = .established ∧
      (f.exceedsDischargeStandard = .established ∨ f.failedPreventiveMeasures = .established) ∧
      f.interferesWithNormalLifeWorkStudy = .established := by
  simp only [noisePollution, FactStatus.and_eq_established_iff, or_established_iff]

-- 两条择一路径各自可以成立；没有干扰时即使超标准也不成立。
example :
    noisePollution ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    noisePollution ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    noisePollution ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    noisePollution ⟨.established, .established, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 第553条第3款：噪声敏感建筑物

条文列举六类用途并以“等需要保持安静的建筑物”保留开放兜底。模型把列举用途与
其他需保持安静用途分开核定；后者为开放外部判断，不以列举用途未成立推定不敏感。 -/

@[legal_model] structure SensitiveBuildingUseFacts where
  /-- 主要用于居住、科学研究、医疗卫生、文化教育、机关团体办公、社会福利等列举用途。 -/
  listedPurpose : FactStatus
  /-- 主要用于列举用途之外其他需要保持安静的用途（“等”字的开放部分）。 -/
  otherQuietPurpose : FactStatus

@[legal_model] def sensitiveBuilding (f : SensitiveBuildingUseFacts) : FactStatus :=
  f.listedPurpose.or f.otherQuietPurpose

@[legal_source] def art553p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 553, "3"⟩
  quotation := "本法所称噪声敏感建筑物，是指用于居住、科学研究、医疗卫生、文化教育、机关团体办公、社会福利等需要保持安静的建筑物。"

@[legal_model] def sensitiveBuildingModel : LegalModel (SensitiveBuildingUseFacts → FactStatus) :=
  ⟨{ source := art553p3
     methods := [.literal]
     conclusion := "列举用途与其他需要保持安静的用途任一成立即属噪声敏感建筑物；后一类为开放列举，不能用列举未命中推出不属于。"
     scopeNote := "只判断建筑物用途是否落入定义，不判断第553条第1款区域划定或第2款公布义务。"
     externalFacts := ["建筑物是否主要用于所列用途、是否主要用于其他需要保持安静的用途。"] },
   sensitiveBuilding⟩

theorem sensitiveBuilding_iff (f : SensitiveBuildingUseFacts) :
    sensitiveBuilding f = .established ↔
      f.listedPurpose = .established ∨ f.otherQuietPurpose = .established := by
  simp [sensitiveBuilding, or_established_iff]

-- 列举用途未命中时，开放兜底未核定保留 undetermined，不推定为不敏感。
example :
    sensitiveBuilding ⟨.negated, .undetermined⟩ = .undetermined ∧
    sensitiveBuilding ⟨.established, .undetermined⟩ = .established ∧
    sensitiveBuilding ⟨.negated, .negated⟩ = .negated := by decide

/-! ## 第558条：噪声敏感建筑物建设与交付

第一句要求建设噪声敏感建筑物符合民用建筑隔声设计标准，不符合的不得通过验收、交付使用；
第二句要求在交通干线两侧、工业企业周边等地方建设时按规定间隔距离并采取减振降噪措施。 -/

@[legal_model] structure SensitiveBuildingProject where
  /-- 用途事实，供调用第553条第3款定义。 -/
  listedPurpose : FactStatus
  otherQuietPurpose : FactStatus
  /-- 符合民用建筑隔声设计相关标准。 -/
  compliesWithInsulationStandard : FactStatus
  /-- 已通过验收。 -/
  passedAcceptance : FactStatus
  /-- 已交付使用。 -/
  deliveredForUse : FactStatus
  /-- 位于交通干线两侧、工业企业周边等地方。 -/
  atTrunkOrIndustrialVicinity : FactStatus
  /-- 按规定间隔一定距离。 -/
  keepsPrescribedDistance : FactStatus
  /-- 采取减少振动、降低噪声的措施。 -/
  takesVibrationNoiseMeasures : FactStatus

@[legal_model] def buildingSensitive (p : SensitiveBuildingProject) : FactStatus :=
  sensitiveBuilding ⟨p.listedPurpose, p.otherQuietPurpose⟩

@[legal_model] structure BuildingAssessment where
  /-- 不符合标准仍通过验收或交付使用的违反状态。 -/
  acceptanceOrDeliveryViolation : FactStatus
  /-- 邻近交通干线或工业企业时未满足距离与措施义务的违反状态。 -/
  vicinityMeasuresViolation : FactStatus

@[legal_model] def buildingAssessment (p : SensitiveBuildingProject) : BuildingAssessment :=
  let sensitive := buildingSensitive p
  ⟨sensitive.and (p.compliesWithInsulationStandard.not.and
      (p.passedAcceptance.or p.deliveredForUse)),
   sensitive.and (p.atTrunkOrIndustrialVicinity.and
      ((p.keepsPrescribedDistance.and p.takesVibrationNoiseMeasures).not))⟩

@[legal_source] def art558 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 558, "1"⟩
  quotation := "建设噪声敏感建筑物，应当符合民用建筑隔声设计相关标准的要求，不符合标准要求的，不得通过验收、交付使用；在交通干线两侧、工业企业周边等地方建设噪声敏感建筑物，还应当按照规定间隔一定距离，并采取减少振动、降低噪声的措施。"

@[legal_model] def buildingModel : LegalModel (SensitiveBuildingProject → BuildingAssessment) :=
  ⟨{ source := art558
     methods := [.literal, .systematic]
     supporting := [⟨art553p3, .relatedProvision, "第553条第3款定义噪声敏感建筑物，本模型以同一用途事实判断适用范围。"⟩]
     conclusion := "义务仅及噪声敏感建筑物。不符合隔声标准时不得通过验收或交付使用，两者任一发生即违反；邻近交通干线或工业企业时，距离义务与减振降噪措施义务须同时满足，任一未满足且另项非未核定即构成违反。"
     scopeNote := "标准内容、间隔距离和“等地方”须外部核定；不判断验收主体资格、行政许可或其他法律责任。"
     assumptions := ["通过验收与交付使用分别记录，可从任一路径构成违反。"]
     externalFacts := ["建筑物用途、是否符合民用建筑隔声设计相关标准、是否通过验收或交付使用、是否邻近交通干线或工业企业、是否间隔规定距离并采取减振降噪措施。"] },
   buildingAssessment⟩

theorem buildingRules_iff (p : SensitiveBuildingProject) :
    ((buildingAssessment p).acceptanceOrDeliveryViolation = .established ↔
      buildingSensitive p = .established ∧
      p.compliesWithInsulationStandard = .negated ∧
      (p.passedAcceptance = .established ∨ p.deliveredForUse = .established)) ∧
    ((buildingAssessment p).vicinityMeasuresViolation = .established ↔
      buildingSensitive p = .established ∧
      p.atTrunkOrIndustrialVicinity = .established ∧
      (p.keepsPrescribedDistance = .negated ∨ p.takesVibrationNoiseMeasures = .negated)) := by
  simp [buildingAssessment, FactStatus.and_eq_established_iff, not_established_iff,
    or_established_iff, and_negated_iff]

-- 符合隔声标准时不得再据第一句认定违反；非敏感建筑物不适用第二条距离和措施义务。
example :
    (buildingAssessment ⟨.established, .negated, .established, .established, .established,
      .established, .negated, .negated⟩).acceptanceOrDeliveryViolation = .negated ∧
    (buildingAssessment ⟨.negated, .negated, .negated, .established, .established,
      .established, .negated, .negated⟩).vicinityMeasuresViolation = .negated ∧
    (buildingAssessment ⟨.established, .negated, .negated, .negated, .negated,
      .established, .negated, .established⟩).vicinityMeasuresViolation = .established := by
  decide

/-! ## 第566条：工业噪声项目布局

噪声敏感建筑物集中区域内禁止新建排放噪声的工业企业；改建、扩建工业企业的，
应当采取有效措施防止工业噪声污染。两条分支分别核验，避免以排放噪声要件偷偷限制改建、扩建。 -/

@[legal_model] structure IndustrialProjectFacts where
  /-- 位于依法划定的噪声敏感建筑物集中区域。 -/
  inConcentratedArea : FactStatus
  /-- 新建工业企业。 -/
  newBuild : FactStatus
  /-- 该新建企业排放噪声。 -/
  emitsNoise : FactStatus
  /-- 改建或扩建工业企业。 -/
  rebuildOrExpand : FactStatus
  /-- 已采取有效措施防止工业噪声污染。 -/
  takesEffectiveMeasures : FactStatus

@[legal_model] structure IndustrialAssessment where
  /-- 集中区域新建排放噪声工业企业的禁止违反状态。 -/
  newBuildViolation : FactStatus
  /-- 集中区域改建、扩建未采取有效措施的违反状态。 -/
  renovationViolation : FactStatus

@[legal_model] def industrialAssessment (f : IndustrialProjectFacts) : IndustrialAssessment :=
  ⟨f.inConcentratedArea.and (f.newBuild.and f.emitsNoise),
   f.inConcentratedArea.and (f.rebuildOrExpand.and f.takesEffectiveMeasures.not)⟩

@[legal_source] def art566 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 566, "1"⟩
  quotation := "在噪声敏感建筑物集中区域，禁止新建排放噪声的工业企业，改建、扩建工业企业的，应当采取有效措施防止工业噪声污染。"

@[legal_model] def industrialModel : LegalModel (IndustrialProjectFacts → IndustrialAssessment) :=
  ⟨{ source := art566
     methods := [.literal]
     conclusion := "两项规则均以噪声敏感建筑物集中区域为范围。新建禁止以排放噪声的工业企业为对象；改建、扩建义务不另以排放噪声或新建为要件，须采取有效措施防止工业噪声污染。"
     scopeNote := "不判断工业企业类别、集中区域划定是否合法或措施是否达到技术标准；新建与改建、扩建可分别成立。"
     externalFacts := ["是否位于噪声敏感建筑物集中区域、是否新建工业企业、是否排放噪声、是否改建或扩建、是否采取有效措施。"] },
   industrialAssessment⟩

theorem industrialRules_iff (f : IndustrialProjectFacts) :
    ((industrialAssessment f).newBuildViolation = .established ↔
      f.inConcentratedArea = .established ∧ f.newBuild = .established ∧
      f.emitsNoise = .established) ∧
    ((industrialAssessment f).renovationViolation = .established ↔
      f.inConcentratedArea = .established ∧ f.rebuildOrExpand = .established ∧
      f.takesEffectiveMeasures = .negated) := by
  simp [industrialAssessment, FactStatus.and_eq_established_iff, not_established_iff]

-- 新建范围之外不触发禁止；改建、扩建即使不排放噪声仍须采取措施。
example :
    (industrialAssessment ⟨.negated, .established, .established, .negated, .negated⟩).newBuildViolation = .negated ∧
    (industrialAssessment ⟨.established, .negated, .negated, .established, .negated⟩).renovationViolation = .established ∧
    (industrialAssessment ⟨.established, .established, .undetermined, .negated, .established⟩).newBuildViolation = .undetermined := by
  decide

/-! ## 第569条：建设单位与施工单位的建筑施工噪声义务

第1款将防治费用列入工程造价并在施工合同明确施工单位责任，两项义务均由建设单位承担。
第2款分别规定施工单位制定实施方案和采取有效措施，以及建设单位监督实施方案落实。
监督是独立的过程义务，不由施工单位已采取措施或已落实方案自动推定。 -/

@[legal_model] structure ConstructionDutyFacts where
  /-- 建设单位依规定将噪声污染防治费用列入工程造价。 -/
  costListedInProjectCost : FactStatus
  /-- 建设单位在施工合同中明确施工单位的噪声污染防治责任。 -/
  contractStatesNoiseResponsibility : FactStatus
  /-- 施工单位依规定制定噪声污染防治实施方案。 -/
  implementationPlanPrepared : FactStatus
  /-- 施工单位采取有效措施减少振动、降低噪声。 -/
  effectiveVibrationNoiseMeasures : FactStatus
  /-- 建设单位监督施工单位落实噪声污染防治实施方案。 -/
  ownerSupervisesImplementation : FactStatus

@[legal_model] structure OwnerContractAssessment where
  costNotListed : FactStatus
  responsibilityNotSpecified : FactStatus

@[legal_model] structure SiteImplementationAssessment where
  planNotPrepared : FactStatus
  effectiveMeasuresNotTaken : FactStatus
  supervisionNotPerformed : FactStatus

@[legal_model] def ownerContractAssessment (f : ConstructionDutyFacts) : OwnerContractAssessment :=
  ⟨f.costListedInProjectCost.not, f.contractStatesNoiseResponsibility.not⟩

@[legal_model] def siteImplementationAssessment (f : ConstructionDutyFacts) :
    SiteImplementationAssessment :=
  ⟨f.implementationPlanPrepared.not, f.effectiveVibrationNoiseMeasures.not,
   f.ownerSupervisesImplementation.not⟩

@[legal_source] def art569p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 569, "1"⟩
  quotation := "建设单位应当按照规定将噪声污染防治费用列入工程造价，在施工合同中明确施工单位的噪声污染防治责任。"

@[legal_source] def art569p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 569, "2"⟩
  quotation := "施工单位应当按照规定制定噪声污染防治实施方案，采取有效措施，减少振动、降低噪声。建设单位应当监督施工单位落实噪声污染防治实施方案。"

@[legal_model] def ownerContractModel :
    LegalModel (ConstructionDutyFacts → OwnerContractAssessment) :=
  ⟨{ source := art569p1
     methods := [.literal]
     conclusion := "费用列入工程造价与合同明确施工单位责任是建设单位两项独立义务，任一项未履行即分别构成未履行该项义务。"
     scopeNote := "“按照规定”的具体费用口径和合同形式由外部规范核定；不判断工程款结算、合同效力或行政处罚。"
     externalFacts := ["建设单位是否依规定将防治费用列入工程造价、是否在施工合同中明确施工单位责任。"] },
   ownerContractAssessment⟩

@[legal_model] def siteImplementationModel :
    LegalModel (ConstructionDutyFacts → SiteImplementationAssessment) :=
  ⟨{ source := art569p2
     methods := [.literal, .systematic]
     supporting := [⟨art569p1, .relatedProvision, "第1款已对建设单位设定义务，本款另设施工单位的实施义务与建设单位的监督义务。"⟩]
     conclusion := "施工单位须依规定制定实施方案并采取有效措施减少振动、降低噪声；建设单位须监督施工单位落实方案。三项义务分别核验，建设单位监督义务不因施工单位已采取措施而当然消灭，施工单位已制定方案也不等于建设单位的监督已经履行。"
     scopeNote := "“按照规定”的实施方案内容和“有效措施”程度由外部标准核定；仅记录义务履行事实，不判断方案质量或刑事、民事责任。"
     assumptions := ["监督是否履行作为独立过程事实核定，不由方案已落实倒推已监督。"]
     externalFacts := ["施工单位是否依规定制定实施方案、是否采取有效措施减少振动降低噪声、建设单位是否监督施工单位落实方案。"] },
   siteImplementationAssessment⟩

theorem constructionRules_iff (f : ConstructionDutyFacts) :
    ((ownerContractAssessment f).costNotListed = .established ↔
      f.costListedInProjectCost = .negated) ∧
    ((ownerContractAssessment f).responsibilityNotSpecified = .established ↔
      f.contractStatesNoiseResponsibility = .negated) ∧
    ((siteImplementationAssessment f).planNotPrepared = .established ↔
      f.implementationPlanPrepared = .negated) ∧
    ((siteImplementationAssessment f).effectiveMeasuresNotTaken = .established ↔
      f.effectiveVibrationNoiseMeasures = .negated) ∧
    ((siteImplementationAssessment f).supervisionNotPerformed = .established ↔
      f.ownerSupervisesImplementation = .negated) := by
  simp [ownerContractAssessment, siteImplementationAssessment, not_established_iff]

-- 施工单位已制定方案并采取有效措施，不消灭建设单位的监督义务；反之亦然。
example :
    (siteImplementationAssessment ⟨.established, .established, .established, .established, .negated⟩).supervisionNotPerformed = .established ∧
    (siteImplementationAssessment ⟨.established, .established, .negated, .established, .established⟩).planNotPrepared = .established ∧
    (ownerContractAssessment ⟨.established, .negated, .established, .established, .established⟩).responsibilityNotSpecified = .established := by
  decide

/-! ## 第571条：噪声自动监测义务

在噪声敏感建筑物集中区域施工作业，或者因施工作业可能造成严重污染的，建设单位应当
按照国家规定设置噪声自动监测系统、与监督管理部门联网并保存原始监测记录。两个触发
事由为择一关系，三项义务须同时满足。 -/

@[legal_model] structure MonitoringFacts where
  /-- 在噪声敏感建筑物集中区域施工作业。 -/
  inConcentratedArea : FactStatus
  /-- 因施工作业可能造成严重污染。 -/
  likelySeriousPollution : FactStatus
  /-- 按国家规定设置噪声自动监测系统。 -/
  installedAutomaticSystem : FactStatus
  /-- 与监督管理部门联网。 -/
  networkedWithSupervisionDepartment : FactStatus
  /-- 保存原始监测记录。 -/
  preservedOriginalRecords : FactStatus

@[legal_model] def monitoringTrigger (f : MonitoringFacts) : FactStatus :=
  f.inConcentratedArea.or f.likelySeriousPollution

@[legal_model] structure MonitoringAssessment where
  /-- 三项监测义务的触发状态。 -/
  dutyTriggered : FactStatus
  /-- 任一项监测义务未满足且触发成立时的违反状态。 -/
  violation : FactStatus

@[legal_model] def monitoringAssessment (f : MonitoringFacts) : MonitoringAssessment :=
  let duties := f.installedAutomaticSystem.and
    (f.networkedWithSupervisionDepartment.and f.preservedOriginalRecords)
  ⟨monitoringTrigger f, (monitoringTrigger f).and duties.not⟩

@[legal_source] def art571 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 571, "1"⟩
  quotation := "在噪声敏感建筑物集中区域施工作业或者因施工作业可能造成严重污染的，建设单位应当按照国家规定，设置噪声自动监测系统，与监督管理部门联网，保存原始监测记录。"

@[legal_model] def monitoringModel : LegalModel (MonitoringFacts → MonitoringAssessment) :=
  ⟨{ source := art571
     methods := [.literal]
     conclusion := "区域施工与可能造成严重污染任一成立即触发义务；设置自动监测系统、联网和保存原始记录三项须同时满足，任一项确定未满足即构成违反。"
     scopeNote := "系统技术标准、联网对象和记录保存期限依“国家规定”外部核定；本模型不判断监测数据真实性或行政责任。"
     externalFacts := ["是否在噪声敏感建筑物集中区域施工作业、是否可能造成严重污染、是否按国家规定设置自动监测系统、是否联网、是否保存原始记录。"] },
   monitoringAssessment⟩

theorem monitoringRules_iff (f : MonitoringFacts) :
    ((monitoringAssessment f).dutyTriggered = .established ↔
      f.inConcentratedArea = .established ∨ f.likelySeriousPollution = .established) ∧
    ((monitoringAssessment f).violation = .established ↔
      (monitoringAssessment f).dutyTriggered = .established ∧
      (f.installedAutomaticSystem = .negated ∨
       f.networkedWithSupervisionDepartment = .negated ∨
       f.preservedOriginalRecords = .negated)) := by
  simp [monitoringAssessment, monitoringTrigger, FactStatus.and_eq_established_iff,
    not_established_iff, and_negated_iff, or_established_iff]

-- 两个触发事由均不成立时，即使三项监测义务均未履行也不构成本条违反。
example :
    (monitoringAssessment ⟨.negated, .negated, .negated, .negated, .negated⟩).violation = .negated ∧
    (monitoringAssessment ⟨.negated, .established, .negated, .negated, .established⟩).violation = .established ∧
    (monitoringAssessment ⟨.undetermined, .negated, .negated, .negated, .negated⟩).violation = .undetermined := by
  decide

/-! ## 第572条：夜间建筑施工禁止、例外、证明公告与夜间时段

第1款禁止噪声敏感建筑物集中区域夜间产生噪声的施工作业，例外为抢修、抢险施工作业，
以及因生产工艺要求或者其他特殊需要必须连续施工作业。第2款对因特殊需要必须连续施工
另设取得证明与公示或公告附近居民的义务。第3款界定夜间为22:00至次日06:00的8小时时段，
设区的市级以上人民政府可另行规定起止时间，时段长度仍为8小时。 -/

@[legal_model] structure NightRule where
  /-- 设区的市级以上人民政府另行规定的夜间起始时刻（当日0时起算的分钟）；
      未另行规定时适用第3款标准起点22:00。 -/
  localStart : Option (Fin 1440)

@[legal_model] def nightAt (rule : NightRule) (minute : Fin 1440) : FactStatus :=
  let start := match rule.localStart with
    | none => 22 * 60
    | some value => value.val
  .ofBool (decide (((minute.val + 1440 - start) % 1440) < 8 * 60))

@[legal_source] def art572p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 572, "1"⟩
  quotation := "在噪声敏感建筑物集中区域禁止夜间进行产生噪声的施工作业，但是抢修、抢险施工作业，因生产工艺要求或者其他特殊需要必须连续施工作业的除外。"

@[legal_source] def art572p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 572, "2"⟩
  quotation := "因特殊需要必须连续施工作业的，应当取得地方人民政府住房城乡建设主管部门、生态环境主管部门或者地方人民政府指定的部门的证明，并在施工现场显著位置公示或者以其他方式公告附近居民。"

@[legal_source] def art572p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 572, "3"⟩
  quotation := "本条第一款所称夜间，是指晚上十点至次日早晨六点之间的期间，设区的市级以上人民政府可以另行规定本行政区域夜间的起止时间，夜间时段长度为八小时。"

@[legal_model] def nightPeriodModel : LegalModel (NightRule → Fin 1440 → FactStatus) :=
  ⟨{ source := art572p3
     methods := [.literal]
     conclusion := "未另行规定时夜间为22:00起算的8小时半开区间，22:00在内、次日06:00不在内；地方另行规定的起点同样决定一个8小时半开区间，时长固定为8小时。"
     scopeNote := "只判断某分钟的法定夜间归属，采用起点计入、终点不计入的半开区间约定；地方规定是否合法有效另行核定。"
     assumptions := ["一日按1440分钟计，跨日以模1440运算；“至次日早晨六点之间”按半开区间 [22:00,06:00) 建模。"]
     externalFacts := ["设区的市级以上人民政府是否另行规定的夜间起止时间；该分钟属当日哪一时段。"] },
   nightAt⟩

@[legal_model] structure NightConstructionFacts where
  /-- 在噪声敏感建筑物集中区域施工作业。 -/
  inConcentratedArea : FactStatus
  /-- 施工作业产生噪声。 -/
  generatesConstructionNoise : FactStatus
  /-- 属于抢修、抢险施工作业。 -/
  emergencyRepairOrRescue : FactStatus
  /-- 因生产工艺要求或者其他特殊需要必须连续施工作业。 -/
  continuousSpecialNeed : FactStatus
  /-- 已取得规定部门出具的证明。 -/
  certificateObtained : FactStatus
  /-- 已在施工现场显著位置公示。 -/
  postedAtSite : FactStatus
  /-- 已以其他方式公告附近居民。 -/
  otherwisePublicized : FactStatus

@[legal_model] structure NightConstructionAssessment where
  /-- 第1款夜间施工禁止的违反状态。 -/
  prohibitionViolation : FactStatus
  /-- 字面读法：第2款未再写夜间或区域，仅以特殊连续施工触发证明与公示公告义务。保留为对照解释，不作为默认违法结论。 -/
  continuousApprovalBreachLiteral : FactStatus
  /-- 体系读法：第2款作为第1款例外之附随义务，共享夜间与噪声敏感建筑物集中区域情境。 -/
  continuousApprovalBreachSystematic : FactStatus
  /-- 默认结论：两种读法一致时采用该一致结果；两种读法不一致时为 undetermined。不单选字面读法或体系读法。两读法并列保留。 -/
  continuousApprovalBreach : FactStatus

/-- 两种读法一致时取该结果；不一致时保持未定。不一致包括一方成立、另一方否定，也包括一方已有结论、另一方未定。 -/
@[legal_auxiliary "两种解释读法的一致合成，不含新的法律判断"]
def agreedReading (literal systematic : FactStatus) : FactStatus :=
  if literal = systematic then literal else .undetermined

@[legal_model] def nightConstructionAssessment (f : NightConstructionFacts)
    (rule : NightRule) (minute : Fin 1440) : NightConstructionAssessment :=
  let base := f.inConcentratedArea.and
    (f.generatesConstructionNoise.and (nightAt rule minute))
  let proofGap :=
    (f.certificateObtained.and (f.postedAtSite.or f.otherwisePublicized)).not
  let literal := f.continuousSpecialNeed.and proofGap
  let systematic := base.and (f.continuousSpecialNeed.and proofGap)
  ⟨base.and ((f.emergencyRepairOrRescue.or f.continuousSpecialNeed).not),
   literal,
   systematic,
   agreedReading literal systematic⟩

@[legal_model] def nightConstructionModel :
    LegalModel (NightConstructionFacts → NightRule → Fin 1440 → NightConstructionAssessment) :=
  ⟨{ source := art572p1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art572p2, .relatedProvision, "第2款对因特殊需要必须连续施工作业另设证明与公示或公告义务；该款文字未再附加夜间或区域要件，故字面读法仅以连续特殊施工触发；体系读法则将其作为第1款例外之附随义务并共享夜间与区域情境。两读法并列；默认结论在两读法一致时采用该一致结果，不一致时为未定。"⟩,
       ⟨art572p3, .relatedProvision, "第3款界定夜间时段及地方另行规定起止时间的8小时长度。"⟩]
     conclusion := "第1款禁止以区域、夜间、产生噪声三项为共同前提；抢修、抢险与特殊连续施工两类例外任一成立即不构成第1款违反。第2款存在字面与体系两种合法读法：字面读法仅以特殊连续施工触发证明与公示或公告义务；体系读法要求同时处于第1款夜间与集中区域情境。默认 continuousApprovalBreach 在两种读法一致时采用该一致结果，两种读法冲突时为 undetermined；不单选体系读法作为默认违反或不违反结论。第1款例外成立不等于第2款义务已履行。"
     scopeNote := "夜间采用第3款半开区间；不判断“产生噪声”“特殊需要”的严重程度、证明机关内部权限或公告方式的充分性。第2款是否共享第1款夜间和区域情境属于解释分歧，模型并列保留字面与体系两种读法。两种读法一致时默认采用该一致结果；冲突时默认保持未定，不推定违反，也不推定不违反。不擅自定性为法律漏洞。"
     assumptions := ["将“在施工现场显著位置公示”与“以其他方式公告附近居民”作为可分别核定的两种方式。",
       "抢险抢修作为第1款独立例外，本模型不对其课以第2款证明公告义务。",
       "字面读法与体系读法并列；默认结论在两读法一致时采用该一致结果，冲突时保持未定。"]
     externalFacts := ["是否在集中区域、是否产生噪声、是否抢修抢险、是否因工艺或其他特殊需要连续施工、是否取得规定部门证明、是否现场公示或其他方式公告附近居民。"] },
   nightConstructionAssessment⟩

/-- 第3款夜间边界与地方另行规定：标准时段22:00含、21:59不含、05:59含、06:00不含；
地方可改为23:00至次日07:00，长度仍为8小时且边界随之平移。 -/
theorem nightPeriod_boundaries :
    nightAt ⟨none⟩ ⟨1320, by decide⟩ = .established ∧
    nightAt ⟨none⟩ ⟨1319, by decide⟩ = .negated ∧
    nightAt ⟨none⟩ ⟨359, by decide⟩ = .established ∧
    nightAt ⟨none⟩ ⟨360, by decide⟩ = .negated ∧
    nightAt ⟨some ⟨1380, by decide⟩⟩ ⟨1320, by decide⟩ = .negated ∧
    nightAt ⟨some ⟨1380, by decide⟩⟩ ⟨1380, by decide⟩ = .established ∧
    nightAt ⟨some ⟨1380, by decide⟩⟩ ⟨419, by decide⟩ = .established ∧
    nightAt ⟨some ⟨1380, by decide⟩⟩ ⟨420, by decide⟩ = .negated := by
  decide

theorem nightConstructionRules_iff (f : NightConstructionFacts)
    (rule : NightRule) (minute : Fin 1440) :
    ((nightConstructionAssessment f rule minute).prohibitionViolation = .established ↔
      f.inConcentratedArea = .established ∧
      f.generatesConstructionNoise = .established ∧
      nightAt rule minute = .established ∧
      f.emergencyRepairOrRescue = .negated ∧
      f.continuousSpecialNeed = .negated) ∧
    ((nightConstructionAssessment f rule minute).continuousApprovalBreachLiteral = .established ↔
      f.continuousSpecialNeed = .established ∧
      (f.certificateObtained = .negated ∨
       (f.postedAtSite = .negated ∧ f.otherwisePublicized = .negated))) ∧
    ((nightConstructionAssessment f rule minute).continuousApprovalBreachSystematic = .established ↔
      f.inConcentratedArea = .established ∧
      f.generatesConstructionNoise = .established ∧
      nightAt rule minute = .established ∧
      f.continuousSpecialNeed = .established ∧
      (f.certificateObtained = .negated ∨
       (f.postedAtSite = .negated ∧ f.otherwisePublicized = .negated))) ∧
    ((nightConstructionAssessment f rule minute).continuousApprovalBreach =
      agreedReading
        (nightConstructionAssessment f rule minute).continuousApprovalBreachLiteral
        (nightConstructionAssessment f rule minute).continuousApprovalBreachSystematic) := by
  simp [nightConstructionAssessment, FactStatus.and_eq_established_iff, not_established_iff,
    and_negated_iff, or_negated_iff, and_assoc]

-- 抢险例外无需第2款证明公告；夜间特殊连续施工缺证明时，字面与体系读法均支持第2款违反，默认亦为成立；
-- 非夜间（06:00）缺证明时，字面读法为成立、体系读法为否定，两读法冲突，默认保持未定。
example :
    let f : NightConstructionFacts := ⟨.established, .established, .established, .negated,
      .negated, .negated, .negated⟩
    (nightConstructionAssessment f ⟨none⟩ ⟨1320, by decide⟩).prohibitionViolation = .negated ∧
    (nightConstructionAssessment f ⟨none⟩ ⟨1320, by decide⟩).continuousApprovalBreach = .negated ∧
    let g : NightConstructionFacts := ⟨.established, .established, .negated, .established,
      .negated, .established, .negated⟩
    (nightConstructionAssessment g ⟨none⟩ ⟨1320, by decide⟩).prohibitionViolation = .negated ∧
    (nightConstructionAssessment g ⟨none⟩ ⟨1320, by decide⟩).continuousApprovalBreachLiteral =
      .established ∧
    (nightConstructionAssessment g ⟨none⟩ ⟨1320, by decide⟩).continuousApprovalBreach = .established ∧
    let h : NightConstructionFacts := ⟨.established, .established, .negated, .established,
      .negated, .negated, .negated⟩
    (nightConstructionAssessment h ⟨none⟩ ⟨360, by decide⟩).prohibitionViolation = .negated ∧
    (nightConstructionAssessment h ⟨none⟩ ⟨360, by decide⟩).continuousApprovalBreachLiteral =
      .established ∧
    (nightConstructionAssessment h ⟨none⟩ ⟨360, by decide⟩).continuousApprovalBreachSystematic =
      .negated ∧
    (nightConstructionAssessment h ⟨none⟩ ⟨360, by decide⟩).continuousApprovalBreach = .undetermined := by
  decide

/-! ## 第575条：交通基础设施噪声重点路段措施与治理方案

第2款要求新建、改建、扩建经过噪声敏感建筑物集中区域的高速公路、城市高架、铁路和城市
轨道交通线路等的建设单位，在可能造成噪声污染的重点路段设置声屏障或者采取其他减振降噪
措施，并符合技术规范和标准。第3款规定违反前款由县级以上人民政府指定部门责令制定、实施
治理方案。 -/

@[legal_model] structure TransportNoiseFacts where
  /-- 新建、改建或扩建交通基础设施项目。 -/
  newRebuildExpand : FactStatus
  /-- 属于高速公路、城市高架、铁路、城市轨道交通线路等列明类型。 -/
  listedTransportType : FactStatus
  /-- 经过噪声敏感建筑物集中区域。 -/
  passesConcentratedArea : FactStatus
  /-- 存在可能造成噪声污染的重点路段。 -/
  keySectionLikelyPollution : FactStatus
  /-- 已在重点路段设置声屏障。 -/
  installedNoiseBarrier : FactStatus
  /-- 已采取其他减少振动、降低噪声的措施。 -/
  tookOtherMitigation : FactStatus
  /-- 符合相关交通基础设施工程技术规范和标准的要求。 -/
  meetsTechnicalStandard : FactStatus
  /-- 县级以上人民政府指定部门具备本条职责。 -/
  designatedDeptCompetent : FactStatus

@[legal_model] def transportProjectScope (f : TransportNoiseFacts) : FactStatus :=
  f.newRebuildExpand.and (f.listedTransportType.and f.passesConcentratedArea)

@[legal_model] def transportMeasureCompliance (f : TransportNoiseFacts) : FactStatus :=
  (f.installedNoiseBarrier.or f.tookOtherMitigation).and f.meetsTechnicalStandard

@[legal_model] structure TransportAssessment where
  /-- 第2款重点路段措施的违反状态。 -/
  violation : FactStatus
  /-- 第3款指定部门责令制定、实施治理方案的职责触发状态。 -/
  treatmentPlanOrder : FactStatus

@[legal_model] def transportAssessment (f : TransportNoiseFacts) : TransportAssessment :=
  let scope := transportProjectScope f
  let violation := scope.and
    (f.keySectionLikelyPollution.and (transportMeasureCompliance f).not)
  ⟨violation, f.designatedDeptCompetent.and violation⟩

@[legal_source] def art575p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 575, "2"⟩
  quotation := "新建、改建、扩建经过噪声敏感建筑物集中区域的高速公路、城市高架、铁路和城市轨道交通线路等的，建设单位应当在可能造成噪声污染的重点路段设置声屏障或者采取其他减少振动、降低噪声的措施，符合相关交通基础设施工程技术规范和标准的要求。"

@[legal_source] def art575p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 575, "3"⟩
  quotation := "建设单位违反前款规定的，由县级以上人民政府指定的部门责令制定、实施治理方案。"

@[legal_model] def transportModel : LegalModel (TransportNoiseFacts → TransportAssessment) :=
  ⟨{ source := art575p2
     methods := [.literal, .systematic]
     supporting := [⟨art575p3, .relatedProvision, "第3款规定前款违反时由县级以上人民政府指定部门责令制定、实施治理方案。"⟩]
     conclusion := "第2款以列明交通项目经过噪声敏感建筑物集中区域为适用范围，以可能造成噪声污染的重点路段为措施义务所在；声屏障与其他减振降噪措施择一，且须符合相关技术规范和标准。第3款在违反成立且指定部门具备职责时触发责令治理方案职责。"
     scopeNote := "“等重点路段”“可能造成噪声污染”和具体技术标准须外部核定；不判断技术规范制定义务（第1款）、治理方案内容或实施期限。"
     externalFacts := ["项目是否新建改建扩建、是否属于列明交通类型、是否经过集中区域、是否存在重点路段、是否设置声屏障或采取其他措施、是否符合技术标准、指定部门及职责。"] },
   transportAssessment⟩

theorem transportRules_iff (f : TransportNoiseFacts) :
    ((transportAssessment f).violation = .established ↔
      f.newRebuildExpand = .established ∧
      f.listedTransportType = .established ∧
      f.passesConcentratedArea = .established ∧
      f.keySectionLikelyPollution = .established ∧
      ((f.installedNoiseBarrier = .negated ∧ f.tookOtherMitigation = .negated) ∨
       f.meetsTechnicalStandard = .negated)) ∧
    ((transportAssessment f).treatmentPlanOrder = .established ↔
      f.designatedDeptCompetent = .established ∧
      (transportAssessment f).violation = .established) := by
  simp [transportAssessment, transportProjectScope, transportMeasureCompliance,
    FactStatus.and_eq_established_iff, not_established_iff, and_negated_iff, or_negated_iff,
    and_assoc]

-- 声屏障与其他措施择一即可；标准不达标时即使已设声屏障仍构成违反；项目范围外不触发。
example :
    (transportAssessment ⟨.established, .established, .established, .established,
      .established, .negated, .established, .established⟩).violation = .negated ∧
    (transportAssessment ⟨.established, .established, .established, .established,
      .negated, .established, .established, .established⟩).violation = .negated ∧
    (transportAssessment ⟨.established, .established, .established, .established,
      .established, .negated, .negated, .established⟩).violation = .established ∧
    (transportAssessment ⟨.negated, .established, .established, .established,
      .negated, .negated, .negated, .established⟩).violation = .negated ∧
    (transportAssessment ⟨.established, .established, .established, .established,
      .negated, .negated, .negated, .established⟩).treatmentPlanOrder = .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.NoiseControl
