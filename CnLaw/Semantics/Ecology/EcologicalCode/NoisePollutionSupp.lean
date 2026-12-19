import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》噪声污染防治补充规则

2026-08-15 施行，`cn_07_001`（`CnLawNational.S.Ecology.S001`）。本模块是噪声污染防治
分编的补充专题，只选取未由同分编核心规则交付覆盖的可判定硬义务、禁止与公权力边界：
第555条（产品噪声限值与监督抽查）、第557条（建设布局防噪声距离与交通干线定义）、
第562条（查封、扣押的触发与授权边界）、第570条（低噪声施工优先与指导名录）、
第574条（规划、选线与机场选址的噪声义务）、第576条（机动车噪声义务与禁止）。

条文逐字取自 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 锚点镜像。
已由核心规则交付覆盖的第547、553、558、566、569、571、572、575条，以及开放审查已
覆盖的第102、106、107条，不在本模块重复建模。已废止的单行《噪声污染防治法》不作为
现行法形式化。

所有输入事实使用三值 `FactStatus`：`undetermined` 表示尚未核定，不推定为合规或已违反。
国家标准、噪声限值、技术规范、“严重污染”“合理”“尽量”“优先”“适时”等开放要件
以及机关职责范围，均留给外部核定，不发明数值阈值。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.NoisePollutionSupp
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

/-! ## 第555条：产品噪声限值的注明、禁止与监督抽查

第1款授权国务院标准化主管部门会同有关部门，对可能产生噪声污染的工业设备、施工机械、
机动车、铁路机车车辆、城市轨道交通车辆、民用航空器、机动船舶、电气电子产品、建筑
附属设备等产品规定噪声限值。第2款要求在有关技术文件中注明使用时产生噪声的限值，
并禁止生产、进口或者销售不符合噪声限值的产品。第3款规定县级以上人民政府市场监督
管理等有关部门的监督抽查、特种设备使用时噪声的监督抽测以及生态环境主管部门的配合。

模型把“前款规定的产品”的领域范围（明列类别与其他可能产生噪声污染的产品）与限值
是否已规定分开核定；限值未规定时，不能凭空认定“不符合噪声限值”或“已注明限值”。
监督抽查针对“有噪声限值的产品”，不以第1款类别已核定为其额外要件。三款义务主体与
触发条件分别核验，不合并为单一责任结论。 -/

@[legal_model] structure ProductNoiseFacts where
  /-- 产品属于第1款明列的工业设备、施工机械、机动车、铁路机车车辆、城市轨道交通车辆、
      民用航空器、机动船舶、电气电子产品、建筑附属设备等类别之一。 -/
  listedProductCategory : FactStatus
  /-- 产品属于明列类别之外、其他可能产生噪声污染的产品（“等产品”开放部分）。 -/
  otherNoiseProneProduct : FactStatus
  /-- 该产品的技术规范或者产品质量标准已规定噪声限值。 -/
  noiseLimitPrescribed : FactStatus
  /-- 产品符合规定的噪声限值。 -/
  meetsNoiseLimit : FactStatus
  /-- 有关技术文件已注明产品使用时产生噪声的限值。 -/
  technicalDocNotesUseNoiseLimit : FactStatus
  /-- 该产品被生产。 -/
  produced : FactStatus
  /-- 该产品被进口。 -/
  imported : FactStatus
  /-- 该产品被销售。 -/
  sold : FactStatus
  /-- 县级以上人民政府市场监督管理等有关部门。 -/
  countyOrHigherMarketRegulator : FactStatus
  /-- 该监督事项属于该部门职责范围。 -/
  withinDutyScope : FactStatus
  /-- 已对生产、销售的有噪声限值的产品实施监督抽查。 -/
  spotCheckPerformed : FactStatus
  /-- 对象属于电梯等特种设备。 -/
  specialEquipmentLikeElevator : FactStatus
  /-- 该特种设备正在使用。 -/
  specialEquipmentInUse : FactStatus
  /-- 已对特种设备使用时发出的噪声实施监督抽测。 -/
  spotTestPerformed : FactStatus
  /-- 市场监督管理部门正在依法进行本款监督抽查或者监督抽测。 -/
  marketSupervisionUnderway : FactStatus
  /-- 生态环境主管部门予以配合。 -/
  ecologyDeptCooperates : FactStatus

@[legal_model] def productScope (f : ProductNoiseFacts) : FactStatus :=
  f.listedProductCategory.or f.otherNoiseProneProduct

@[legal_model] structure ProductRuleAssessment where
  /-- 未在有关技术文件中注明使用时噪声限值的违反状态。 -/
  annotationBreach : FactStatus
  /-- 生产、进口或者销售不符合噪声限值产品的禁止违反状态。 -/
  prohibitedProductionImportSale : FactStatus

@[legal_model] def productRuleAssessment (f : ProductNoiseFacts) : ProductRuleAssessment :=
  let covered := productScope f
  let acts := f.produced.or (f.imported.or f.sold)
  ⟨covered.and (f.noiseLimitPrescribed.and f.technicalDocNotesUseNoiseLimit.not),
   covered.and (f.noiseLimitPrescribed.and (f.meetsNoiseLimit.not.and acts))⟩

@[legal_model] structure ProductSupervisionAssessment where
  /-- 未对生产、销售的有噪声限值产品实施监督抽查的违反状态。 -/
  spotCheckBreach : FactStatus
  /-- 未对使用中的电梯等特种设备实施噪声监督抽测的违反状态。 -/
  specialEquipmentSpotTestBreach : FactStatus
  /-- 生态环境主管部门未予配合的违反状态。 -/
  ecologyCooperationBreach : FactStatus

@[legal_model] def productSupervisionAssessment (f : ProductNoiseFacts) :
    ProductSupervisionAssessment :=
  let producingOrSelling := f.produced.or f.sold
  ⟨f.countyOrHigherMarketRegulator.and
     (f.withinDutyScope.and (f.noiseLimitPrescribed.and
       (producingOrSelling.and f.spotCheckPerformed.not))),
   f.countyOrHigherMarketRegulator.and
     (f.withinDutyScope.and (f.specialEquipmentLikeElevator.and
       (f.specialEquipmentInUse.and f.spotTestPerformed.not))),
   f.marketSupervisionUnderway.and f.ecologyDeptCooperates.not⟩

@[legal_source] def art555p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 555, "1"⟩
  quotation := "国务院标准化主管部门会同国务院发展改革、生态环境、工业和信息化、住房城乡建设、交通运输、铁路监督管理、民用航空、海事等有关部门，对可能产生噪声污染的工业设备、施工机械、机动车、铁路机车车辆、城市轨道交通车辆、民用航空器、机动船舶、电气电子产品、建筑附属设备等产品，根据噪声污染防治的要求和国家经济、技术条件，在其技术规范或者产品质量标准中规定噪声限值。"

@[legal_source] def art555p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 555, "2"⟩
  quotation := "前款规定的产品使用时产生噪声的限值，应当在有关技术文件中注明。禁止生产、进口或者销售不符合噪声限值的产品。"

@[legal_source] def art555p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 555, "3"⟩
  quotation := "县级以上人民政府市场监督管理等有关部门应当在各自职责范围内对生产、销售的有噪声限值的产品进行监督抽查，对电梯等特种设备使用时发出的噪声进行监督抽测，生态环境主管部门予以配合。"

@[legal_model] def productRuleModel :
    LegalModel (ProductNoiseFacts → ProductRuleAssessment) :=
  ⟨{ source := art555p2
     methods := [.literal, .systematic]
     supporting := [
       ⟨art555p1, .relatedProvision, "第1款规定产品类别范围与噪声限值的设定，是第2款“前款规定的产品”与“不符合噪声限值”的前提。"⟩,
       ⟨art555p3, .relatedProvision, "第3款规定市场监督管理部门与生态环境主管部门的监督职责，与本款产品义务分开核验。"⟩]
     conclusion := "注明义务以产品落入第1款范围且已规定噪声限值为前提，未注明即构成违反；生产、进口、销售不符合限值产品的禁止以落入范围、已规定限值、不符合限值及三种行为之一为共同要件，三种行为分别核定。"
     scopeNote := "具体噪声限值、技术文件形式和第1款标准制定程序由外部规范核定；限值未规定时不推定产品不符合限值，也不推定已履行注明义务。不判断行政处罚或其他法律责任。"
     assumptions := ["“等产品”的开放部分单列为其他可能产生噪声污染的产品，不用明列类别排除。"]
     externalFacts := ["产品类别、是否已规定噪声限值、是否符合限值、技术文件是否注明使用噪声限值、是否生产进口销售。"] },
   productRuleAssessment⟩

@[legal_model] def productSupervisionModel :
    LegalModel (ProductNoiseFacts → ProductSupervisionAssessment) :=
  ⟨{ source := art555p3
     methods := [.literal]
     supporting := [
       ⟨art555p1, .relatedProvision, "第1款规定噪声限值的产品来源。"⟩,
       ⟨art555p2, .relatedProvision, "第2款区分产品义务与监督抽查对象。"⟩]
     conclusion := "县级以上的市场监督管理部门在各自职责范围内，对生产、销售的有噪声限值产品负有监督抽查义务，对使用中的电梯等特种设备负有噪声监督抽测义务；生态环境主管部门在监督活动进行时负有配合义务。三项义务分别以主体、职责范围、对象与行为为要件。"
     scopeNote := "市场监督管理等有关部门的具体范围、职责分工以及“生产、销售”“特种设备”的认定由外部规范与事实核定；本模型不将监督抽查义务扩大为对全部产品的普遍检验义务。"
     assumptions := ["“市场监督管理等有关部门”作为外部机关资格核定；仅在监督抽查或抽测活动实际进行时评价生态环境主管部门的配合义务。"]
     externalFacts := ["机关层级与职责范围、产品是否有噪声限值、是否生产销售、是否特种设备及使用中、是否实施抽查抽测、监督活动是否进行、生态环境主管部门是否配合。"] },
   productSupervisionAssessment⟩

theorem productNoiseRules_iff (f : ProductNoiseFacts) :
    ((productRuleAssessment f).annotationBreach = .established ↔
      productScope f = .established ∧ f.noiseLimitPrescribed = .established ∧
      f.technicalDocNotesUseNoiseLimit = .negated) ∧
    ((productRuleAssessment f).prohibitedProductionImportSale = .established ↔
      productScope f = .established ∧ f.noiseLimitPrescribed = .established ∧
      f.meetsNoiseLimit = .negated ∧
      (f.produced = .established ∨ f.imported = .established ∨ f.sold = .established)) ∧
    ((productSupervisionAssessment f).spotCheckBreach = .established ↔
      f.countyOrHigherMarketRegulator = .established ∧ f.withinDutyScope = .established ∧
      f.noiseLimitPrescribed = .established ∧
      (f.produced = .established ∨ f.sold = .established) ∧
      f.spotCheckPerformed = .negated) ∧
    ((productSupervisionAssessment f).specialEquipmentSpotTestBreach = .established ↔
      f.countyOrHigherMarketRegulator = .established ∧ f.withinDutyScope = .established ∧
      f.specialEquipmentLikeElevator = .established ∧ f.specialEquipmentInUse = .established ∧
      f.spotTestPerformed = .negated) ∧
    ((productSupervisionAssessment f).ecologyCooperationBreach = .established ↔
      f.marketSupervisionUnderway = .established ∧ f.ecologyDeptCooperates = .negated) := by
  simp [productRuleAssessment, productSupervisionAssessment, productScope,
    FactStatus.and_eq_established_iff, not_established_iff, or_established_iff]

-- 明列类别未命中但开放类别成立仍属第1款产品；限值未规定时不触发注明或不符合限值。
-- 生产、进口、销售任一行为均可成立禁止；未生产销售时监督抽查义务不触发。
example :
    (productRuleAssessment ⟨.negated, .established, .established, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).annotationBreach = .established ∧
    (productRuleAssessment ⟨.established, .negated, .negated, .negated, .negated,
      .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).prohibitedProductionImportSale = .negated ∧
    (productRuleAssessment ⟨.established, .negated, .established, .negated, .negated,
      .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).prohibitedProductionImportSale = .established ∧
    (productRuleAssessment ⟨.established, .negated, .undetermined, .negated, .negated,
      .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).annotationBreach = .undetermined := by
  decide

-- 监督抽查以有噪声限值、生产或销售且主体与职责范围为要件；抽查未履行且要件成立才违反。
-- 非县级以上机关或职责范围外不触发；特种设备未使用时不作抽测义务违反。
example :
    (productSupervisionAssessment ⟨.established, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .established, .negated, .negated, .negated,
      .negated, .established, .negated⟩).spotCheckBreach = .negated ∧
    (productSupervisionAssessment ⟨.established, .negated, .established, .negated, .negated,
      .established, .negated, .negated, .established, .established, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).spotCheckBreach = .established ∧
    (productSupervisionAssessment ⟨.established, .negated, .established, .negated, .negated,
      .negated, .negated, .established, .established, .established, .negated, .negated, .negated,
      .negated, .negated, .negated⟩).spotCheckBreach = .established ∧
    (productSupervisionAssessment ⟨.established, .negated, .established, .negated, .negated,
      .negated, .negated, .negated, .established, .established, .negated, .negated, .negated,
      .negated, .established, .negated⟩).specialEquipmentSpotTestBreach = .negated ∧
    (productSupervisionAssessment ⟨.established, .negated, .established, .negated, .negated,
      .negated, .negated, .negated, .established, .established, .negated, .established, .established,
      .negated, .negated, .negated⟩).specialEquipmentSpotTestBreach = .established ∧
    (productSupervisionAssessment ⟨.established, .negated, .established, .negated, .negated,
      .negated, .negated, .negated, .established, .established, .negated, .negated, .negated,
      .negated, .established, .negated⟩).ecologyCooperationBreach = .established := by
  decide

/-! ## 第557条：防噪声距离与交通干线法定类别

第1款要求确定建设布局时，根据国家声环境质量标准和民用建筑隔声设计相关标准，合理
划定建筑物与交通干线等的防噪声距离，并提出相应的规划设计要求。模型把两项标准、
距离划定与规划设计要求作为并列合规要素，任一确定未履行且建设布局确定事实成立即
构成违反。第2款明列九类交通干线，未设“等”字，按封闭列举建模；未列入的类别不属
本条所称交通干线，该列举是否封闭留待法学复核。 -/

@[legal_model, legal_non_action] inductive TransportTrunkKind where
  | railway
  | expressway
  | firstClassHighway
  | secondClassHighway
  | urbanExpressway
  | urbanArterialRoad
  | urbanSecondaryArterialRoad
  | urbanRailTransitLine
  | inlandHighGradeWaterway
  deriving DecidableEq, Repr

@[legal_model] def isTransportTrunk : Option TransportTrunkKind → FactStatus
  | none => .negated
  | some _ => .established

@[legal_source] def art557p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 557, "1"⟩
  quotation := "确定建设布局，应当根据国家声环境质量标准和民用建筑隔声设计相关标准，合理划定建筑物与交通干线等的防噪声距离，并提出相应的规划设计要求。"

@[legal_source] def art557p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 557, "2"⟩
  quotation := "前款所称交通干线，包括铁路、高速公路、一级公路、二级公路、城市快速路、城市主干路、城市次干路、城市轨道交通线路、内河高等级航道。"

@[legal_model] def transportTrunkKinds : LegalModel (List TransportTrunkKind) :=
  ⟨{ source := art557p2
     methods := [.literal]
     conclusion := "第2款明列九类交通干线，未设“等”字；本模型按封闭列举建立九类法定词表，九类之外由 none 表示，不属本条所称交通干线。"
     scopeNote := "只判断道路、线路或航道是否落入第557条第2款的法定类别；具体项目归类的事实核对另行核定。“包括”是否封闭解释留待法学复核。"
     externalFacts := ["项目或线路所属的法定交通设施类别。"] },
   [.railway, .expressway, .firstClassHighway, .secondClassHighway, .urbanExpressway,
    .urbanArterialRoad, .urbanSecondaryArterialRoad, .urbanRailTransitLine,
    .inlandHighGradeWaterway]⟩

@[legal_model] def transportTrunkKindsMap :
    LegalModel.EnumerationMapping transportTrunkKinds where
  entries := [("铁路", [.railway]), ("高速公路", [.expressway]),
              ("一级公路", [.firstClassHighway]), ("二级公路", [.secondClassHighway]),
              ("城市快速路", [.urbanExpressway]), ("城市主干路", [.urbanArterialRoad]),
              ("城市次干路", [.urbanSecondaryArterialRoad]),
              ("城市轨道交通线路", [.urbanRailTransitLine]),
              ("内河高等级航道", [.inlandHighGradeWaterway])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def transportTrunkDefinitionModel :
    LegalModel (Option TransportTrunkKind → FactStatus) :=
  ⟨{ source := art557p2
     methods := [.literal]
     conclusion := "第2款明列九类交通干线，未设“等”字；本模型按封闭列举，九类之外为 none，不属本条所称交通干线。"
     scopeNote := "只判断道路、线路或航道是否落入第557条第2款的法定类别；具体项目归类的事实核对另行核定。“包括”是否封闭解释留待法学复核。"
     externalFacts := ["项目或线路所属的法定交通设施类别。"] },
   isTransportTrunk⟩

theorem transportTrunk_iff (k : Option TransportTrunkKind) :
    isTransportTrunk k = .established ↔
      k = some .railway ∨ k = some .expressway ∨ k = some .firstClassHighway ∨
      k = some .secondClassHighway ∨ k = some .urbanExpressway ∨
      k = some .urbanArterialRoad ∨ k = some .urbanSecondaryArterialRoad ∨
      k = some .urbanRailTransitLine ∨ k = some .inlandHighGradeWaterway := by
  cases k with
  | none => decide
  | some kind => cases kind <;> decide

@[legal_model] structure LayoutDistanceFacts where
  /-- 确定建设布局。 -/
  determinesConstructionLayout : FactStatus
  /-- 依据国家声环境质量标准。 -/
  basedOnNationalAcousticQualityStandard : FactStatus
  /-- 依据民用建筑隔声设计相关标准。 -/
  basedOnCivilBuildingInsulationStandard : FactStatus
  /-- 合理划定建筑物与交通干线等的防噪声距离。 -/
  designatesPreventionDistanceReasonably : FactStatus
  /-- 提出相应的规划设计要求。 -/
  proposesPlanningDesignRequirements : FactStatus

@[legal_model] def layoutDistanceCompliance (f : LayoutDistanceFacts) : FactStatus :=
  f.basedOnNationalAcousticQualityStandard.and
    (f.basedOnCivilBuildingInsulationStandard.and
      (f.designatesPreventionDistanceReasonably.and f.proposesPlanningDesignRequirements))

@[legal_model] def layoutDistanceBreach (f : LayoutDistanceFacts) : FactStatus :=
  f.determinesConstructionLayout.and (layoutDistanceCompliance f).not

@[legal_model] def layoutDistanceModel :
    LegalModel (LayoutDistanceFacts → FactStatus) :=
  ⟨{ source := art557p1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art557p2, .relatedProvision, "第2款规定“交通干线”的九类法定范围。"⟩]
     conclusion := "确定建设布局的，须依据国家声环境质量标准和民用建筑隔声设计相关标准，合理划定防噪声距离并提出规划设计要求；任一合规要素确定未履行且布局确定事实成立，即构成违反。"
     scopeNote := "“合理”以及两项标准的具体内容由外部规范与事实核定，不发明距离数值。不判断规划审批、许可或行政处罚。"
     assumptions := ["两项标准依据、距离划定与规划设计要求分别核定；未确定建设布局时不触发本款义务。"]
     externalFacts := ["是否确定建设布局、是否依据两项标准、是否合理划定防噪声距离、是否提出规划设计要求。"] },
   layoutDistanceBreach⟩

theorem layoutDistanceRules_iff (f : LayoutDistanceFacts) :
    layoutDistanceBreach f = .established ↔
      f.determinesConstructionLayout = .established ∧
      (f.basedOnNationalAcousticQualityStandard = .negated ∨
       f.basedOnCivilBuildingInsulationStandard = .negated ∨
       f.designatesPreventionDistanceReasonably = .negated ∨
       f.proposesPlanningDesignRequirements = .negated) := by
  simp [layoutDistanceBreach, layoutDistanceCompliance,
    FactStatus.and_eq_established_iff, not_established_iff, and_negated_iff]

-- 未确定建设布局时不构成违反；确定布局但任一标准依据或规划要求确定缺失即违反。
-- 合规要素均未确定否定但有一项未核定时，保持未定。
example :
    (layoutDistanceBreach ⟨.negated, .negated, .negated, .negated, .negated⟩) = .negated ∧
    (layoutDistanceBreach ⟨.established, .established, .established,
      .established, .negated⟩) = .established ∧
    (layoutDistanceBreach ⟨.established, .established, .negated,
      .established, .established⟩) = .established ∧
    (layoutDistanceBreach ⟨.established, .undetermined, .established,
      .established, .established⟩) = .undetermined := by
  decide

-- 九类明列交通干线成立；未列入类别否定。
example :
    isTransportTrunk (some .railway) = .established ∧
    isTransportTrunk (some .inlandHighGradeWaterway) = .established ∧
    isTransportTrunk none = .negated := by
  decide

/-! ## 第562条：查封、扣押的触发与授权边界

排放噪声造成严重污染，被责令改正拒不改正的，生态环境主管部门和其他负有噪声污染
防治监督管理职责的部门，可以依法查封、扣押排放噪声的场所、设施、设备、工具、物品。
本条是公权力授权条款而非义务条款：模型分别计算触发要件、授权成立与“实际查封扣押
但无授权”的违法状态，不把“可以”变成“应当”，也不以触发成立推定必须实施。 -/

@[legal_model] structure SeizureFacts where
  /-- 排放噪声。 -/
  emitsNoise : FactStatus
  /-- 造成严重污染。 -/
  causesSeriousPollution : FactStatus
  /-- 已被责令改正。 -/
  orderedToCorrect : FactStatus
  /-- 拒不改正。 -/
  refusesToCorrect : FactStatus
  /-- 属于生态环境主管部门或者其他负有噪声污染防治监督管理职责的部门。 -/
  competentDepartment : FactStatus
  /-- 被查封、扣押对象属于排放噪声的场所、设施、设备、工具、物品之一。 -/
  objectWithinNoiseEmittingListedScope : FactStatus
  /-- 遵循法定程序。 -/
  followsLegalProcedure : FactStatus
  /-- 实际实施了查封或者扣押。 -/
  sealsOrDetains : FactStatus

@[legal_model] def seizureTrigger (f : SeizureFacts) : FactStatus :=
  f.emitsNoise.and
    (f.causesSeriousPollution.and (f.orderedToCorrect.and f.refusesToCorrect))

@[legal_model] def seizureAuthorization (f : SeizureFacts) : FactStatus :=
  f.competentDepartment.and
    ((seizureTrigger f).and
      (f.objectWithinNoiseEmittingListedScope.and f.followsLegalProcedure))

@[legal_model] structure SeizureAssessment where
  /-- 查封、扣押授权触发要件成立状态。 -/
  triggerEstablished : FactStatus
  /-- 依法实施查封、扣押的授权成立状态，不表示必须实施。 -/
  authorized : FactStatus
  /-- 实际实施查封、扣押但欠缺授权的违法状态。 -/
  unlawfulSeizure : FactStatus

@[legal_model] def seizureAssessment (f : SeizureFacts) : SeizureAssessment :=
  ⟨seizureTrigger f, seizureAuthorization f,
   f.sealsOrDetains.and (seizureAuthorization f).not⟩

@[legal_source] def art562 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 562, "1"⟩
  quotation := "排放噪声造成严重污染，被责令改正拒不改正的，生态环境主管部门和其他负有噪声污染防治监督管理职责的部门，可以依法查封、扣押排放噪声的场所、设施、设备、工具、物品。"

@[legal_model] def seizureModel : LegalModel (SeizureFacts → SeizureAssessment) :=
  ⟨{ source := art562
     methods := [.literal, .systematic]
     conclusion := "触发须同时具备排放噪声、造成严重污染、被责令改正与拒不改正；授权须机关适格、触发成立、对象属于排放噪声的场所设施设备工具物品并以法定程序实施。授权是裁量权限，不产生必须查封扣押的义务；实际查封扣押欠缺授权时构成违法状态。"
     scopeNote := "“严重污染”与“依法”的具体程序、期限和对象认定由外部规范核定；不判断查封扣押范围争议、行政强制程序或赔偿后果。"
     assumptions := ["“被责令改正拒不改正”拆为“已被责令改正”与“拒不改正”两项分别核定。",
       "对象范围作为外部事实核定，涵盖条文所列五类排放噪声的对象。"]
     externalFacts := ["排放噪声、严重污染、责令改正、拒不改正、机关是否适格、对象是否属于所列范围、是否遵循法定程序、是否实际查封扣押。"] },
   seizureAssessment⟩

theorem seizureRules_iff (f : SeizureFacts) :
    (seizureTrigger f = .established ↔
      f.emitsNoise = .established ∧ f.causesSeriousPollution = .established ∧
      f.orderedToCorrect = .established ∧ f.refusesToCorrect = .established) ∧
    (seizureAuthorization f = .established ↔
      f.competentDepartment = .established ∧
      f.emitsNoise = .established ∧ f.causesSeriousPollution = .established ∧
      f.orderedToCorrect = .established ∧ f.refusesToCorrect = .established ∧
      f.objectWithinNoiseEmittingListedScope = .established ∧
      f.followsLegalProcedure = .established) ∧
    ((seizureAssessment f).unlawfulSeizure = .established ↔
      f.sealsOrDetains = .established ∧ seizureAuthorization f = .negated) := by
  simp [seizureAssessment, seizureTrigger, seizureAuthorization,
    FactStatus.and_eq_established_iff, not_established_iff, and_assoc]

-- 授权成立不等于必须实施：未实际查封扣押时违法状态否定。
-- 机关不适格、未责令改正、拒不改正不成立、对象范围外或程序缺失均不发生授权；
-- 实际实施且授权确定否定时构成违法，授权未定时保持未定。
example :
    let f : SeizureFacts := ⟨.established, .established, .established, .established,
      .established, .established, .established, .negated⟩
    seizureTrigger f = .established ∧
    seizureAuthorization f = .established ∧
    (seizureAssessment f).unlawfulSeizure = .negated := by
  decide

example :
    (seizureAssessment ⟨.established, .established, .established, .established,
      .negated, .established, .established, .established⟩).unlawfulSeizure = .established ∧
    (seizureAssessment ⟨.established, .established, .negated, .negated,
      .established, .established, .established, .established⟩).unlawfulSeizure = .established ∧
    (seizureAssessment ⟨.established, .established, .established, .established,
      .established, .established, .undetermined, .established⟩).unlawfulSeizure = .undetermined ∧
    (seizureAssessment ⟨.established, .established, .established, .established,
      .established, .established, .established, .negated⟩).authorized = .established := by
  decide

/-! ## 第570条：低噪声施工工艺设备的优先使用与指导名录

在噪声敏感建筑物集中区域施工作业，或者因施工作业可能造成严重污染的，应当优先使用
低噪声施工工艺和设备；国务院工业和信息化主管部门会同国务院生态环境、住房城乡建设、
市场监督管理等有关部门，制定公布低噪声施工设备指导名录并适时更新。

两个触发事由为择一关系；义务是“优先使用”而非绝对禁止使用非低噪声设备，优先性以
低噪声工艺设备的可得性与实际选择外部核定。名录义务面向国务院指定部门，制定公布与
适时更新为持续义务，不设行政处罚内容。 -/

@[legal_model] structure LowNoiseConstructionFacts where
  /-- 在噪声敏感建筑物集中区域施工作业。 -/
  inConcentratedArea : FactStatus
  /-- 因施工作业可能造成严重污染。 -/
  likelySeriousPollution : FactStatus
  /-- 施工中优先使用低噪声施工工艺和设备。 -/
  prioritizedLowNoiseCraftAndEquipment : FactStatus

@[legal_model] def lowNoiseConstructionTrigger (f : LowNoiseConstructionFacts) : FactStatus :=
  f.inConcentratedArea.or f.likelySeriousPollution

@[legal_model] def lowNoisePriorityBreach (f : LowNoiseConstructionFacts) : FactStatus :=
  (lowNoiseConstructionTrigger f).and f.prioritizedLowNoiseCraftAndEquipment.not

@[legal_model] structure CatalogueFacts where
  /-- 国务院指定部门制定公布低噪声施工设备指导名录。 -/
  formulatedAndPublished : FactStatus
  /-- 该名录适时更新。 -/
  timelyUpdated : FactStatus

@[legal_model] def catalogueCompliance (f : CatalogueFacts) : FactStatus :=
  f.formulatedAndPublished.and f.timelyUpdated

@[legal_model] def catalogueDutyBreach (f : CatalogueFacts) : FactStatus :=
  (catalogueCompliance f).not

@[legal_source] def art570p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 570, "1"⟩
  quotation := "在噪声敏感建筑物集中区域施工作业或者因施工作业可能造成严重污染的，应当优先使用低噪声施工工艺和设备。"

@[legal_source] def art570p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 570, "2"⟩
  quotation := "国务院工业和信息化主管部门会同国务院生态环境、住房城乡建设、市场监督管理等有关部门，制定公布低噪声施工设备指导名录并适时更新。"

@[legal_model] def lowNoisePriorityModel :
    LegalModel (LowNoiseConstructionFacts → FactStatus) :=
  ⟨{ source := art570p1
     methods := [.literal]
     conclusion := "集中区域施工与可能造成严重污染择一成立即触发优先使用低噪声施工工艺和设备的义务；“优先使用”未满足即构成违反。"
     scopeNote := "“优先使用”以工艺设备的可得性与选择比较外部核定，不解释为绝对禁止使用所有非低噪声设备；不判断施工主体内部责任划分或处罚。"
     assumptions := ["两个触发事由分别核定；“优先使用工艺和设备”作为综合选择事实核定。"]
     externalFacts := ["是否在集中区域施工、是否可能造成严重污染、是否优先使用低噪声施工工艺和设备。"] },
   lowNoisePriorityBreach⟩

@[legal_model] def catalogueModel : LegalModel (CatalogueFacts → FactStatus) :=
  ⟨{ source := art570p2
     methods := [.literal]
     conclusion := "国务院工业和信息化主管部门会同国务院生态环境、住房城乡建设、市场监督管理等有关部门，负有制定公布低噪声施工设备指导名录并适时更新的义务；制定公布与适时更新任一确定未履行即构成违反。"
     scopeNote := "“适时”的更新周期与名录具体内容由外部规范核定；本模型只判断义务是否履行，不判断名录设备技术指标或行政处罚。"
     assumptions := ["义务主体为国务院工业和信息化主管部门会同条文所列有关部门。"]
     externalFacts := ["是否制定公布名录、是否适时更新。"] },
   catalogueDutyBreach⟩

theorem lowNoiseConstructionRules_iff (f : LowNoiseConstructionFacts)
    (g : CatalogueFacts) :
    (lowNoiseConstructionTrigger f = .established ↔
      f.inConcentratedArea = .established ∨ f.likelySeriousPollution = .established) ∧
    (lowNoisePriorityBreach f = .established ↔
      (f.inConcentratedArea = .established ∨ f.likelySeriousPollution = .established) ∧
      f.prioritizedLowNoiseCraftAndEquipment = .negated) ∧
    (catalogueDutyBreach g = .established ↔
      g.formulatedAndPublished = .negated ∨ g.timelyUpdated = .negated) := by
  simp [lowNoiseConstructionTrigger, lowNoisePriorityBreach, catalogueDutyBreach,
    catalogueCompliance, FactStatus.and_eq_established_iff, not_established_iff,
    or_established_iff, and_negated_iff]

-- 任一触发事由成立即触发；两触发均否定时优先义务未履行也不构成本款违反。
-- 名录制定公布与适时更新均须成立，任一确定否定即违反。
example :
    lowNoisePriorityBreach ⟨.negated, .negated, .negated⟩ = .negated ∧
    lowNoisePriorityBreach ⟨.negated, .established, .negated⟩ = .established ∧
    lowNoisePriorityBreach ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    lowNoisePriorityBreach ⟨.negated, .negated, .undetermined⟩ = .negated ∧
    catalogueDutyBreach ⟨.established, .negated⟩ = .established ∧
    catalogueDutyBreach ⟨.established, .established⟩ = .negated ∧
    catalogueDutyBreach ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 第574条：规划考虑、新建线路选线与民用机场选址

第1款要求各级人民政府及其有关部门编制国土空间规划和交通运输等相关规划时，综合考虑
公路、城市道路、铁路、城市轨道交通线路、水路、港口和民用机场及其起降航线对周围
声环境的影响。第2款要求新建公路、铁路线路选线设计尽量避让噪声敏感建筑物集中区域。
第3款要求新建民用机场选址与噪声敏感建筑物集中区域的距离符合标准要求。

三款分别对应规划编制、新建公路铁路选线和新建民用机场选址三种不同活动，不互相
替代；既有线路、改建扩建或非规划编制行为不落入相应条款的适用范围。 -/

@[legal_model] structure PlanningNoiseFacts where
  /-- 属于各级人民政府及其有关部门。 -/
  qualifiedPlanningBody : FactStatus
  /-- 编制国土空间规划。 -/
  preparingTerritorialSpatialPlan : FactStatus
  /-- 编制交通运输等相关规划。 -/
  preparingTransportOrRelatedPlan : FactStatus
  /-- 综合考虑所列交通设施及其起降航线对周围声环境的影响。 -/
  comprehensivelyConsidersListedImpacts : FactStatus
  /-- 新建公路、铁路线路。 -/
  newHighwayOrRailwayLine : FactStatus
  /-- 处于选线设计阶段。 -/
  routeSelectionDesignStage : FactStatus
  /-- 尽量避让噪声敏感建筑物集中区域。 -/
  avoidsConcentrationAreaAsFarAsPossible : FactStatus
  /-- 新建民用机场选址。 -/
  newCivilAirportSiting : FactStatus
  /-- 选址与噪声敏感建筑物集中区域的距离符合标准要求。 -/
  airportDistanceMeetsStandard : FactStatus

@[legal_model] structure PlanningSitingAssessment where
  /-- 规划编制未综合考虑所列噪声影响的违反状态。 -/
  planningConsiderationBreach : FactStatus
  /-- 新建公路、铁路线路选线未尽量避让的违反状态。 -/
  routeAvoidanceBreach : FactStatus
  /-- 新建民用机场选址距离不符合标准的违反状态。 -/
  airportSitingBreach : FactStatus

@[legal_model] def planningSitingAssessment (f : PlanningNoiseFacts) :
    PlanningSitingAssessment :=
  ⟨f.qualifiedPlanningBody.and
     ((f.preparingTerritorialSpatialPlan.or f.preparingTransportOrRelatedPlan).and
       f.comprehensivelyConsidersListedImpacts.not),
   f.newHighwayOrRailwayLine.and
     (f.routeSelectionDesignStage.and f.avoidsConcentrationAreaAsFarAsPossible.not),
   f.newCivilAirportSiting.and f.airportDistanceMeetsStandard.not⟩

@[legal_source] def art574p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 574, "1"⟩
  quotation := "各级人民政府及其有关部门编制国土空间规划和交通运输等相关规划，应当综合考虑公路、城市道路、铁路、城市轨道交通线路、水路、港口和民用机场及其起降航线对周围声环境的影响。"

@[legal_source] def art574p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 574, "2"⟩
  quotation := "新建公路、铁路线路选线设计，应当尽量避让噪声敏感建筑物集中区域。"

@[legal_source] def art574p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 574, "3"⟩
  quotation := "新建民用机场选址与噪声敏感建筑物集中区域的距离应当符合标准的要求。"

@[legal_model] def planningSitingModel :
    LegalModel (PlanningNoiseFacts → PlanningSitingAssessment) :=
  ⟨{ source := art574p1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art574p2, .relatedProvision, "第2款另设新建公路、铁路线路选线设计的避让义务。"⟩,
       ⟨art574p3, .relatedProvision, "第3款另设新建民用机场选址的距离标准义务。"⟩]
     conclusion := "规划编制主体在编制国土空间规划或者交通运输等相关规划时，须综合考虑所列交通设施及起降航线对周围声环境的影响；新建公路、铁路线路在选线设计阶段须尽量避让噪声敏感建筑物集中区域；新建民用机场选址距离须符合标准。三项义务分别以各自活动范围为要件。"
     scopeNote := "“综合考虑”“尽量避让”和机场距离标准由外部规范与规划文件核定，不发明距离或评价阈值；不判断规划审批、机场建设许可或行政处罚。既有线路、改建扩建不属于第2、3款“新建”范围。"
     assumptions := ["第1款的两类规划编制活动作为择一触发；第2、3款分别以新建及相应设计/选址活动为要件。"]
     externalFacts := ["规划主体资格、是否编制所列规划、是否综合考虑所列影响、是否新建公路铁路线路及处于选线设计、是否尽量避让、是否新建民用机场选址、距离是否符合标准。"] },
   planningSitingAssessment⟩

theorem planningAndSitingRules_iff (f : PlanningNoiseFacts) :
    ((planningSitingAssessment f).planningConsiderationBreach = .established ↔
      f.qualifiedPlanningBody = .established ∧
      (f.preparingTerritorialSpatialPlan = .established ∨
       f.preparingTransportOrRelatedPlan = .established) ∧
      f.comprehensivelyConsidersListedImpacts = .negated) ∧
    ((planningSitingAssessment f).routeAvoidanceBreach = .established ↔
      f.newHighwayOrRailwayLine = .established ∧
      f.routeSelectionDesignStage = .established ∧
      f.avoidsConcentrationAreaAsFarAsPossible = .negated) ∧
    ((planningSitingAssessment f).airportSitingBreach = .established ↔
      f.newCivilAirportSiting = .established ∧
      f.airportDistanceMeetsStandard = .negated) := by
  simp [planningSitingAssessment, FactStatus.and_eq_established_iff, not_established_iff,
    or_established_iff]

-- 非规划编制主体、未编制所列规划不触发第1款义务；未新建线路或机场不触发第2、3款。
-- 机场未新建时距离不符合标准不构成第3款违反；选线未进入设计阶段不触发第2款。
example :
    (planningSitingAssessment ⟨.negated, .established, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated⟩).planningConsiderationBreach =
        .negated ∧
    (planningSitingAssessment ⟨.established, .negated, .established, .negated,
      .negated, .negated, .negated, .negated, .negated⟩).planningConsiderationBreach =
        .established ∧
    (planningSitingAssessment ⟨.established, .negated, .negated, .negated,
      .established, .undetermined, .negated, .negated, .negated⟩).routeAvoidanceBreach =
        .undetermined ∧
    (planningSitingAssessment ⟨.established, .negated, .negated, .established,
      .negated, .established, .established, .negated, .negated⟩).routeAvoidanceBreach =
        .negated ∧
    (planningSitingAssessment ⟨.established, .negated, .negated, .established,
      .established, .established, .established, .negated, .negated⟩).airportSitingBreach =
        .negated ∧
    (planningSitingAssessment ⟨.established, .negated, .negated, .established,
      .negated, .established, .established, .established, .negated⟩).airportSitingBreach =
        .established := by
  decide

/-! ## 第576条：机动车消声器、喇叭、擅自改装驾驶、音响与维修保养

第1款规定机动车消声器和喇叭符合国家规定，并禁止驾驶拆除或者损坏消声器、加装
排气管等擅自改装的机动车以轰鸣、疾驶等方式造成噪声污染。第2款要求使用机动车音响
器材控制音量、防止噪声污染。第3款要求机动车加强维修和保养、保持性能良好、防止
噪声污染。

第1款第二句为行为禁止：须同时具备驾驶、擅自改装（明列情形与其他擅自改装）、以轰鸣
疾驶等方式造成噪声污染。仅有改装或仅有噪声而不满足该句结构，不据该句推出禁止；
第2、3款的“防止噪声污染”分别对应音响使用与车辆运行保养情境界定，不相互替代。 -/

@[legal_model] structure MotorVehicleNoiseFacts where
  /-- 属于机动车。 -/
  isMotorVehicle : FactStatus
  /-- 消声器符合国家规定。 -/
  silencerMeetsNationalRules : FactStatus
  /-- 喇叭符合国家规定。 -/
  hornMeetsNationalRules : FactStatus
  /-- 驾驶机动车。 -/
  drivesMotorVehicle : FactStatus
  /-- 存在拆除或者损坏消声器、加装排气管等明列擅自改装情形。 -/
  listedUnauthorizedModification : FactStatus
  /-- 存在其他擅自改装情形（“等擅自改装”开放部分）。 -/
  otherUnauthorizedModification : FactStatus
  /-- 以轰鸣、疾驶等方式造成噪声污染。 -/
  causesNoisePollutionByRoaringSpeedingOrOther : FactStatus
  /-- 使用机动车音响器材。 -/
  usesVehicleAudioEquipment : FactStatus
  /-- 控制音量。 -/
  controlsAudioVolume : FactStatus
  /-- 使用音响器材时防止噪声污染。 -/
  audioPreventsNoisePollution : FactStatus
  /-- 加强维修和保养。 -/
  maintainsAndServices : FactStatus
  /-- 保持性能良好。 -/
  keepsPerformanceGood : FactStatus
  /-- 机动车运行中防止噪声污染。 -/
  operationPreventsNoisePollution : FactStatus

@[legal_model] def unauthorizedVehicleModification (f : MotorVehicleNoiseFacts) : FactStatus :=
  f.listedUnauthorizedModification.or f.otherUnauthorizedModification

@[legal_model] structure MotorVehicleAssessment where
  /-- 消声器、喇叭不符合国家规定的违反状态。 -/
  equipmentBreach : FactStatus
  /-- 第2款禁止驾驶行为的违反状态。 -/
  prohibitedDriving : FactStatus
  /-- 使用音响器材未控制音量或未防止噪声污染的违反状态。 -/
  audioBreach : FactStatus
  /-- 机动车维修保养义务的违反状态。 -/
  maintenanceBreach : FactStatus

@[legal_model] def motorVehicleAssessment (f : MotorVehicleNoiseFacts) :
    MotorVehicleAssessment :=
  let equipmentCompliance := f.silencerMeetsNationalRules.and f.hornMeetsNationalRules
  let audioCompliance := f.controlsAudioVolume.and f.audioPreventsNoisePollution
  let maintenanceCompliance := f.maintainsAndServices.and
    (f.keepsPerformanceGood.and f.operationPreventsNoisePollution)
  ⟨f.isMotorVehicle.and equipmentCompliance.not,
   f.drivesMotorVehicle.and
     ((unauthorizedVehicleModification f).and f.causesNoisePollutionByRoaringSpeedingOrOther),
   f.usesVehicleAudioEquipment.and audioCompliance.not,
   f.isMotorVehicle.and maintenanceCompliance.not⟩

@[legal_source] def art576p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 576, "1"⟩
  quotation := "机动车的消声器和喇叭应当符合国家规定。禁止驾驶拆除或者损坏消声器、加装排气管等擅自改装的机动车以轰鸣、疾驶等方式造成噪声污染。"

@[legal_source] def art576p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 576, "2"⟩
  quotation := "使用机动车音响器材，应当控制音量，防止噪声污染。"

@[legal_source] def art576p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 576, "3"⟩
  quotation := "机动车应当加强维修和保养，保持性能良好，防止噪声污染。"

@[legal_model] def motorVehicleNoiseModel :
    LegalModel (MotorVehicleNoiseFacts → MotorVehicleAssessment) :=
  ⟨{ source := art576p1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art576p2, .relatedProvision, "第2款另设机动车音响器材使用义务。"⟩,
       ⟨art576p3, .relatedProvision, "第3款另设机动车维修保养义务。"⟩]
     conclusion := "机动车消声器与喇叭须均符合国家规定；禁止驾驶擅自改装的机动车以轰鸣、疾驶等方式造成噪声污染，该禁止要求驾驶、擅自改装与噪声污染方式结果同时成立；使用机动车音响器材须控制音量并防止噪声污染；机动车须加强维修保养、保持性能良好并防止运行噪声污染。四项规则分别核验。"
     scopeNote := "国家规定、噪声污染、擅自改装与轰鸣疾驶方式均由外部规范与事实核定，其中“噪声污染”按第547条定义核定但不以情节严重为要件；未将第1款第二句扩大为“仅驾驶改装车即禁止”，也不将第2款音响义务与第3款保养义务合并。"
     assumptions := ["明列改装情形与其他擅自改装分别核定，以保留“等擅自改装”的开放范围。",
       "“以轰鸣、疾驶等方式造成噪声污染”作为行为方式与结果合取核定。"]
     externalFacts := ["是否机动车、消声器与喇叭是否符合国家规定、是否驾驶、是否存在明列或其他擅自改装、是否以轰鸣疾驶等方式造成噪声污染、是否使用音响器材及控制音量与防止污染、是否维修保养、保持性能并防止运行噪声污染。"] },
   motorVehicleAssessment⟩

theorem motorVehicleNoiseRules_iff (f : MotorVehicleNoiseFacts) :
    ((motorVehicleAssessment f).equipmentBreach = .established ↔
      f.isMotorVehicle = .established ∧
      (f.silencerMeetsNationalRules = .negated ∨ f.hornMeetsNationalRules = .negated)) ∧
    ((motorVehicleAssessment f).prohibitedDriving = .established ↔
      f.drivesMotorVehicle = .established ∧
      (f.listedUnauthorizedModification = .established ∨
       f.otherUnauthorizedModification = .established) ∧
      f.causesNoisePollutionByRoaringSpeedingOrOther = .established) ∧
    ((motorVehicleAssessment f).audioBreach = .established ↔
      f.usesVehicleAudioEquipment = .established ∧
      (f.controlsAudioVolume = .negated ∨ f.audioPreventsNoisePollution = .negated)) ∧
    ((motorVehicleAssessment f).maintenanceBreach = .established ↔
      f.isMotorVehicle = .established ∧
      (f.maintainsAndServices = .negated ∨ f.keepsPerformanceGood = .negated ∨
       f.operationPreventsNoisePollution = .negated)) := by
  simp [motorVehicleAssessment, unauthorizedVehicleModification,
    FactStatus.and_eq_established_iff, not_established_iff, and_negated_iff,
    or_established_iff]

-- 消声器或喇叭任一不符合且属于机动车即违反；非机动车不触发。
-- 驾驶擅自改装机动车须同时存在改装与造成噪声污染的方式结果；仅有改装或轰鸣不构成。
example :
    (motorVehicleAssessment ⟨.established, .negated, .established, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated⟩).equipmentBreach = .established ∧
    (motorVehicleAssessment ⟨.negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated⟩).equipmentBreach = .negated ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .established,
      .established, .negated, .established, .negated, .negated, .negated, .negated, .negated,
      .negated⟩).prohibitedDriving = .established ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .established,
      .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated⟩).prohibitedDriving = .negated ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .established,
      .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated,
      .negated⟩).prohibitedDriving = .negated ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .negated,
      .negated, .negated, .negated, .established, .established, .negated, .negated, .negated,
      .negated⟩).audioBreach = .established ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .negated,
      .negated, .negated, .negated, .established, .undetermined, .established, .negated, .negated,
      .negated⟩).audioBreach = .undetermined ∧
    (motorVehicleAssessment ⟨.established, .established, .established, .negated,
      .negated, .negated, .negated, .negated, .established, .established, .established, .negated,
      .negated⟩).maintenanceBreach = .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.NoisePollutionSupp
