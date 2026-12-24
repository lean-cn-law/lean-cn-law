import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国土地管理法》国土空间规划、年度计划与耕地保护锚点

2019-08-26 修正，修改决定自 2020-01-01 施行，现行有效（全国骨架 `cn_07_006`）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
条文以全国人大法律法规数据库公布的现行文本为唯一依据（核对日期 2026-12-15）；第17条列举项未在本专题展开，不建模。

本模块依次核对第4、16、18、20、21、22、23、24、25、28、30、32、33、34、35、62、63条中
与国土空间规划、土地利用总体规划、土地利用年度计划、建设用地总量控制、永久基本农田和耕地保护
直接相关的规则。
“合理”“实际状况”“采取措施”“尽量”等开放概念保留为外部核定事实，不自行设定阈值。
数额比较只用精确自然数。

核心待法学复核线索：第18条第2款规定已经编制国土空间规划的，不再编制土地利用总体规划和城乡规划；
第23条第2款仍把年度计划编制依据之一固定为土地利用总体规划，第32条第1款仍要求省级政府严格执行
土地利用总体规划和年度计划，第63条第1款仍以土地利用总体规划、城乡规划确定经营性用途。
对已编制国土空间规划、不再编制土规且无有效旧土规的地区，这些条款的参照对象可能落空。
本模块并列四种候选解释并证明同案分歧；全部候选为 `unverified`，不进入现行规则集，
不认定 `legislativeDefect`。全部定理标注防误报、不作为缺陷入库、待法学复核。
-/

namespace CnLaw.Semantics.LandManagement
open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第4条：土地用途管制与按总体规划用途使用土地 -/

@[legal_source] def art4p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 4, "2"⟩
  quotation := "国家编制土地利用总体规划，规定土地用途，将土地分为农用地、建设用地和未利用地。严格限制农用地转为建设用地，控制建设用地总量，对耕地实行特殊保护。"

@[legal_source] def art4p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 4, "4"⟩
  quotation := "使用土地的单位和个人必须严格按照土地利用总体规划确定的用途使用土地。"

@[legal_model] structure LandUseFacts where
  userSubject : FactStatus
  usedPerMasterPlan : FactStatus

@[legal_model] def landUseBreach (f : LandUseFacts) : FactStatus :=
  f.userSubject.and f.usedPerMasterPlan.not

@[legal_model] def landUseModel : LegalModel (LandUseFacts → FactStatus) :=
  ⟨{ source := art4p4
     supporting := [⟨art4p2, .relatedProvision, "同条第二款要求按土地利用总体规划规定用途并对耕地特殊保护。"⟩]
     methods := [.literal, .systematic]
     conclusion := "使用土地的单位或个人未按土地利用总体规划确定的用途使用土地时，构成违反本款。"
     scopeNote := "仅查本款使用义务的触发，不判断用地审批效力或处罚。"
     externalFacts := ["使用主体身份及其是否按总体规划确定用途使用土地。"] }, landUseBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。主体成立且按总体规划用途使用被否定时触发。 -/
theorem landUseBreach_iff (f : LandUseFacts) :
    landUseModel.expected f = .established ↔
      f.userSubject = .established ∧ f.usedPerMasterPlan = .negated := by
  change landUseBreach f = .established ↔ _
  unfold landUseBreach
  cases f.userSubject <;> cases f.usedPerMasterPlan <;> decide

/-! ## 第16条：上下级土地利用总体规划的控制指标 -/

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 16, "1"⟩
  quotation := "下级土地利用总体规划应当依据上一级土地利用总体规划编制。"

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 16, "2"⟩
  quotation := "地方各级人民政府编制的土地利用总体规划中的建设用地总量不得超过上一级土地利用总体规划确定的控制指标，耕地保有量不得低于上一级土地利用总体规划确定的控制指标。"

@[legal_source] def art16p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 16, "3"⟩
  quotation := "省、自治区、直辖市人民政府编制的土地利用总体规划，应当确保本行政区域内耕地总量不减少。"

@[legal_model] structure MasterPlanHierarchy where
  constructionTotal : Nat
  upperConstructionControl : Nat
  farmlandRetention : Nat
  upperFarmlandControl : Nat

/-- 上级控制指标为本级上限或下限。建设用地总量不得超过上限，耕地保有量不得低于下限。 -/
@[legal_model] def hierarchyCompliant (h : MasterPlanHierarchy) : FactStatus :=
  FactStatus.ofBool
    (decide (h.constructionTotal ≤ h.upperConstructionControl ∧
      h.upperFarmlandControl ≤ h.farmlandRetention))

@[legal_model] def hierarchyModel : LegalModel (MasterPlanHierarchy → FactStatus) :=
  ⟨{ source := art16p2
     supporting := [⟨art16p1, .relatedProvision, "下级规划依据上一级规划编制。"⟩,
                    ⟨art16p3, .relatedProvision, "省级规划另须确保本行政区域内耕地总量不减少。"⟩]
     methods := [.literal]
     conclusion := "建设用地总量受上一级控制指标上限约束，耕地保有量受上一级控制指标下限约束，两端均含边界。"
     scopeNote := "仅比较同一统计口径的数值指标，不判断指标如何形成、土地调查数据或省级总量基准。"
     assumptions := ["两项数量采用同一面积单位的精确自然数，控制指标非空。"]
     externalFacts := ["本级规划建设用地总量、本级耕地保有量及上一级规划控制指标。"] }, hierarchyCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。两端边界均包含相等。 -/
theorem hierarchyCompliant_iff (h : MasterPlanHierarchy) :
    hierarchyModel.expected h = .established ↔
      h.constructionTotal ≤ h.upperConstructionControl ∧
        h.upperFarmlandControl ≤ h.farmlandRetention := by
  change hierarchyCompliant h = .established ↔ _
  by_cases hle : h.constructionTotal ≤ h.upperConstructionControl ∧
      h.upperFarmlandControl ≤ h.farmlandRetention
  · simp [hierarchyCompliant, FactStatus.ofBool, hle]
  · simp [hierarchyCompliant, FactStatus.ofBool, hle]

theorem hierarchyBoundary :
    hierarchyCompliant ⟨10, 10, 10, 10⟩ = .established ∧
    hierarchyCompliant ⟨11, 10, 10, 10⟩ = .negated ∧
    hierarchyCompliant ⟨10, 10, 9, 10⟩ = .negated := by decide

@[legal_model] structure FarmlandBaseline where
  currentTotal : Nat
  priorTotal : Nat

@[legal_model] def provinceTotalMaintained (b : FarmlandBaseline) : FactStatus :=
  FactStatus.ofBool (decide (b.priorTotal ≤ b.currentTotal))

@[legal_model] def provinceBaselineModel : LegalModel (FarmlandBaseline → FactStatus) :=
  ⟨{ source := art16p3, methods := [.literal]
     conclusion := "省级规划须使本行政区域内耕地总量不低于基期总量；相等也视为不减少。"
     scopeNote := "仅比较总量，不替代第32条对质量不降低的执行规则。"
     assumptions := ["基期总量由外部核定，用同一单位的精确自然数表示。"]
     externalFacts := ["本行政区域内基期耕地总量和规划期耕地总量。"] }, provinceTotalMaintained⟩

/-- 防误报；不作为缺陷入库；待法学复核。总量不低于基期即满足不减少。 -/
theorem provinceTotalMaintained_iff (b : FarmlandBaseline) :
    provinceTotalMaintained b = .established ↔ b.priorTotal ≤ b.currentTotal := by
  by_cases hle : b.priorTotal ≤ b.currentTotal
  · simp [provinceTotalMaintained, FactStatus.ofBool, hle]
  · simp [provinceTotalMaintained, FactStatus.ofBool, hle]

/-! ## 第18条：国土空间规划体系与停止编制原两类规划 -/

@[legal_source] def art18p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 18, "1"⟩
  quotation := "国家建立国土空间规划体系。编制国土空间规划应当坚持生态优先，绿色、可持续发展，科学有序统筹安排生态、农业、城镇等功能空间，优化国土空间结构和布局，提升国土空间开发、保护的质量和效率。"

@[legal_source] def art18p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 18, "2"⟩
  quotation := "经依法批准的国土空间规划是各类开发、保护、建设活动的基本依据。已经编制国土空间规划的，不再编制土地利用总体规划和城乡规划。"

@[legal_model] structure SpatialPlanningFacts where
  systemEstablished : FactStatus
  ecologicalPriority : FactStatus
  greenSustainable : FactStatus
  functionalSpacesCoordinated : FactStatus
  structureOptimized : FactStatus
  qualityEfficiencyRaised : FactStatus
  spatialPlanCompiled : FactStatus

@[legal_model] structure SpatialPlanningOutcome where
  systemEstablished : FactStatus
  compilationRequirementsMet : FactStatus
  landUsePlanningCessation : FactStatus
  urbanRuralPlanningCessation : FactStatus

/-- 编制要求作为开放标准的外部事实；停止编制义务只以已经编制国土空间规划为条件。 -/
@[legal_model] def spatialPlanningRegime (f : SpatialPlanningFacts) : SpatialPlanningOutcome :=
  { systemEstablished := f.systemEstablished
    compilationRequirementsMet := FactStatus.all
      [f.ecologicalPriority, f.greenSustainable, f.functionalSpacesCoordinated,
       f.structureOptimized, f.qualityEfficiencyRaised]
    landUsePlanningCessation := f.spatialPlanCompiled
    urbanRuralPlanningCessation := f.spatialPlanCompiled }

@[legal_model] def spatialPlanningModel :
    LegalModel (SpatialPlanningFacts → SpatialPlanningOutcome) :=
  ⟨{ source := art18p2
     supporting := [⟨art18p1, .relatedProvision, "国土空间规划体系与编制要求；开放标准留待外部核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "经依法批准的国土空间规划是各类开发、保护、建设活动的基本依据；已经编制国土空间规划是停止编制土地利用总体规划和城乡规划的共同事实条件，另由 approvedSpatialPlanBasisModel 核对基本依据规则。"
     scopeNote := "不判断未编制国土空间规划时旧的编制义务如何继续，也不推导规划审批权限或过渡规则。"
     externalFacts := ["体系建立事实、生态优先等编制要求各要素是否满足、是否已经编制国土空间规划。"] },
   spatialPlanningRegime⟩

/-- 防误报；不作为缺陷入库；待法学复核。两项停止编制以同一已编制事实为条件。 -/
theorem spatialPlanningCessation_iff (f : SpatialPlanningFacts) :
    ((spatialPlanningModel.expected f).landUsePlanningCessation = .established ↔
      f.spatialPlanCompiled = .established) ∧
    ((spatialPlanningModel.expected f).urbanRuralPlanningCessation = .established ↔
      f.spatialPlanCompiled = .established) := by
  simp [spatialPlanningModel, spatialPlanningRegime]

/-- 防误报；不作为缺陷入库；待法学复核。编制要求五项须全部满足。 -/
theorem spatialPlanningRequirements_iff (f : SpatialPlanningFacts) :
    (spatialPlanningModel.expected f).compilationRequirementsMet = .established ↔
      f.ecologicalPriority = .established ∧ f.greenSustainable = .established ∧
      f.functionalSpacesCoordinated = .established ∧ f.structureOptimized = .established ∧
      f.qualityEfficiencyRaised = .established := by
  simp [spatialPlanningModel, spatialPlanningRegime, FactStatus.all,
    FactStatus.and_eq_established_iff]

theorem spatialPlanningUnknown (f : SpatialPlanningFacts)
    (h : f.spatialPlanCompiled = .undetermined) :
    (spatialPlanningModel.expected f).landUsePlanningCessation = .undetermined ∧
    (spatialPlanningModel.expected f).urbanRuralPlanningCessation = .undetermined := by
  simp [spatialPlanningModel, spatialPlanningRegime, h]

@[legal_model] structure ApprovedSpatialPlanBasis where
  /-- 国土空间规划已经依法批准。 -/
  lawfullyApproved : FactStatus
  /-- 各类开发、保护、建设活动以该规划为基本依据分别核实。 -/
  developmentUsesPlan : FactStatus
  protectionUsesPlan : FactStatus
  constructionUsesPlan : FactStatus

/-- 经依法批准的国土空间规划是开发、保护、建设活动的基本依据；未获依法批准时不由此条直接约束。 -/
@[legal_model] def approvedSpatialPlanBasisMet (f : ApprovedSpatialPlanBasis) : FactStatus :=
  f.lawfullyApproved.not.or (FactStatus.all
    [f.developmentUsesPlan, f.protectionUsesPlan, f.constructionUsesPlan])

@[legal_model] def approvedSpatialPlanBasisModel :
    LegalModel (ApprovedSpatialPlanBasis → FactStatus) :=
  ⟨{ source := art18p2
     supporting := [⟨art18p1, .relatedProvision, "国土空间规划体系及编制要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "经依法批准的国土空间规划是各类开发、保护、建设活动的基本依据；规划获依法批准时，开发、保护、建设活动均须以该规划为基本依据。"
     scopeNote := "仅核对依法批准状态与三类活动以经依法批准的国土空间规划为基本依据，不判断批准权限、具体活动审批或“基本依据”的解释强度。"
     externalFacts := ["国土空间规划是否依法批准，开发、保护、建设三类活动是否以该规划为基本依据。"] },
   approvedSpatialPlanBasisMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。依法批准时三类活动均须以规划为基本依据；未依法批准则不由此条直接约束。 -/
theorem approvedSpatialPlanBasisMet_iff (f : ApprovedSpatialPlanBasis) :
    approvedSpatialPlanBasisMet f = .established ↔
      f.lawfullyApproved = .negated ∨
        (f.developmentUsesPlan = .established ∧
          f.protectionUsesPlan = .established ∧
          f.constructionUsesPlan = .established) := by
  unfold approvedSpatialPlanBasisMet
  rw [or_est_iff, not_est_iff, FactStatus.all_eq_established_iff]
  simp [List.mem_cons]

/-! ## 第20条：土地利用总体规划分级审批与批准后严格执行 -/

@[legal_source] def art20p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 20, "3"⟩
  quotation := "省、自治区人民政府所在地的市、人口在一百万以上的城市以及国务院指定的城市的土地利用总体规划，经省、自治区人民政府审查同意后，报国务院批准。"

@[legal_source] def art20p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 20, "5"⟩
  quotation := "土地利用总体规划一经批准，必须严格执行。"

@[legal_model] structure CityPlanInput where
  population : Nat
  provincialCapital : Bool
  stateCouncilDesignated : Bool

/-- 第三款三类城市：省会/自治区首府市、人口一百万以上、国务院指定，人口门槛含一百万。 -/
@[legal_model] def cityPlanToStateCouncil (i : CityPlanInput) : Bool :=
  i.provincialCapital || i.stateCouncilDesignated || 1_000_000 ≤ i.population

@[legal_model] def cityPlanApprovalModel : LegalModel (CityPlanInput → Bool) :=
  ⟨{ source := art20p3, methods := [.literal, .systematic]
     conclusion := "三类城市并列，满足任一即须经省级审查同意后报国务院批准；人口一百万的边界包含本数。"
     scopeNote := "只判断第三款是否落入报国务院批准的城市范围，不判断审查同意或批准是否实际取得。"
     externalFacts := ["城市人口、是否省级政府所在地城市、是否国务院指定城市。"] },
   cityPlanToStateCouncil⟩

/-- 防误报；不作为缺陷入库；待法学复核。三类城市为并集，人口门槛含一百万。 -/
theorem cityPlanToStateCouncil_iff (i : CityPlanInput) :
    cityPlanToStateCouncil i = true ↔
      i.provincialCapital = true ∨ i.stateCouncilDesignated = true ∨
        1_000_000 ≤ i.population := by
  simp [cityPlanToStateCouncil, or_assoc]

theorem cityPlanPopulationBoundary :
    cityPlanToStateCouncil ⟨1_000_000, false, false⟩ = true ∧
    cityPlanToStateCouncil ⟨999_999, false, false⟩ = false ∧
    cityPlanToStateCouncil ⟨999_999, true, false⟩ = true := by decide

@[legal_model] structure ApprovedPlanExecution where
  approved : FactStatus
  strictlyExecuted : FactStatus

@[legal_model] def executionBreach (f : ApprovedPlanExecution) : FactStatus :=
  f.approved.and f.strictlyExecuted.not

@[legal_model] def masterPlanExecutionModel :
    LegalModel (ApprovedPlanExecution → FactStatus) :=
  ⟨{ source := art20p5, methods := [.literal]
     conclusion := "规划一经批准即产生严格执行要求，未严格执行且已批准时触发违反。"
     scopeNote := "不判断批准是否合法、由何机关作出或规划内容如何解释。"
     externalFacts := ["规划是否已经批准及是否严格执行。"] }, executionBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。已批准而未严格执行时触发。 -/
theorem executionBreach_iff (f : ApprovedPlanExecution) :
    executionBreach f = .established ↔
      f.approved = .established ∧ f.strictlyExecuted = .negated := by
  unfold executionBreach
  cases f.approved <;> cases f.strictlyExecuted <;> decide

/-! ## 第21、22条：其他规划与土地利用总体规划衔接 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 21, "1"⟩
  quotation := "城市建设用地规模应当符合国家规定的标准，充分利用现有建设用地，不占或者尽量少占农用地。"

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 21, "2"⟩
  quotation := "城市总体规划、村庄和集镇规划，应当与土地利用总体规划相衔接，城市总体规划、村庄和集镇规划中建设用地规模不得超过土地利用总体规划确定的城市和村庄、集镇建设用地规模。"

@[legal_model] structure UrbanRuralPlanLimits where
  aligned : FactStatus
  cityPlanLand : Nat
  cityMasterLimit : Nat
  villagePlanLand : Nat
  villageMasterLimit : Nat

@[legal_model] def limitsRespected (f : UrbanRuralPlanLimits) : FactStatus :=
  f.aligned.and
    (FactStatus.ofBool
      (decide (f.cityPlanLand ≤ f.cityMasterLimit ∧
        f.villagePlanLand ≤ f.villageMasterLimit)))

@[legal_model] def urbanRuralPlanModel :
    LegalModel (UrbanRuralPlanLimits → FactStatus) :=
  ⟨{ source := art21p2
     supporting := [⟨art21p1, .relatedProvision, "城市建设用地另有国家标准及少占农用地要求。"⟩]
     methods := [.literal]
     conclusion := "城市总体规划、村庄和集镇规划须与土地利用总体规划衔接，两类规划建设用地规模均不得超过总体规划确定的对应规模。"
     scopeNote := "仅比较规划文件中建设用地规模并核查衔接状态，不判断具体建设项目用地或国家标准内容。"
     assumptions := ["两类建设用地规模用同一面积单位的精确自然数表示。"]
     externalFacts := ["规划是否衔接、各规划建设用地规模及总体规划确定的对应规模。"] },
   limitsRespected⟩

/-- 防误报；不作为缺陷入库；待法学复核。衔接与两项上限须同时满足。 -/
theorem limitsRespected_iff (f : UrbanRuralPlanLimits) :
    limitsRespected f = .established ↔
      f.aligned = .established ∧ f.cityPlanLand ≤ f.cityMasterLimit ∧
        f.villagePlanLand ≤ f.villageMasterLimit := by
  unfold limitsRespected
  rw [FactStatus.and_eq_established_iff]
  by_cases h : f.cityPlanLand ≤ f.cityMasterLimit ∧ f.villagePlanLand ≤ f.villageMasterLimit
  · simp [FactStatus.ofBool, h]
  · simp [FactStatus.ofBool, h]

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 22, "1"⟩
  quotation := "江河、湖泊综合治理和开发利用规划，应当与土地利用总体规划相衔接。在江河、湖泊、水库的管理和保护范围以及蓄洪滞洪区内，土地利用应当符合江河、湖泊综合治理和开发利用规划，符合河道、湖泊行洪、蓄洪和输水的要求。"

@[legal_model] structure WaterPlanFacts where
  planAligned : FactStatus
  landUseCompliesWaterPlan : FactStatus
  meetsFloodRequirements : FactStatus

@[legal_model] def waterPlanConforms (f : WaterPlanFacts) : FactStatus :=
  FactStatus.all [f.planAligned, f.landUseCompliesWaterPlan, f.meetsFloodRequirements]

@[legal_model] def waterPlanModel : LegalModel (WaterPlanFacts → FactStatus) :=
  ⟨{ source := art22p1, methods := [.literal]
     conclusion := "江河、湖泊综合治理和开发利用规划须与土地利用总体规划衔接；管理保护范围和蓄洪滞洪区内土地利用另须符合该规划及行洪、蓄洪、输水要求。"
     scopeNote := "仅查三要件是否同时成立，不判断具体水利规划内容或范围边界。"
     externalFacts := ["规划衔接、区域内土地利用符合江河湖泊规划、符合行洪蓄洪输水要求。"] },
   waterPlanConforms⟩

/-- 防误报；不作为缺陷入库；待法学复核。三要件须同时成立。 -/
theorem waterPlanConforms_iff (f : WaterPlanFacts) :
    waterPlanConforms f = .established ↔
      f.planAligned = .established ∧ f.landUseCompliesWaterPlan = .established ∧
        f.meetsFloodRequirements = .established := by
  simp [waterPlanConforms, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第23条：土地利用年度计划的管理、依据、内容、程序与执行 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 23, "1"⟩
  quotation := "各级人民政府应当加强土地利用计划管理，实行建设用地总量控制。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 23, "2"⟩
  quotation := "土地利用年度计划，根据国民经济和社会发展计划、国家产业政策、土地利用总体规划以及建设用地和土地利用的实际状况编制。土地利用年度计划应当对本法第六十三条规定的集体经营性建设用地作出合理安排。土地利用年度计划的编制审批程序与土地利用总体规划的编制审批程序相同，一经审批下达，必须严格执行。"

@[legal_model] structure PlanManagementFacts where
  managementStrengthened : FactStatus
  constructionTotalControlled : FactStatus

@[legal_model] def managementCompliant (f : PlanManagementFacts) : FactStatus :=
  f.managementStrengthened.and f.constructionTotalControlled

@[legal_model] def planManagementModel :
    LegalModel (PlanManagementFacts → FactStatus) :=
  ⟨{ source := art23p1, methods := [.literal]
     conclusion := "各级政府须同时加强土地利用计划管理并实行建设用地总量控制。"
     scopeNote := "不判断“加强”的具体措施及总量控制指标数值。"
     externalFacts := ["土地利用计划管理是否加强、建设用地总量是否受控。"] },
   managementCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。两项管理要求须同时成立。 -/
theorem managementCompliant_iff (f : PlanManagementFacts) :
    managementCompliant f = .established ↔
      f.managementStrengthened = .established ∧
        f.constructionTotalControlled = .established := by
  simp [managementCompliant, FactStatus.and_eq_established_iff]

@[legal_model] structure AnnualPlanBasis where
  nationalEconomicSocialPlan : FactStatus
  nationalIndustrialPolicy : FactStatus
  landUseMasterPlan : FactStatus
  actualConditions : FactStatus

@[legal_model] def annualPlanBases (f : AnnualPlanBasis) : FactStatus :=
  FactStatus.all
    [f.nationalEconomicSocialPlan, f.nationalIndustrialPolicy,
     f.landUseMasterPlan, f.actualConditions]

@[legal_model] def annualPlanBasisModel : LegalModel (AnnualPlanBasis → FactStatus) :=
  ⟨{ source := art23p2, methods := [.literal, .systematic]
     conclusion := "年度计划须根据国民经济和社会发展计划、国家产业政策、土地利用总体规划以及建设用地和土地利用的实际状况编制；四项均为法定依据。"
     scopeNote := "按原文保留土地利用总体规划作为四项之一，不以国土空间规划替换；开放的实际状况由外部核定。"
     externalFacts := ["四项编制依据是否分别成立，含是否存在有效的土地利用总体规划。"] },
   annualPlanBases⟩

/-- 防误报；不作为缺陷入库；待法学复核。四项编制依据须全部成立。 -/
theorem annualPlanBases_iff (f : AnnualPlanBasis) :
    annualPlanBases f = .established ↔
      f.nationalEconomicSocialPlan = .established ∧
      f.nationalIndustrialPolicy = .established ∧
      f.landUseMasterPlan = .established ∧ f.actualConditions = .established := by
  simp [annualPlanBases, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。其余依据即使成立，缺土规依据时年度计划依据不能通过。 -/
theorem annualPlanBases_blocked (a b c : FactStatus) :
    annualPlanBases ⟨a, b, .negated, c⟩ = .negated := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_model] structure AnnualPlanDuties where
  collectiveOperatingLandArranged : FactStatus
  procedureSameAsMasterPlan : FactStatus
  approvedAndIssued : FactStatus
  strictlyExecuted : FactStatus

@[legal_source] def art63p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 63, "1"⟩
  quotation := "土地利用总体规划、城乡规划确定为工业、商业等经营性用途，并经依法登记的集体经营性建设用地，土地所有权人可以通过出让、出租等方式交由单位或者个人使用，并应当签订书面合同，载明土地界址、面积、动工期限、使用期限、土地用途、规划条件和双方其他权利义务。"

@[legal_model] def contentAndProcedureMet (f : AnnualPlanDuties) : FactStatus :=
  f.collectiveOperatingLandArranged.and f.procedureSameAsMasterPlan

@[legal_model] def annualPlanStrictExecutionBreach (f : AnnualPlanDuties) : FactStatus :=
  f.approvedAndIssued.and f.strictlyExecuted.not

@[legal_model] def annualPlanDutyStatus (f : AnnualPlanDuties) : FactStatus × FactStatus :=
  (contentAndProcedureMet f, annualPlanStrictExecutionBreach f)

@[legal_model] def annualPlanDutiesModel :
    LegalModel (AnnualPlanDuties → FactStatus × FactStatus) :=
  ⟨{ source := art23p2
     supporting := [⟨art63p1, .relatedProvision, "第六十三条集体经营性建设用地的规划与登记前提。"⟩]
     methods := [.literal]
     conclusion := "年度计划须合理安排第六十三条集体经营性建设用地，编制审批程序与土规相同；经审批下达后必须严格执行。"
     scopeNote := "“合理安排”保留为外部事实；不判断审批机关实际是否同一、是否已审批下达或实际执行程度。"
     externalFacts := ["集体经营性建设用地是否合理安排、程序是否与土规相同、是否审批下达及是否严格执行。"] },
   annualPlanDutyStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。内容与程序并列，批准下达后未严格执行另触发。 -/
theorem annualPlanDuties_spec (f : AnnualPlanDuties) :
    ((annualPlanDutyStatus f).1 = .established ↔
      f.collectiveOperatingLandArranged = .established ∧
        f.procedureSameAsMasterPlan = .established) ∧
    ((annualPlanDutyStatus f).2 = .established ↔
      f.approvedAndIssued = .established ∧ f.strictlyExecuted = .negated) := by
  have h1 : (annualPlanDutyStatus f).1 = .established ↔
      f.collectiveOperatingLandArranged = .established ∧
        f.procedureSameAsMasterPlan = .established := by
    simp [annualPlanDutyStatus, contentAndProcedureMet, FactStatus.and_eq_established_iff]
  have h2 : (annualPlanDutyStatus f).2 = .established ↔
      f.approvedAndIssued = .established ∧ f.strictlyExecuted = .negated := by
    change annualPlanStrictExecutionBreach f = .established ↔ _
    unfold annualPlanStrictExecutionBreach
    cases f.approvedAndIssued <;> cases f.strictlyExecuted <;> decide
  exact ⟨h1, h2⟩

/-! ## 第24、25条：年度计划报告与规划修改 -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 24, "1"⟩
  quotation := "省、自治区、直辖市人民政府应当将土地利用年度计划的执行情况列为国民经济和社会发展计划执行情况的内容，向同级人民代表大会报告。"

@[legal_model] structure AnnualPlanReport where
  includedInSocioEconomicReport : FactStatus
  reportedToPeopleCongress : FactStatus

@[legal_model] def reportCompliant (f : AnnualPlanReport) : FactStatus :=
  f.includedInSocioEconomicReport.and f.reportedToPeopleCongress

@[legal_model] def annualPlanReportModel : LegalModel (AnnualPlanReport → FactStatus) :=
  ⟨{ source := art24p1, methods := [.literal]
     conclusion := "省级政府须将年度计划执行情况纳入国民经济和社会发展计划执行情况内容，并向同级人民代表大会报告。"
     scopeNote := "不判断报告次数、时点或内容完整性。"
     externalFacts := ["是否纳入计划执行情况内容、是否向同级人民代表大会报告。"] },
   reportCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。纳入内容与报告两项须同时成立。 -/
theorem reportCompliant_iff (f : AnnualPlanReport) :
    reportCompliant f = .established ↔
      f.includedInSocioEconomicReport = .established ∧
        f.reportedToPeopleCongress = .established := by
  simp [reportCompliant, FactStatus.and_eq_established_iff]

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 25, "1"⟩
  quotation := "经批准的土地利用总体规划的修改，须经原批准机关批准；未经批准，不得改变土地利用总体规划确定的土地用途。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 25, "2"⟩
  quotation := "经国务院批准的大型能源、交通、水利等基础设施建设用地，需要改变土地利用总体规划的，根据国务院的批准文件修改土地利用总体规划。"

@[legal_source] def art25p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 25, "3"⟩
  quotation := "经省、自治区、直辖市人民政府批准的能源、交通、水利等基础设施建设用地，需要改变土地利用总体规划的，属于省级人民政府土地利用总体规划批准权限内的，根据省级人民政府的批准文件修改土地利用总体规划。"

@[legal_model] structure UseChangeFacts where
  changesPlanDeterminedUse : FactStatus
  originalApproverApproved : FactStatus

@[legal_model] def unauthorizedUseChange (f : UseChangeFacts) : FactStatus :=
  f.changesPlanDeterminedUse.and f.originalApproverApproved.not

@[legal_model] def useChangeModel : LegalModel (UseChangeFacts → FactStatus) :=
  ⟨{ source := art25p1, methods := [.literal]
     conclusion := "改变总体规划确定的土地用途须经批准；未经批准而改变时触发违反。"
     scopeNote := "仅查第1款一般修改与用途变更限制，不判断规划修改是否已实际发生或批准文件效力。"
     externalFacts := ["是否改变总体规划确定的土地用途、是否经原批准机关批准。"] },
   unauthorizedUseChange⟩

/-- 防误报；不作为缺陷入库；待法学复核。改变用途且未获批准时触发。 -/
theorem unauthorizedUseChange_iff (f : UseChangeFacts) :
    unauthorizedUseChange f = .established ↔
      f.changesPlanDeterminedUse = .established ∧
        f.originalApproverApproved = .negated := by
  unfold unauthorizedUseChange
  cases f.changesPlanDeterminedUse <;> cases f.originalApproverApproved <;> decide

@[legal_model] structure InfrastructureModification where
  changesMasterPlan : FactStatus
  stateCouncilApproved : FactStatus
  provincialApproved : FactStatus
  withinProvincialAuthority : FactStatus

@[legal_model] def infrastructureModificationBasis (f : InfrastructureModification) : FactStatus :=
  f.changesMasterPlan.and
    (f.stateCouncilApproved.or (f.provincialApproved.and f.withinProvincialAuthority))

@[legal_model] def infrastructureModificationModel :
    LegalModel (InfrastructureModification → FactStatus) :=
  ⟨{ source := art25p2
     supporting := [⟨art25p3, .relatedProvision, "省级批准的基础设施用地另须属于省级规划批准权限内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "需要改变总体规划的基础设施用地，国务院批准路径直接依据国务院批准文件修改；省级批准路径还须属于省级批准权限内。"
     scopeNote := "仅核对两条特别修改路径的构成，不判断是否属于大型项目、批准文件具体效力或与原批准机关的关系；能源、交通、水利等基础设施项目类别由外部核定。"
     externalFacts := ["是否需要改变总体规划、国务院或省级批准事实、是否属于省级规划批准权限。"] },
   infrastructureModificationBasis⟩

/-- 防误报；不作为缺陷入库；待法学复核。两条特别路径择一，省级路径另须权限内。 -/
theorem infrastructureModificationBasis_iff (f : InfrastructureModification) :
    infrastructureModificationBasis f = .established ↔
      f.changesMasterPlan = .established ∧
        (f.stateCouncilApproved = .established ∨
          (f.provincialApproved = .established ∧
            f.withinProvincialAuthority = .established)) := by
  unfold infrastructureModificationBasis
  rw [FactStatus.and_eq_established_iff]
  have hor : f.stateCouncilApproved.or
      (f.provincialApproved.and f.withinProvincialAuthority) = .established ↔
      f.stateCouncilApproved = .established ∨
        (f.provincialApproved = .established ∧
          f.withinProvincialAuthority = .established) := by
    cases f.stateCouncilApproved <;> cases f.provincialApproved <;>
      cases f.withinProvincialAuthority <;> decide
  exact and_congr_right' hor

/-! ## 第28条第3款：共同发布统计资料作为规划依据 -/

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 28, "3"⟩
  quotation := "统计机构和自然资源主管部门共同发布的土地面积统计资料是各级人民政府编制土地利用总体规划的依据。"

@[legal_model] structure StatisticsBasis where
  jointlyPublished : FactStatus
  usedAsPlanningBasis : FactStatus

@[legal_model] def statisticsBasisMet (f : StatisticsBasis) : FactStatus :=
  f.jointlyPublished.and f.usedAsPlanningBasis

@[legal_model] def statisticsBasisModel : LegalModel (StatisticsBasis → FactStatus) :=
  ⟨{ source := art28p3, methods := [.literal]
     conclusion := "两部门共同发布的土地面积统计资料是编制土规的法定依据；须共同发布并作为规划依据使用。"
     scopeNote := "不判断统计资料真实性、调查程序或共同发布形式。"
     externalFacts := ["土地面积统计资料是否共同发布、是否作为规划编制依据。"] },
   statisticsBasisMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。共同发布且作为依据使用。 -/
theorem statisticsBasisMet_iff (f : StatisticsBasis) :
    statisticsBasisMet f = .established ↔
      f.jointlyPublished = .established ∧ f.usedAsPlanningBasis = .established := by
  simp [statisticsBasisMet, FactStatus.and_eq_established_iff]

/-! ## 第30条：耕地占用补偿与开垦 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 30, "1"⟩
  quotation := "国家保护耕地，严格控制耕地转为非耕地。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 30, "2"⟩
  quotation := "国家实行占用耕地补偿制度。非农业建设经批准占用耕地的，按照“占多少，垦多少”的原则，由占用耕地的单位负责开垦与所占用耕地的数量和质量相当的耕地；没有条件开垦或者开垦的耕地不符合要求的，应当按照省、自治区、直辖市的规定缴纳耕地开垦费，专款用于开垦新的耕地。"

@[legal_source] def art30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 30, "3"⟩
  quotation := "省、自治区、直辖市人民政府应当制定开垦耕地计划，监督占用耕地的单位按照计划开垦耕地或者按照计划组织开垦耕地，并进行验收。"

@[legal_model] structure FarmlandConversionControl where
  farmlandProtected : FactStatus
  conversionStrictlyControlled : FactStatus

@[legal_model] def conversionControlMet (f : FarmlandConversionControl) : FactStatus :=
  f.farmlandProtected.and f.conversionStrictlyControlled

@[legal_model] def conversionControlModel :
    LegalModel (FarmlandConversionControl → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "国家保护耕地并严格控制耕地转为非耕地。"
     scopeNote := "开放的保护强度与严格程度不设阈值，仅并列两项政策事实。"
     externalFacts := ["耕地保护状态、非耕地转化严格控制状态。"] }, conversionControlMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。保护与严格控制两项并列。 -/
theorem conversionControlMet_iff (f : FarmlandConversionControl) :
    conversionControlMet f = .established ↔
      f.farmlandProtected = .established ∧
        f.conversionStrictlyControlled = .established := by
  simp [conversionControlMet, FactStatus.and_eq_established_iff]

/-- 占用与开垦同一面积单位的精确自然数；开垦数量不低于所占用数量即满足“占多少，垦多少”，质量“相当”由外部核定。 -/
@[legal_model] def primaryReclamationMet (occupied reclaimed : Nat)
    (qualityEquivalent : FactStatus) : FactStatus :=
  (FactStatus.ofBool (decide (occupied ≤ reclaimed))).and qualityEquivalent

@[legal_model] def reclamationFeeTriggered (primaryMet cannotReclaim : FactStatus) : FactStatus :=
  cannotReclaim.or primaryMet.not

@[legal_model] structure ReclamationFacts where
  occupiedQuantity : Nat
  reclaimedQuantity : Nat
  qualityEquivalent : FactStatus
  cannotReclaim : FactStatus

@[legal_model] def reclamationChecks (f : ReclamationFacts) : FactStatus × FactStatus :=
  let primary := primaryReclamationMet f.occupiedQuantity f.reclaimedQuantity
    f.qualityEquivalent
  (primary, reclamationFeeTriggered primary f.cannotReclaim)

@[legal_model] def reclamationModel :
    LegalModel (ReclamationFacts → FactStatus × FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "国家实行占用耕地补偿制度；非农业建设经批准占用耕地按“占多少，垦多少”由占用单位开垦数量、质量相当的耕地；无条件开垦或开垦不符合要求时，应按省级规定缴费专款开垦新耕地。"
     scopeNote := "开垦数量以精确自然数比较，不低于所占用数量即满足数量要求；质量相当和是否符合要求由外部核定。不计算耕地开垦费金额或省级标准。"
     assumptions := ["同一面积单位的精确非负整数。"]
     externalFacts := ["非农业建设经批准占用数量、实际开垦数量、质量是否相当、是否无条件开垦及是否符合省级要求、是否按省级规定缴纳开垦费。"] },
   reclamationChecks⟩

/-- 防误报；不作为缺陷入库；待法学复核。首顺位开垦须数量不低于所占用数量且质量相当；缴费路径由无开垦条件或首顺位不满足触发。 -/
theorem reclamationModel_spec (f : ReclamationFacts) :
    ((reclamationModel.expected f).1 = .established ↔
      f.occupiedQuantity ≤ f.reclaimedQuantity ∧
        f.qualityEquivalent = .established) ∧
    ((reclamationModel.expected f).2 = .established ↔
      f.cannotReclaim = .established ∨
        (reclamationModel.expected f).1 = .negated) := by
  rcases f with ⟨occupied, reclaimed, quality, cannotReclaim⟩
  by_cases hle : occupied ≤ reclaimed <;>
    cases quality <;> cases cannotReclaim <;>
    simp [reclamationModel, reclamationChecks, primaryReclamationMet,
      reclamationFeeTriggered, FactStatus.ofBool, FactStatus.and,
      FactStatus.or, FactStatus.not, hle] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。首项与缴费触发项分别给出成立、否定、未定的充要条件，均只使用原始数量、质量与无条件开垦事实。 -/
theorem reclamationModel_threeState (f : ReclamationFacts) :
    ((reclamationModel.expected f).1 = .established ↔
      f.occupiedQuantity ≤ f.reclaimedQuantity ∧
        f.qualityEquivalent = .established) ∧
    ((reclamationModel.expected f).1 = .negated ↔
      ¬ (f.occupiedQuantity ≤ f.reclaimedQuantity) ∨
        f.qualityEquivalent = .negated) ∧
    ((reclamationModel.expected f).1 = .undetermined ↔
      f.occupiedQuantity ≤ f.reclaimedQuantity ∧
        f.qualityEquivalent = .undetermined) ∧
    ((reclamationModel.expected f).2 = .established ↔
      f.cannotReclaim = .established ∨
        ¬ (f.occupiedQuantity ≤ f.reclaimedQuantity) ∨
          f.qualityEquivalent = .negated) ∧
    ((reclamationModel.expected f).2 = .negated ↔
      f.cannotReclaim = .negated ∧
        f.occupiedQuantity ≤ f.reclaimedQuantity ∧
          f.qualityEquivalent = .established) ∧
    ((reclamationModel.expected f).2 = .undetermined ↔
      f.occupiedQuantity ≤ f.reclaimedQuantity ∧
        ((f.cannotReclaim = .negated ∧
            f.qualityEquivalent = .undetermined) ∨
          (f.cannotReclaim = .undetermined ∧
            (f.qualityEquivalent = .established ∨
              f.qualityEquivalent = .undetermined)))) := by
  rcases f with ⟨occupied, reclaimed, quality, cannotReclaim⟩
  by_cases hle : occupied ≤ reclaimed <;>
    cases quality <;> cases cannotReclaim <;>
    simp [reclamationModel, reclamationChecks, primaryReclamationMet,
      reclamationFeeTriggered, FactStatus.ofBool, FactStatus.and,
      FactStatus.or, FactStatus.not, hle] <;> decide

@[legal_model] structure CompensationRegimeFacts where
  /-- 国家实行占用耕地补偿制度。 -/
  systemEstablished : FactStatus
  /-- 非农业建设经批准占用耕地。 -/
  approvedOccupation : FactStatus
  /-- 已按占多少垦多少开垦相当耕地或依法缴费专款开垦等补偿措施。 -/
  compensationMeasures : FactStatus

@[legal_model] def compensationRegimeMet (f : CompensationRegimeFacts) : FactStatus :=
  f.systemEstablished.and (f.approvedOccupation.not.or f.compensationMeasures)

@[legal_model] def compensationRegimeModel :
    LegalModel (CompensationRegimeFacts → FactStatus) :=
  ⟨{ source := art30p2
     supporting := [⟨art30p3, .relatedProvision, "省级政府制定开垦耕地计划、监督或组织开垦并验收。"⟩]
     methods := [.literal]
     conclusion := "国家实行占用耕地补偿制度；非农业建设经批准占用耕地的，占用单位应落实数量质量相当的开垦或依法缴纳专款等补偿措施。"
     scopeNote := "仅核对占用耕地补偿制度与经批准占用时的补偿措施，具体数量、质量及缴费路径另由 reclamationModel 建模。"
     externalFacts := ["占用耕地补偿制度是否实行、占用是否经批准、是否采取法定补偿措施。"] },
   compensationRegimeMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。补偿制度成立且经批准占用时须有补偿措施；未占用不触发。 -/
theorem compensationRegimeMet_iff (f : CompensationRegimeFacts) :
    compensationRegimeMet f = .established ↔
      f.systemEstablished = .established ∧
        (f.approvedOccupation = .negated ∨ f.compensationMeasures = .established) := by
  unfold compensationRegimeMet
  rw [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]

@[legal_model] structure ProvinceReclamationPlan where
  planMade : FactStatus
  supervised : FactStatus
  accepted : FactStatus

@[legal_model] def provincePlanDutyMet (f : ProvinceReclamationPlan) : FactStatus :=
  FactStatus.all [f.planMade, f.supervised, f.accepted]

@[legal_model] def provincePlanModel :
    LegalModel (ProvinceReclamationPlan → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "省级政府须制定开垦耕地计划、监督按计划开垦或组织开垦并验收。"
     scopeNote := "不判断计划内容、监督方式或验收标准。"
     externalFacts := ["开垦计划是否制定、是否监督或组织按计划开垦、是否验收。"] },
   provincePlanDutyMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。制定计划、监督或组织、验收三项并列。 -/
theorem provincePlanDutyMet_iff (f : ProvinceReclamationPlan) :
    provincePlanDutyMet f = .established ↔
      f.planMade = .established ∧ f.supervised = .established ∧
        f.accepted = .established := by
  simp [provincePlanDutyMet, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第32条：省级政府执行规划与耕地保护、国务院责令及匮乏例外 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 32, "1"⟩
  quotation := "省、自治区、直辖市人民政府应当严格执行土地利用总体规划和土地利用年度计划，采取措施，确保本行政区域内耕地总量不减少、质量不降低。耕地总量减少的，由国务院责令在规定期限内组织开垦与所减少耕地的数量与质量相当的耕地；耕地质量降低的，由国务院责令在规定期限内组织整治。新开垦和整治的耕地由国务院自然资源主管部门会同农业农村主管部门验收。"

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 32, "2"⟩
  quotation := "个别省、直辖市确因土地后备资源匮乏，新增建设用地后，新开垦耕地的数量不足以补偿所占用耕地的数量的，必须报经国务院批准减免本行政区域内开垦耕地的数量，易地开垦数量和质量相当的耕地。"

@[legal_model] structure ProvincialExecution where
  executesMasterPlan : FactStatus
  executesAnnualPlan : FactStatus
  measuresTaken : FactStatus
  totalNotDecreased : FactStatus
  qualityNotLowered : FactStatus

@[legal_model] def provincialDutySatisfied (f : ProvincialExecution) : FactStatus :=
  FactStatus.all
    [f.executesMasterPlan, f.executesAnnualPlan, f.measuresTaken,
     f.totalNotDecreased, f.qualityNotLowered]

@[legal_model] def provincialExecutionModel :
    LegalModel (ProvincialExecution → FactStatus) :=
  ⟨{ source := art32p1, methods := [.literal]
     conclusion := "省级政府须严格执行土地利用总体规划和土地利用年度计划、采取措施，并确保耕地总量不减少、质量不降低。"
     scopeNote := "按原文保留土地利用总体规划为执行对象；不判断“采取措施”的具体手段或总量质量核定方法。"
     externalFacts := ["是否严格执行两项规划计划、是否采取措施、耕地总量与质量变化。"] },
   provincialDutySatisfied⟩

/-- 防误报；不作为缺陷入库；待法学复核。五项执行与结果要件须全部成立。 -/
theorem provincialDutySatisfied_iff (f : ProvincialExecution) :
    provincialDutySatisfied f = .established ↔
      f.executesMasterPlan = .established ∧ f.executesAnnualPlan = .established ∧
      f.measuresTaken = .established ∧ f.totalNotDecreased = .established ∧
      f.qualityNotLowered = .established := by
  simp [provincialDutySatisfied, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。土规执行状态被否定时，全部省级义务不能成立。 -/
theorem provincialDuty_blocked (annual measures total quality : FactStatus) :
    provincialDutySatisfied ⟨.negated, annual, measures, total, quality⟩ = .negated := by
  cases annual <;> cases measures <;> cases total <;> cases quality <;> decide

@[legal_model] structure FarmlandRepair where
  totalDecreased : FactStatus
  qualityLowered : FactStatus
  newlyReclaimed : FactStatus
  rectified : FactStatus

@[legal_model] structure RepairOutcome where
  reclaimOrderRequired : FactStatus
  rectifyOrderRequired : FactStatus
  inspectionRequired : FactStatus

/-- 防误报；不作为缺陷入库；待法学复核。三项触发状态分别记录。 -/
@[legal_model] def repairStatus (f : FarmlandRepair) : RepairOutcome :=
  { reclaimOrderRequired := f.totalDecreased
    rectifyOrderRequired := f.qualityLowered
    inspectionRequired := f.newlyReclaimed.or f.rectified }

@[legal_model] def repairModel : LegalModel (FarmlandRepair → RepairOutcome) :=
  ⟨{ source := art32p1
     supporting := [⟨art32p2, .relatedProvision, "后备资源匮乏且补偿不足的特别程序见第2款。"⟩]
     methods := [.literal]
     conclusion := "耕地总量减少触发国务院责令开垦同数量质量耕地；质量降低触发责令整治；新开垦和整治的耕地须由两部门验收。"
     scopeNote := "只记录触发条件与验收对象，不判断“规定期限内”长短、开垦整治是否完成或实际责任主体。"
     externalFacts := ["总量是否减少、质量是否降低、是否有新开垦或整治耕地。"] },
   repairStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。总量减少与质量降低分别触发，验收以新开垦或整治为对象。 -/
theorem repairModel_spec (f : FarmlandRepair) :
    ((repairModel.expected f).reclaimOrderRequired = .established ↔
      f.totalDecreased = .established) ∧
    ((repairModel.expected f).rectifyOrderRequired = .established ↔
      f.qualityLowered = .established) ∧
    ((repairModel.expected f).inspectionRequired = .established ↔
      f.newlyReclaimed = .established ∨ f.rectified = .established) := by
  have h1 : (repairModel.expected f).reclaimOrderRequired = .established ↔
      f.totalDecreased = .established := Iff.rfl
  have h2 : (repairModel.expected f).rectifyOrderRequired = .established ↔
      f.qualityLowered = .established := Iff.rfl
  have h3 : (repairModel.expected f).inspectionRequired = .established ↔
      f.newlyReclaimed = .established ∨ f.rectified = .established := by
    change (f.newlyReclaimed.or f.rectified) = .established ↔ _
    cases f.newlyReclaimed <;> cases f.rectified <;> decide
  exact ⟨h1, h2, h3⟩

@[legal_model] structure ScarcityReliefFacts where
  scarceReserve : FactStatus
  newConstructionLand : FactStatus
  newlyReclaimedInsufficient : FactStatus
  stateCouncilApproved : FactStatus
  alternativeEquivalent : FactStatus

@[legal_model] structure ScarcityReliefOutcome where
  approvalRequired : FactStatus
  lawfulRelief : FactStatus

@[legal_model] def scarcityApprovalRequired (f : ScarcityReliefFacts) : FactStatus :=
  FactStatus.all [f.scarceReserve, f.newConstructionLand, f.newlyReclaimedInsufficient]

@[legal_model] def scarcityReliefLawful (f : ScarcityReliefFacts) : FactStatus :=
  (scarcityApprovalRequired f).and (f.stateCouncilApproved.and f.alternativeEquivalent)

@[legal_model] def scarcityReliefStatus (f : ScarcityReliefFacts) : ScarcityReliefOutcome :=
  { approvalRequired := scarcityApprovalRequired f
    lawfulRelief := scarcityReliefLawful f }

@[legal_model] def scarcityReliefModel :
    LegalModel (ScarcityReliefFacts → ScarcityReliefOutcome) :=
  ⟨{ source := art32p2, methods := [.literal]
     conclusion := "个别省、直辖市确因后备资源匮乏、新增建设用地后新开垦不足补偿的，须报国务院批准减免本地开垦数量，并易地开垦数量质量相当的耕地。"
     scopeNote := "限于个别省、直辖市且以后备资源匮乏等三项事实同时成立为前提；不判断具体减免数量或异地地块。"
     externalFacts := ["后备资源是否匮乏、是否新增建设用地、新开垦是否不足以补偿、国务院是否批准、易地开垦是否数量质量相当。"] },
   scarcityReliefStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。三项前置事实同时成立才须报批，合法例外还须批准与易地开垦。 -/
theorem scarcityRelief_spec (f : ScarcityReliefFacts) :
    ((scarcityReliefModel.expected f).approvalRequired = .established ↔
      f.scarceReserve = .established ∧ f.newConstructionLand = .established ∧
        f.newlyReclaimedInsufficient = .established) ∧
    ((scarcityReliefModel.expected f).lawfulRelief = .established ↔
      f.scarceReserve = .established ∧ f.newConstructionLand = .established ∧
      f.newlyReclaimedInsufficient = .established ∧
      f.stateCouncilApproved = .established ∧ f.alternativeEquivalent = .established) := by
  have h1 : (scarcityReliefModel.expected f).approvalRequired = .established ↔
      f.scarceReserve = .established ∧ f.newConstructionLand = .established ∧
        f.newlyReclaimedInsufficient = .established := by
    change scarcityApprovalRequired f = .established ↔ _
    simp [scarcityApprovalRequired, FactStatus.all, FactStatus.and_eq_established_iff]
  have h2 : (scarcityReliefModel.expected f).lawfulRelief = .established ↔
      f.scarceReserve = .established ∧ f.newConstructionLand = .established ∧
      f.newlyReclaimedInsufficient = .established ∧
      f.stateCouncilApproved = .established ∧ f.alternativeEquivalent = .established := by
    change scarcityReliefLawful f = .established ↔ _
    simp [scarcityReliefLawful, scarcityApprovalRequired, FactStatus.all,
      FactStatus.and_eq_established_iff, and_assoc]
  exact ⟨h1, h2⟩

/-! ## 第33、34、35条：永久基本农田比例、划定、保护与审批 -/

@[legal_source] def art33p1Intro : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1"⟩
  quotation := "国家实行永久基本农田保护制度。下列耕地应当根据土地利用总体规划划为永久基本农田，实行严格保护："

@[legal_source] def art33p1_1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1.1"⟩
  quotation := "（一）经国务院农业农村主管部门或者县级以上地方人民政府批准确定的粮、棉、油、糖等重要农产品生产基地内的耕地；"

@[legal_source] def art33p1_2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1.2"⟩
  quotation := "（二）有良好的水利与水土保持设施的耕地，正在实施改造计划以及可以改造的中、低产田和已建成的高标准农田；"

@[legal_source] def art33p1_3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1.3"⟩
  quotation := "（三）蔬菜生产基地；"

@[legal_source] def art33p1_4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1.4"⟩
  quotation := "（四）农业科研、教学试验田；"

@[legal_source] def art33p1_5 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "1.5"⟩
  quotation := "（五）国务院规定应当划为永久基本农田的其他耕地。"

@[legal_model] structure BasicFarmlandScopeFacts where
  /-- 国家实行永久基本农田保护制度。 -/
  protectionSystem : FactStatus
  /-- 第33条第1款第（一）至（五）项耕地类别分别核实。 -/
  categoryBaseProductBase : FactStatus
  categoryIrrigationHighStandard : FactStatus
  categoryVegetableBase : FactStatus
  categoryResearchTeaching : FactStatus
  categoryStateCouncilOther : FactStatus
  /-- 根据土地利用总体规划划为永久基本农田。 -/
  designatedPerMasterPlan : FactStatus
  /-- 实行严格保护。 -/
  strictlyProtected : FactStatus

@[legal_model] def listedBasicFarmlandCategory (f : BasicFarmlandScopeFacts) : FactStatus :=
  ((f.categoryBaseProductBase.or f.categoryIrrigationHighStandard).or
    (f.categoryVegetableBase.or f.categoryResearchTeaching)).or
      f.categoryStateCouncilOther

@[legal_model] def basicFarmlandScopeMet (f : BasicFarmlandScopeFacts) : FactStatus :=
  f.protectionSystem.and
    ((listedBasicFarmlandCategory f).not.or
      (f.designatedPerMasterPlan.and f.strictlyProtected))

@[legal_model] def basicFarmlandScopeModel :
    LegalModel (BasicFarmlandScopeFacts → FactStatus) :=
  ⟨{ source := art33p1Intro
     supporting := [⟨art33p1_1, .relatedProvision, "第一项重要农产品生产基地内的耕地。"⟩,
       ⟨art33p1_2, .relatedProvision, "第二项良好水利与水土保持设施等耕地。"⟩,
       ⟨art33p1_3, .relatedProvision, "第三项蔬菜生产基地。"⟩,
       ⟨art33p1_4, .relatedProvision, "第四项农业科研、教学试验田。"⟩,
       ⟨art33p1_5, .relatedProvision, "第五项国务院规定的其他耕地。"⟩]
     methods := [.literal]
     conclusion := "国家实行永久基本农田保护制度；列入第33条第1款第（一）至（五）项的耕地，应当根据土地利用总体规划划为永久基本农田并实行严格保护。"
     scopeNote := "五类耕地为并列列举，类别归属与是否符合“严格保护”由外部核定；比例规则另由 basicFarmlandRatioModel 建模。"
     externalFacts := ["保护制度与五类耕地归属事实、是否根据土地利用总体规划划定、是否实行严格保护。"] },
   basicFarmlandScopeMet⟩

/-- 防误报；不作为缺陷入库；待法学复核。五类耕地为并列列举，任一成立即属于应划范围。 -/
theorem listedBasicFarmlandCategory_iff (f : BasicFarmlandScopeFacts) :
    listedBasicFarmlandCategory f = .established ↔
      f.categoryBaseProductBase = .established ∨
      f.categoryIrrigationHighStandard = .established ∨
      f.categoryVegetableBase = .established ∨
      f.categoryResearchTeaching = .established ∨
      f.categoryStateCouncilOther = .established := by
  unfold listedBasicFarmlandCategory
  rw [or_est_iff, or_est_iff, or_est_iff, or_est_iff]
  grind

/-- 防误报；不作为缺陷入库；待法学复核。保护制度成立时，列入五类耕地的须按规划划定并严格保护。 -/
theorem basicFarmlandScopeMet_iff (f : BasicFarmlandScopeFacts) :
    basicFarmlandScopeMet f = .established ↔
      f.protectionSystem = .established ∧
        (listedBasicFarmlandCategory f = .negated ∨
          (f.designatedPerMasterPlan = .established ∧
            f.strictlyProtected = .established)) := by
  unfold basicFarmlandScopeMet
  simp only [FactStatus.and_eq_established_iff, or_est_iff, not_est_iff]

@[legal_source] def art33p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 33, "2"⟩
  quotation := "各省、自治区、直辖市划定的永久基本农田一般应当占本行政区域内耕地的百分之八十以上，具体比例由国务院根据各省、自治区、直辖市耕地实际情况规定。"

@[legal_model] structure BasicFarmlandRatio where
  designatedArea : Nat
  totalFarmlandArea : Nat
  specificRatioPercent : Option Nat

/-- 经外部核实未另定国务院具体比例时保留一般标准百分之八十；比例比较交叉相乘，避免小数。仅因资料未查得而缺项时不得据此确认个案达标。 -/
@[legal_model] def effectiveBasicFarmlandPercent (r : BasicFarmlandRatio) : Nat :=
  r.specificRatioPercent.getD 80

@[legal_model] def ratioCompliant (r : BasicFarmlandRatio) : FactStatus :=
  if r.totalFarmlandArea = 0 then .undetermined
  else FactStatus.ofBool
    (decide (effectiveBasicFarmlandPercent r * r.totalFarmlandArea ≤
      100 * r.designatedArea))

@[legal_model] def basicFarmlandRatioModel : LegalModel (BasicFarmlandRatio → FactStatus) :=
  ⟨{ source := art33p2, methods := [.literal]
     conclusion := "永久基本农田占本行政区域耕地比例须达到适用比例；经核实未另定具体比例时采用一般标准百分之八十。"
     scopeNote := "比例用精确自然数交叉相乘；分母为零时未定。具体比例由国务院根据实际情况规定，不判断某省实际比例是否合理。`none` 仅表示经核实未另定具体比例；资料未查得时不能按缺省八十确认个案达标。"
     assumptions := ["面积采用同一单位精确自然数；国务院具体比例以百分数整数表示，缺省为经核实未另定的八十。"],
     externalFacts := ["永久基本农田面积、耕地总面积、国务院对特定省级区域规定的具体比例及其是否另定。"] },
   ratioCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。分母为零保留未定；正分母按交叉相乘判定。 -/
theorem ratioCompliant_iff (r : BasicFarmlandRatio) :
    ratioCompliant r = .established ↔
      0 < r.totalFarmlandArea ∧
        effectiveBasicFarmlandPercent r * r.totalFarmlandArea ≤
          100 * r.designatedArea := by
  by_cases h0 : r.totalFarmlandArea = 0
  · simp [ratioCompliant, h0]
  · have hpos : 0 < r.totalFarmlandArea := Nat.pos_of_ne_zero h0
    by_cases hle : effectiveBasicFarmlandPercent r * r.totalFarmlandArea ≤
        100 * r.designatedArea
    · simp [ratioCompliant, h0, hpos, hle, FactStatus.ofBool]
    · simp [ratioCompliant, h0, hpos, hle, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。无具体比例时适用百分之八十一般标准。 -/
theorem ratioDefault_iff (d t : Nat) (ht : 0 < t) :
    ratioCompliant ⟨d, t, none⟩ = .established ↔ 80 * t ≤ 100 * d := by
  have h0 : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
  by_cases hle : 80 * t ≤ 100 * d
  · simp [ratioCompliant, effectiveBasicFarmlandPercent, h0, hle, FactStatus.ofBool]
  · simp [ratioCompliant, effectiveBasicFarmlandPercent, h0, hle, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。对任意面积 d、总面积 t 与国务院原始具体比例 p，正分母按原始 p×t 与 100×d 判肯定或否定，分母为零对任意比例未定。 -/
theorem ratioSpecific_threeState (d t p : Nat) :
    (ratioCompliant ⟨d, t, some p⟩ = .established ↔
      0 < t ∧ p * t ≤ 100 * d) ∧
    (ratioCompliant ⟨d, t, some p⟩ = .negated ↔
      0 < t ∧ ¬ (p * t ≤ 100 * d)) ∧
    (ratioCompliant ⟨d, t, some p⟩ = .undetermined ↔ t = 0) := by
  cases t with
  | zero => simp [ratioCompliant]
  | succ t =>
    by_cases hle : p * (t + 1) ≤ 100 * d <;>
      simp [ratioCompliant, effectiveBasicFarmlandPercent, hle, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。对任意面积 d、总面积 t，无另定具体比例时按八十字面标准判肯定或否定，分母为零未定。 -/
theorem ratioDefault_threeState (d t : Nat) :
    (ratioCompliant ⟨d, t, none⟩ = .established ↔
      0 < t ∧ 80 * t ≤ 100 * d) ∧
    (ratioCompliant ⟨d, t, none⟩ = .negated ↔
      0 < t ∧ ¬ (80 * t ≤ 100 * d)) ∧
    (ratioCompliant ⟨d, t, none⟩ = .undetermined ↔ t = 0) := by
  cases t with
  | zero => simp [ratioCompliant]
  | succ t =>
    by_cases hle : 80 * (t + 1) ≤ 100 * d <;>
      simp [ratioCompliant, effectiveBasicFarmlandPercent, hle, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。分母为零时对任意比例（有另定或未另定）均返回未定。 -/
theorem ratioZero_undetermined (d : Nat) (p : Option Nat) :
    ratioCompliant ⟨d, 0, p⟩ = .undetermined := by
  simp [ratioCompliant]

/-- 防误报；不作为缺陷入库；待法学复核。一般标准与另定比例边界：恰为百分之八十满足，低于不满足，另定百分之八十一按原始比例判定，零分母对另定比例仍未定。 -/
theorem ratioBoundary :
    ratioCompliant ⟨4, 5, none⟩ = .established ∧
    ratioCompliant ⟨3, 5, none⟩ = .negated ∧
    ratioCompliant ⟨4, 5, some 81⟩ = .negated ∧
    ratioCompliant ⟨0, 0, none⟩ = .undetermined ∧
    ratioCompliant ⟨0, 0, some 81⟩ = .undetermined := by decide

@[legal_source] def art34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 34, "1"⟩
  quotation := "永久基本农田划定以乡（镇）为单位进行，由县级人民政府自然资源主管部门会同同级农业农村主管部门组织实施。永久基本农田应当落实到地块，纳入国家永久基本农田数据库严格管理。"

@[legal_source] def art34p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 34, "2"⟩
  quotation := "乡（镇）人民政府应当将永久基本农田的位置、范围向社会公告，并设立保护标志。"

@[legal_model] structure BasicFarmlandDesignation where
  townshipUnit : FactStatus
  jointCountyDepartments : FactStatus
  mappedToParcels : FactStatus
  inNationalDatabase : FactStatus
  announced : FactStatus
  markerSet : FactStatus

@[legal_model] def designationComplete (f : BasicFarmlandDesignation) : FactStatus :=
  FactStatus.all
    [f.townshipUnit, f.jointCountyDepartments, f.mappedToParcels,
     f.inNationalDatabase, f.announced, f.markerSet]

@[legal_model] def designationModel : LegalModel (BasicFarmlandDesignation → FactStatus) :=
  ⟨{ source := art34p1
     supporting := [⟨art34p2, .relatedProvision, "乡镇公告位置范围和设立保护标志。"⟩]
     methods := [.literal]
     conclusion := "划定以乡镇为单位、县级两部门共同组织实施，并落实到地块、纳入国家数据库；乡镇另须公告位置范围并设标志。"
     scopeNote := "仅核对列明程序要件，不判断数据库运行或公告范围是否足够。"
     externalFacts := ["乡镇单位、县级部门组织实施、落实到地块、纳入国家数据库、公告及设立标志。"] },
   designationComplete⟩

/-- 防误报；不作为缺陷入库；待法学复核。六项划定与公告要件并列。 -/
theorem designationComplete_iff (f : BasicFarmlandDesignation) :
    designationComplete f = .established ↔
      f.townshipUnit = .established ∧ f.jointCountyDepartments = .established ∧
      f.mappedToParcels = .established ∧ f.inNationalDatabase = .established ∧
      f.announced = .established ∧ f.markerSet = .established := by
  simp [designationComplete, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_source] def art35p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 35, "1"⟩
  quotation := "永久基本农田经依法划定后，任何单位和个人不得擅自占用或者改变其用途。国家能源、交通、水利、军事设施等重点建设项目选址确实难以避让永久基本农田，涉及农用地转用或者土地征收的，必须经国务院批准。"

@[legal_source] def art35p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 35, "2"⟩
  quotation := "禁止通过擅自调整县级土地利用总体规划、乡（镇）土地利用总体规划等方式规避永久基本农田农用地转用或者土地征收的审批。"

@[legal_model] structure BasicFarmlandProject where
  designated : FactStatus
  unauthorizedOccupationOrUseChange : FactStatus
  keyProjectHardToAvoid : FactStatus
  involvesConversionOrRequisition : FactStatus
  stateCouncilApproved : FactStatus
  evadesApprovalByPlanAdjustment : FactStatus

@[legal_model] def unauthorizedBasicFarmlandUse (f : BasicFarmlandProject) : FactStatus :=
  f.designated.and f.unauthorizedOccupationOrUseChange

@[legal_model] def keyProjectApprovalMissing (f : BasicFarmlandProject) : FactStatus :=
  f.keyProjectHardToAvoid.and (f.involvesConversionOrRequisition.and f.stateCouncilApproved.not)

@[legal_model] structure BasicFarmlandChecks where
  unauthorizedUse : FactStatus
  approvalMissing : FactStatus
  evasion : FactStatus

@[legal_model] def basicFarmlandProjectStatus (f : BasicFarmlandProject) : BasicFarmlandChecks :=
  { unauthorizedUse := unauthorizedBasicFarmlandUse f
    approvalMissing := keyProjectApprovalMissing f
    evasion := f.evadesApprovalByPlanAdjustment }

@[legal_model] def basicFarmlandProjectModel :
    LegalModel (BasicFarmlandProject → BasicFarmlandChecks) :=
  ⟨{ source := art35p1
     supporting := [⟨art35p2, .relatedProvision, "禁止通过擅自调整县级或乡镇土规规避审批。"⟩]
     methods := [.literal]
     conclusion := "划定后不得擅自占用或改变用途；重点建设项目确难避让且涉及农用地转用或征收的须国务院批准；禁止调整县级、乡镇土规规避审批。"
     scopeNote := "不判断“确难避让”的实质标准、重点项目目录或国务院批准是否合法；第三项仅记录规避事实。"
     externalFacts := ["是否依法划定、是否擅自占用或改变用途、是否重点建设项目且确难避让、是否涉及转用或征收、国务院是否批准、是否通过调整规划规避审批。"] },
   basicFarmlandProjectStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。擅自占用改变、缺国务院批准、规避审批分别记录触发状态。 -/
theorem basicFarmlandProject_spec (f : BasicFarmlandProject) :
    ((basicFarmlandProjectStatus f).unauthorizedUse = .established ↔
      f.designated = .established ∧ f.unauthorizedOccupationOrUseChange = .established) ∧
    ((basicFarmlandProjectStatus f).approvalMissing = .established ↔
      f.keyProjectHardToAvoid = .established ∧
        f.involvesConversionOrRequisition = .established ∧
          f.stateCouncilApproved = .negated) ∧
    ((basicFarmlandProjectStatus f).evasion = .established ↔
      f.evadesApprovalByPlanAdjustment = .established) := by
  have h1 : (basicFarmlandProjectStatus f).unauthorizedUse = .established ↔
      f.designated = .established ∧ f.unauthorizedOccupationOrUseChange = .established := by
    change unauthorizedBasicFarmlandUse f = .established ↔ _
    simp [unauthorizedBasicFarmlandUse, FactStatus.and_eq_established_iff]
  have h2 : (basicFarmlandProjectStatus f).approvalMissing = .established ↔
      f.keyProjectHardToAvoid = .established ∧
        f.involvesConversionOrRequisition = .established ∧
          f.stateCouncilApproved = .negated := by
    change keyProjectApprovalMissing f = .established ↔ _
    unfold keyProjectApprovalMissing
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
    cases f.stateCouncilApproved <;> simp [FactStatus.not]
  have h3 : (basicFarmlandProjectStatus f).evasion = .established ↔
      f.evadesApprovalByPlanAdjustment = .established := Iff.rfl
  exact ⟨h1, h2, h3⟩

/-! ## 第62条第3款与第63条第1款：宅基地和集体经营性建设用地的规划衔接 -/

@[legal_source] def art62p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_006", "2020-01-01", 62, "3"⟩
  quotation := "农村村民建住宅，应当符合乡（镇）土地利用总体规划、村庄规划，不得占用永久基本农田，并尽量使用原有的宅基地和村内空闲地。编制乡（镇）土地利用总体规划、村庄规划应当统筹并合理安排宅基地用地，改善农村村民居住环境和条件。"

@[legal_model] structure HomesteadPlanning where
  buildsHouse : FactStatus
  conformsTownshipPlan : FactStatus
  conformsVillagePlan : FactStatus
  occupiesPermanentBasicFarmland : FactStatus

@[legal_model] def homesteadPlanViolation (f : HomesteadPlanning) : FactStatus :=
  f.buildsHouse.and
    ((f.conformsTownshipPlan.and f.conformsVillagePlan).not.or
      f.occupiesPermanentBasicFarmland)

@[legal_model] def homesteadPlanningModel :
    LegalModel (HomesteadPlanning → FactStatus) :=
  ⟨{ source := art62p3, methods := [.literal, .systematic]
     conclusion := "农村村民建住宅须符合乡（镇）土地利用总体规划和村庄规划，不得占用永久基本农田；不符合任一规划或占用永久基本农田且实际建住宅时触发违反。"
     scopeNote := "“尽量使用原有宅基地和村内空闲地”为努力义务，未作为硬性违反要件；不判断宅基地审批、面积标准或户有所居。"
     externalFacts := ["是否建住宅、是否符合两项规划、是否占用永久基本农田；是否尽量使用原有宅基地由外部核定。"] },
   homesteadPlanViolation⟩

/-- 防误报；不作为缺陷入库；待法学复核。建住宅且不符合任一规划或占用永久基本农田时触发。 -/
theorem homesteadPlanViolation_iff (f : HomesteadPlanning) :
    homesteadPlanViolation f = .established ↔
      f.buildsHouse = .established ∧
        (f.conformsTownshipPlan = .negated ∨ f.conformsVillagePlan = .negated ∨
          f.occupiesPermanentBasicFarmland = .established) := by
  unfold homesteadPlanViolation
  cases f.buildsHouse <;> cases f.conformsTownshipPlan <;>
    cases f.conformsVillagePlan <;> cases f.occupiesPermanentBasicFarmland <;> decide

@[legal_model] structure CollectiveOperatingLand where
  designatedByMasterAndUrbanRuralPlans : FactStatus
  legallyRegistered : FactStatus
  writtenContract : FactStatus

/-- 第一项为规划与登记前提，第二项为书面合同要求。 -/
@[legal_model] def collectiveOperatingStatus (f : CollectiveOperatingLand) :
    FactStatus × FactStatus :=
  (f.designatedByMasterAndUrbanRuralPlans.and f.legallyRegistered, f.writtenContract)

@[legal_model] def collectiveOperatingModel :
    LegalModel (CollectiveOperatingLand → FactStatus × FactStatus) :=
  ⟨{ source := art63p1, methods := [.literal, .systematic]
     conclusion := "集体经营性建设用地须由土地利用总体规划、城乡规划确定为工业、商业等经营性用途并依法登记，方可出让出租；并应签订书面合同。"
     scopeNote := "按原文保留土地利用总体规划、城乡规划作为经营性用途确定依据；不判断出让出租审批权限、集体决议或具体合同条款完备性。"
     externalFacts := ["两项规划是否确定为经营性用途、是否依法登记、是否签订载明法定事项的书面合同。"] },
   collectiveOperatingStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。规划确定与依法登记须同时成立，书面合同另列。 -/
theorem collectiveOperatingStatus_spec (f : CollectiveOperatingLand) :
    ((collectiveOperatingStatus f).1 = .established ↔
      f.designatedByMasterAndUrbanRuralPlans = .established ∧
        f.legallyRegistered = .established) ∧
    ((collectiveOperatingStatus f).2 = .established ↔
      f.writtenContract = .established) := by
  simp [collectiveOperatingStatus, FactStatus.and_eq_established_iff]

/-! ## 第18、23、32、63条衔接：候选解释与同案分歧（全部待法学复核） -/

/-- 规划承接场景的外部事实。`validLandUseMasterPlan` 指按现行字面制度是否存在有效土规；
`legacyMasterPlanWasCompiled` 指历史上是否曾编制旧土规；`bridgingRuleEnacted` 指是否有另行制定的衔接规则。
这些事实仅用于候选解释对照，不对应具体省份的既成法律状态。 -/
@[legal_model] structure AnchorCase where
  spatialPlanCompiled : Bool
  validLandUseMasterPlan : Bool
  legacyMasterPlanWasCompiled : Bool
  validUrbanRuralPlan : Bool
  bridgingRuleEnacted : Bool
  deriving DecidableEq, Repr

/-- 字面读法下第18条停止编制后，无有效土规即出现年度计划依据与执行锚点缺失的事实状态。 -/
@[legal_model] def literalAnchorGap (c : AnchorCase) : FactStatus :=
  FactStatus.ofBool (c.spatialPlanCompiled && !c.validLandUseMasterPlan)

@[legal_model] def anchorGapModel : LegalModel (AnchorCase → FactStatus) :=
  ⟨{ source := art23p2
     supporting := [⟨art18p2, .relatedProvision, "已经编制国土空间规划的不再编制土地利用总体规划和城乡规划。"⟩,
                    ⟨art32p1, .relatedProvision, "省级政府仍须严格执行土地利用总体规划和土地利用年度计划。"⟩,
                    ⟨art63p1, .relatedProvision, "集体经营性建设用地仍以土地利用总体规划、城乡规划确定用途。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在已将国土空间规划编制并停止编制土规、且无有效旧土规的场景，第23条第2款要求依据土规编制、第32条第1款要求严格执行土规、第63条第1款要求土规及城乡规划确定用途的字面参照对象缺失。"
     scopeNote := "仅记录字面参照缺失状态，不判断是否违法、不认定为立法缺陷；能否由国土空间规划承接、旧土规过渡继续有效或另行衔接规则填补，并列于候选解释。"
     externalFacts := ["是否已编制国土空间规划、是否存在有效土规、历史上是否编制旧土规、是否存在有效城乡规划、是否已另行制定衔接规则。"] },
   literalAnchorGap⟩

/-- 防误报；不作为缺陷入库；待法学复核。字面缺失仅在已编制国土空间规划且无有效土规时成立。 -/
theorem literalAnchorGap_iff (c : AnchorCase) :
    literalAnchorGap c = .established ↔
      c.spatialPlanCompiled = true ∧ c.validLandUseMasterPlan = false := by
  unfold literalAnchorGap
  cases c.spatialPlanCompiled <;> cases c.validLandUseMasterPlan <;>
    simp [FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。合成场景：已编制国土空间规划、无有效旧土规、无衔接规则。 -/
theorem literalAnchorGap_scenario :
    literalAnchorGap ⟨true, false, false, false, false⟩ = .established ∧
    anchorGapModel.expected ⟨true, false, false, false, false⟩ = .established := by
  decide

/-- 字面读法：土规参照只指向有效的土地利用总体规划。 -/
@[legal_model] def literalAnchorCandidate : CnLaw.Interpretation.Candidate AnchorCase where
  id := "land.literal-master-plan"
  provisionId := "cn_07_006:2020-01-01:23.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国土地管理法"
             effectiveDate := some 20200101
             scopeNote := "按第23、32、63条字面保留土地利用总体规划、城乡规划名称，不自动相当于国土空间规划。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.validLandUseMasterPlan = true

/-- 体系/目的承接解释：国土空间规划承接原土规功能，已编制时参照视为指向国土空间规划。 -/
@[legal_model] def functionalSuccessionCandidate : CnLaw.Interpretation.Candidate AnchorCase where
  id := "land.functional-succession"
  provisionId := "cn_07_006:2020-01-01:23.2"
  methods := [.systematic, .purposive]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国土地管理法"
             effectiveDate := some 20200101
             scopeNote := "第18条体系解释候选：将已编制国土空间规划视为承载土规功能，尚待有权解释确认。" }
  status := .unverified
  applies := fun c => c.spatialPlanCompiled = true
  holds := fun c => c.validLandUseMasterPlan = true ∨ c.spatialPlanCompiled = true

/-- 过渡解释：旧土规在过渡期继续有效，但以历史上确曾编制旧土规为前提。 -/
@[legal_model] def legacyTransitionCandidate : CnLaw.Interpretation.Candidate AnchorCase where
  id := "land.legacy-transition"
  provisionId := "cn_07_006:2020-01-01:18.2"
  methods := [.historical, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国土地管理法"
             effectiveDate := some 20200101
             scopeNote := "旧土规过渡效力候选：并非第18条明文，历史上未编制旧土规时不当然补足锚点。" }
  status := .unverified
  applies := fun c => c.spatialPlanCompiled = true
  holds := fun c => c.validLandUseMasterPlan = true ∨ c.legacyMasterPlanWasCompiled = true

/-- 另行制定衔接规则解释：以存在有效配套衔接规则为前提补足参照。 -/
@[legal_model] def bridgingRuleCandidate : CnLaw.Interpretation.Candidate AnchorCase where
  id := "land.bridging-rule"
  provisionId := "cn_07_006:2020-01-01:23.2"
  methods := [.systematic, .custom "配套规则衔接"]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国土地管理法"
             effectiveDate := some 20200101
             scopeNote := "以另行衔接规则填补规划的候选，规则是否存在及其内容须外部核查。" }
  status := .unverified
  applies := fun c => c.spatialPlanCompiled = true
  holds := fun c => c.validLandUseMasterPlan = true ∨ c.bridgingRuleEnacted = true

/-- 四项候选解释并列，均不进入现行规则集。 -/
@[legal_model] def anchorCandidates :
    List (CnLaw.Interpretation.Candidate AnchorCase) :=
  [literalAnchorCandidate, functionalSuccessionCandidate,
   legacyTransitionCandidate, bridgingRuleCandidate]

@[legal_model] def anchorInterpretations (_ : AnchorCase) :
    List (CnLaw.Interpretation.Candidate AnchorCase) :=
  anchorCandidates

@[legal_model] def anchorInterpretationModel :
    LegalModel (AnchorCase → List (CnLaw.Interpretation.Candidate AnchorCase)) :=
  ⟨{ source := art23p2
     supporting := [⟨art18p2, .relatedProvision, "停止编制原两类规划的触发条件。"⟩,
                    ⟨art32p1, .relatedProvision, "省级规划执行义务的参照对象。"⟩,
                    ⟨art63p1, .relatedProvision, "集体经营性建设用地规划用途依据。"⟩]
     methods := [.literal, .systematic, .historical]
     conclusion := "对已编制国土空间规划且无有效旧土规的场景，字面解释认为参照缺失，功能承接、过渡继续和另行衔接规则等候选认为仍可补足锚点。四项均待法学复核。"
     scopeNote := "仅表达竞争性解释与同案分歧，不认定立法缺陷，不把任何候选写入现行规则集，不判断实际省份适用何者。"
     externalFacts := ["第18条已编制事实、有效土规与城乡规划状态、旧土规历史、配套衔接规则状态。"] },
   anchorInterpretations⟩

/-- 防误报；不作为缺陷入库；待法学复核。四项候选状态均为 unverified。 -/
theorem anchorCandidates_status :
    anchorCandidates.map (fun c => c.status) =
      [.unverified, .unverified, .unverified, .unverified] := rfl

/-- 防误报；不作为缺陷入库；待法学复核。全部候选均不属于现行可接受规则集。 -/
theorem anchorCandidates_not_current :
    anchorCandidates.all (fun c => !c.isCurrent) = true := by decide

/-- 防误报；不作为缺陷入库；待法学复核。同案下字面解释与功能承接解释对锚点是否可用结论相反。 -/
theorem literal_functional_sameCase_disagree :
    CnLaw.Interpretation.DisagreeOn
      (fun c : AnchorCase => c.spatialPlanCompiled = true ∧
        c.validLandUseMasterPlan = false)
      literalAnchorCandidate.holds functionalSuccessionCandidate.holds := by
  refine ⟨⟨true, false, false, false, false⟩, by decide, Or.inr ⟨?_, ?_⟩⟩
  · simp [functionalSuccessionCandidate]
  · simp [literalAnchorCandidate]

/-- 防误报；不作为缺陷入库；待法学复核。同案下过渡继续解释与另行衔接规则解释也产生分歧。 -/
theorem legacy_bridging_sameCase_disagree :
    CnLaw.Interpretation.DisagreeOn
      (fun c : AnchorCase => c.spatialPlanCompiled = true ∧
        c.validLandUseMasterPlan = false ∧ c.legacyMasterPlanWasCompiled = true ∧
        c.bridgingRuleEnacted = false)
      legacyTransitionCandidate.holds bridgingRuleCandidate.holds := by
  refine ⟨⟨true, false, true, false, false⟩, by decide, Or.inl ⟨?_, ?_⟩⟩
  · simp [legacyTransitionCandidate]
  · simp [bridgingRuleCandidate]

/-- 防误报；不作为缺陷入库；待法学复核。字面读法下无土规使第23条四项依据不能整体成立。 -/
theorem annualPlanBasis_noMasterPlan (a b c : FactStatus) :
    annualPlanBases ⟨a, b, .negated, c⟩ = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。字面读法下土规执行对象缺失使第32条执行义务组成不能成立。 -/
theorem provincialDuty_noMasterPlan (annual measures total quality : FactStatus) :
    provincialDutySatisfied ⟨.negated, annual, measures, total, quality⟩ = .negated := by
  cases annual <;> cases measures <;> cases total <;> cases quality <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。字面读法下无土规、无城乡规划时第63条规划用途前提不能成立。 -/
theorem collectiveOperating_noMasterPlan (registered writtenContract : FactStatus) :
    (collectiveOperatingStatus
      ⟨.negated, registered, writtenContract⟩).1 = .negated := by
  cases registered <;> cases writtenContract <;> decide

end CnLaw.Semantics.LandManagement
