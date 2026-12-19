import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国生态环境法典：水污染防治分编补充规则

2026-08-15 施行，`cn_07_001`。条文逐字取自 `lexifina/china-law@8cfb75cfc5`
（`法律/生态环境法典/第0XXX条.md`）。本文件只覆盖第277—293条与第295条中
尚未被水污染防治主专题覆盖的入河排污口管理、禁止排放物质、地下水保护、
水污染事故应急与资金保障规则；不替代整分编建模，也不重复主专题已经覆盖的
第274—276、298、303、311—313、317—321、329条。

所有事实输入使用三值 `FactStatus`：`undetermined` 表示尚未核定，不推定为合规或已违反。
标准、名录、水质差异、污染可能性、“等”的开放范围、机关裁量与“必要资金”等
均由外部核定，不在模型中发明数值阈值或替代事实认定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.WaterPollutionSupp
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

@[legal_auxiliary "三值逻辑否定成立的通用分解，不单独构成法律判断"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的通用分解，不单独构成法律判断"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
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

/-- 并列读法只有在同取成立或同取否定时保留该结论；分歧或任一方未定时默认未定。 -/
@[legal_auxiliary "并列解释的共识状态合并规则，不单独构成法律判断"]
private def consensus (a b : FactStatus) : FactStatus :=
  match a, b with
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "并列读法结论不同则共识未定，供解释分歧定理使用"]
private theorem consensus_undetermined_of_ne (a b : FactStatus) (h : a ≠ b) :
    consensus a b = .undetermined := by
  cases a <;> cases b <;> simp [consensus] at h ⊢

/-! ## 一、入河排污口排查整治与共用排污口责任（第277条、第278条） -/

/-- 第277条县级以上地方人民政府组织排查整治、明确责任主体、分类管理的三项职责事实。 -/
@[legal_model] structure OutletManagementFacts where
  /-- 主体属于“县级以上地方人民政府”且对本行政区域负有职责。 -/
  localGovernmentQualifies : FactStatus
  /-- 已组织开展入河排污口排查整治。 -/
  organizedInspectionRemediation : FactStatus
  /-- 已明确责任主体。 -/
  clarifiedResponsibleSubjects : FactStatus
  /-- 已实施分类管理。 -/
  classifiedManagement : FactStatus
  /-- 主体属于入河排污口的责任主体。 -/
  responsibleSubjectQualifies : FactStatus
  /-- 已加强源头治理。 -/
  sourceGovernance : FactStatus
  /-- 已进行排污通道巡查维护。 -/
  channelPatrolMaintenance : FactStatus
  /-- 已进行入河排污口整治。 -/
  outletRemediation : FactStatus
  /-- 已进行规范化建设。 -/
  standardizedConstruction : FactStatus
  /-- 已进行维护管理。 -/
  maintenanceManagement : FactStatus
  /-- 已履行原文“等”字所涵盖的其他责任主体义务。 -/
  otherDutiesPerformed : FactStatus

@[legal_model] def governmentOutletDutyBreach (f : OutletManagementFacts) : FactStatus :=
  dutyBreach f.localGovernmentQualifies
    [f.organizedInspectionRemediation, f.clarifiedResponsibleSubjects,
     f.classifiedManagement]

@[legal_model] def subjectOutletDutyBreach (f : OutletManagementFacts) : FactStatus :=
  dutyBreach f.responsibleSubjectQualifies
    [f.sourceGovernance, f.channelPatrolMaintenance, f.outletRemediation,
     f.standardizedConstruction, f.maintenanceManagement, f.otherDutiesPerformed]

@[legal_model] def governmentOutletManagementModel :
    LegalModel (OutletManagementFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 277) "1"
        "县级以上地方人民政府应当对本行政区域的入河排污口组织开展排查整治，明确责任主体，实施分类管理。"
     methods := [.literal]
     conclusion := "第277条第1款对县级以上地方人民政府规定组织开展排查整治、明确责任主体、实施分类管理三项并列职责；任一已确定未履行即触发该款违反。"
     scopeNote := "只判断第1款政府职责是否履行；不判断机关内部权限划分、排查整治标准或具体责任主体认定。"
     assumptions := ["未履行限于已确定为 negated 的事实；未核定事实保留未定。"]
     externalFacts := ["主体是否为县级以上地方人民政府、是否已组织排查整治、是否明确责任主体、是否实施分类管理。"] },
   governmentOutletDutyBreach⟩

@[legal_model] def subjectOutletManagementModel :
    LegalModel (OutletManagementFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 277) "2"
        "入河排污口的责任主体应当加强源头治理、排污通道巡查维护和入河排污口整治、规范化建设、维护管理等。"
     methods := [.literal]
     conclusion := "第277条第2款对入河排污口责任主体规定源头治理、排污通道巡查维护、入河排污口整治、规范化建设、维护管理以及“等”所涵盖的其他义务；任一已确定未履行即触发违反。"
     scopeNote := "只判断责任主体明列义务及“等”项外部核定后的履行状态；不判断“加强”的程度、行政责任或与第278条共用排污口监测义务的关系。"
     assumptions := ["“等”字开放部分由 otherDutiesPerformed 外部核定，不将明列五项视为封闭穷尽。"]
     externalFacts := ["主体是否为入河排污口责任主体、五项明列义务履行情况及“等”项其他义务履行情况。"] },
   subjectOutletDutyBreach⟩

theorem governmentOutletManagement_iff (f : OutletManagementFacts) :
    governmentOutletManagementModel.expected f = .established ↔
      f.localGovernmentQualifies = .established ∧
        (f.organizedInspectionRemediation = .negated ∨
         f.clarifiedResponsibleSubjects = .negated ∨
         f.classifiedManagement = .negated) := by
  dsimp only [governmentOutletManagementModel, governmentOutletDutyBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem subjectOutletManagement_iff (f : OutletManagementFacts) :
    subjectOutletManagementModel.expected f = .established ↔
      f.responsibleSubjectQualifies = .established ∧
        (f.sourceGovernance = .negated ∨
         f.channelPatrolMaintenance = .negated ∨
         f.outletRemediation = .negated ∨
         f.standardizedConstruction = .negated ∨
         f.maintenanceManagement = .negated ∨
         f.otherDutiesPerformed = .negated) := by
  dsimp only [subjectOutletManagementModel, subjectOutletDutyBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-- 第278条共用入河排污口责任主体的监测义务事实。 -/
@[legal_model] structure JointOutletFacts where
  /-- 主体属于多个单位和个人共用入河排污口的责任主体。 -/
  sharedOutletResponsibleSubject : FactStatus
  /-- 已加强入河排污口监测。 -/
  strengthensMonitoring : FactStatus
  /-- 已按照规定开展监控。 -/
  conductsMonitoringAsRequired : FactStatus
  /-- 已按照规定开展自动监测。 -/
  conductsAutomaticMonitoringAsRequired : FactStatus

@[legal_model] def jointOutletBreach (f : JointOutletFacts) : FactStatus :=
  dutyBreach f.sharedOutletResponsibleSubject
    [f.strengthensMonitoring, f.conductsMonitoringAsRequired,
     f.conductsAutomaticMonitoringAsRequired]

@[legal_model] def jointOutletModel : LegalModel (JointOutletFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 278) "1"
        "多个单位和个人共用入河排污口的责任主体，应当加强入河排污口监测，按照规定开展监控、自动监测。"
     methods := [.literal]
     conclusion := "第278条以多个单位和个人共用入河排污口的责任主体为适用对象，规定加强监测、按规定开展监控和自动监测三项并列义务；任一已确定未履行且主体成立即触发违反。"
     scopeNote := "只判断共用排污口责任主体的监测义务；不判断“按照规定”所指具体技术规范、监测频次或自动监测联网要求，也不替代第277条排查整治职责。"
     assumptions := ["是否按规定履行由外部事实核定，不在模型内写死技术标准。"]
     externalFacts := ["是否为多个单位和个人共用入河排污口的责任主体、是否加强监测、是否按规定开展监控、是否按规定开展自动监测。"] },
   jointOutletBreach⟩

theorem jointOutletMonitoring_iff (f : JointOutletFacts) :
    jointOutletModel.expected f = .established ↔
      f.sharedOutletResponsibleSubject = .established ∧
        (f.strengthensMonitoring = .negated ∨
         f.conductsMonitoringAsRequired = .negated ∨
         f.conductsAutomaticMonitoringAsRequired = .negated) := by
  dsimp only [jointOutletModel, jointOutletBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 二、禁止向水体排放的物质与船舶清洗、放射性废水（第279条） -/

/-- 第279条第1款第一句明列的禁止排放液体；`other` 与 `unknown` 仅为分类状态。 -/
@[legal_model, legal_non_action] inductive LiquidKind where
  | oil
  | acid
  | alkali
  | highlyToxic
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未列入第279条第1款四项明列液体的其他物质"] LiquidKind.other
attribute [legal_auxiliary "液体类别尚未核定的证据状态"] LiquidKind.unknown

@[legal_model] def liquidKinds : LegalModel (List LiquidKind) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 279) "1"
        "禁止向水体排放油类、酸液、碱液、剧毒废液。禁止在水体清洗装贮过油类或者有毒有害污染物的车辆和容器。"
     methods := [.literal]
     conclusion := "第279条第1款第一句明列油类、酸液、碱液、剧毒废液四类禁止向水体排放的液体。"
     scopeNote := "只登记四项明列液体；其他物质是否受其他条款约束不在本模型。"
     externalFacts := ["拟排放液体属于油类、酸液、碱液、剧毒废液还是其他物质。"] },
   [.oil, .acid, .alkali, .highlyToxic]⟩

@[legal_model] def liquidKindMapping : LegalModel.EnumerationMapping liquidKinds :=
  { entries := [("油类", [.oil]), ("酸液", [.acid]), ("碱液", [.alkali]),
                ("剧毒废液", [.highlyToxic])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure Art279P1Facts where
  /-- 向水体排放液体。 -/
  dischargesIntoWaterBody : FactStatus
  /-- 被排放液体的类别。 -/
  liquid : LiquidKind
  /-- 在水体中清洗车辆或容器。 -/
  cleansInWaterBody : FactStatus
  /-- 清洗对象为车辆或者容器。 -/
  vehicleOrContainer : FactStatus
  /-- 车辆或容器装贮过油类。 -/
  storedOil : FactStatus
  /-- 车辆或容器装贮过有毒有害污染物。 -/
  storedToxicHarmfulPollutant : FactStatus

@[legal_model] def listedLiquidStatus (k : LiquidKind) : FactStatus :=
  match k with
  | .oil | .acid | .alkali | .highlyToxic => .established
  | .other => .negated
  | .unknown => .undetermined

@[legal_model] def prohibitedLiquidDischarge (f : Art279P1Facts) : FactStatus :=
  f.dischargesIntoWaterBody.and (listedLiquidStatus f.liquid)

@[legal_model] def prohibitedVehicleCleaning (f : Art279P1Facts) : FactStatus :=
  f.cleansInWaterBody.and
    (f.vehicleOrContainer.and (f.storedOil.or f.storedToxicHarmfulPollutant))

@[legal_model] structure Art279P1Result where
  prohibitedLiquidDischarge : FactStatus
  prohibitedVehicleCleaning : FactStatus

@[legal_model] def art279P1Model :
    LegalModel (Art279P1Facts → Art279P1Result) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 279) "1"
        "禁止向水体排放油类、酸液、碱液、剧毒废液。禁止在水体清洗装贮过油类或者有毒有害污染物的车辆和容器。"
     methods := [.literal]
     conclusion := "第279条第1款第一句禁止向水体排放油类、酸液、碱液、剧毒废液；第二句禁止在水体清洗装贮过油类或者有毒有害污染物的车辆和容器。两禁止均以相应排放或清洗行为及对象条件同时成立为要件。"
     scopeNote := "不把“有毒有害污染物”与第274条名录所列有毒有害水污染物等同；不判断车辆或容器是否属于船舶、清洗是否造成实际污染或第279条第2款放射性规则。"
     assumptions := ["液体类别由外部核定；其他类别不因本款四项禁止条款而当然免责。"]
     externalFacts := ["是否向水体排放液体及液体类别、是否在水体清洗车辆或容器、车辆或容器是否装贮过油类或有毒有害污染物。"] },
   fun f =>
     { prohibitedLiquidDischarge := prohibitedLiquidDischarge f
       prohibitedVehicleCleaning := prohibitedVehicleCleaning f }⟩

theorem art279P1_iff (f : Art279P1Facts) :
    let r := art279P1Model.expected f
    (r.prohibitedLiquidDischarge = .established ↔
      f.dischargesIntoWaterBody = .established ∧
        (f.liquid = .oil ∨ f.liquid = .acid ∨ f.liquid = .alkali ∨
          f.liquid = .highlyToxic)) ∧
    (r.prohibitedVehicleCleaning = .established ↔
      f.cleansInWaterBody = .established ∧ f.vehicleOrContainer = .established ∧
        (f.storedOil = .established ∨
          f.storedToxicHarmfulPollutant = .established)) := by
  rcases f with ⟨dis, kind, cleans, obj, oil, toxic⟩
  dsimp only [art279P1Model, prohibitedLiquidDischarge, listedLiquidStatus,
    prohibitedVehicleCleaning]
  refine ⟨?_, ?_⟩
  · cases kind <;> simp [FactStatus.and_eq_established_iff]
  · simp [FactStatus.and_eq_established_iff, or_established_iff]

@[legal_model] structure Art279P2Facts where
  /-- 向水体排放。 -/
  dischargesIntoWater : FactStatus
  /-- 向水体倾倒。 -/
  dumpsIntoWater : FactStatus
  /-- 排放、倾倒对象为放射性固体废物。 -/
  radioactiveSolidWaste : FactStatus
  /-- 排放、倾倒对象为含高放射性物质的废水。 -/
  highRadioactiveWastewater : FactStatus
  /-- 排放、倾倒对象为含中放射性物质的废水。 -/
  mediumRadioactiveWastewater : FactStatus
  /-- 排放对象为含低放射性物质的废水。 -/
  lowRadioactiveWastewater : FactStatus
  /-- 含低放射性物质的废水符合国家放射性污染防治规定和标准。 -/
  lowWastewaterMeetsRulesAndStandards : FactStatus

@[legal_model] def radioactiveDischargeProhibited (f : Art279P2Facts) : FactStatus :=
  (f.dischargesIntoWater.or f.dumpsIntoWater).and
    (f.radioactiveSolidWaste.or
      (f.highRadioactiveWastewater.or f.mediumRadioactiveWastewater))

@[legal_model] def lowRadioactiveComplianceBreach (f : Art279P2Facts) : FactStatus :=
  (f.dischargesIntoWater.and f.lowRadioactiveWastewater).and
    f.lowWastewaterMeetsRulesAndStandards.not

@[legal_model] structure Art279P2Result where
  radioactiveDischargeProhibited : FactStatus
  lowRadioactiveComplianceBreach : FactStatus

@[legal_model] def art279P2Model :
    LegalModel (Art279P2Facts → Art279P2Result) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 279) "2"
        "禁止向水体排放、倾倒放射性固体废物或者含有高放射性和中放射性物质的废水。向水体排放含低放射性物质的废水，应当符合国家有关放射性污染防治的规定和标准。"
     methods := [.literal]
     conclusion := "第279条第2款第一句禁止向水体排放、倾倒放射性固体废物以及含高放射性、中放射性物质的废水；第二句对向水体排放含低放射性物质的废水设符合国家放射性污染防治规定和标准的义务，义务不以倾倒方式触发。"
     scopeNote := "只区分高、中、低放射性废水及放射性固体废物在排放、倾倒下的规则；不判断放射性活度具体阈值、其他放射性污染防治条款或处罚。低放射性废水义务仅由“排放”触发，不由“倾倒”触发。"
     assumptions := ["高、中、低放射性及固体废物类别由外部核定；同一行为可能同时落入多项但模型分别输出。"]
     externalFacts := ["是否向水体排放或倾倒、对象是否为放射性固体废物或含高、中、低放射性物质的废水、低放射性废水是否符合国家规定和标准。"] },
   fun f =>
     { radioactiveDischargeProhibited := radioactiveDischargeProhibited f
       lowRadioactiveComplianceBreach := lowRadioactiveComplianceBreach f }⟩

theorem art279P2_iff (f : Art279P2Facts) :
    let r := art279P2Model.expected f
    (r.radioactiveDischargeProhibited = .established ↔
      (f.dischargesIntoWater = .established ∨ f.dumpsIntoWater = .established) ∧
        (f.radioactiveSolidWaste = .established ∨
          f.highRadioactiveWastewater = .established ∨
          f.mediumRadioactiveWastewater = .established)) ∧
    (r.lowRadioactiveComplianceBreach = .established ↔
      f.dischargesIntoWater = .established ∧
        f.lowRadioactiveWastewater = .established ∧
        f.lowWastewaterMeetsRulesAndStandards = .negated) := by
  simp [art279P2Model, radioactiveDischargeProhibited, lowRadioactiveComplianceBreach,
    FactStatus.and_eq_established_iff, or_established_iff, not_established_iff,
    and_assoc]

/-! ## 三、含热废水、含病原体污水与废渣（第280—282条） -/

/-- 第280条含热废水排放义务事实。 -/
@[legal_model] structure ThermalWastewaterFacts where
  /-- 向水体排放含热废水。 -/
  dischargesThermalWastewater : FactStatus
  /-- 已采取有效措施。 -/
  takesEffectiveMeasures : FactStatus
  /-- 水体的水温符合水生态环境质量标准。 -/
  waterTemperatureMeetsStandard : FactStatus
  /-- 未对珍稀濒危水生生物、水产资源造成危害。 -/
  avoidsHarmToProtectedSpeciesAndFisheries : FactStatus

@[legal_model] def thermalWastewaterBreach (f : ThermalWastewaterFacts) : FactStatus :=
  dutyBreach f.dischargesThermalWastewater
    [f.takesEffectiveMeasures, f.waterTemperatureMeetsStandard,
     f.avoidsHarmToProtectedSpeciesAndFisheries]

@[legal_model] def thermalWastewaterModel :
    LegalModel (ThermalWastewaterFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 280) "1"
        "向水体排放含热废水，应当采取有效措施，保证水体的水温符合水生态环境质量标准，避免对珍稀濒危水生生物、水产资源造成危害。"
     methods := [.literal]
     conclusion := "第280条以向水体排放含热废水为触发，规定采取有效措施、保证水温符合标准、避免对珍稀濒危水生生物和水产资源造成危害三项并列义务；任一已确定未履行即触发违反。"
     scopeNote := "只判断三项义务的履行状态；不判断“有效措施”的具体内容、水生态环境质量标准数值、排放温度或与渔业资源损害的其他法律责任。"
     assumptions := ["“避免造成危害”按原文并列义务建模为独立事实；实现方式留待外部核定。"]
     externalFacts := ["是否向水体排放含热废水、是否采取有效措施、水温是否符合水生态环境质量标准、是否避免对珍稀濒危水生生物和水产资源造成危害。"] },
   thermalWastewaterBreach⟩

theorem thermalWastewater_iff (f : ThermalWastewaterFacts) :
    thermalWastewaterModel.expected f = .established ↔
      f.dischargesThermalWastewater = .established ∧
        (f.takesEffectiveMeasures = .negated ∨
         f.waterTemperatureMeetsStandard = .negated ∨
         f.avoidsHarmToProtectedSpeciesAndFisheries = .negated) := by
  dsimp only [thermalWastewaterModel, thermalWastewaterBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-- 第281条含病原体污水排放义务事实。 -/
@[legal_model] structure PathogenSewageFacts where
  /-- 排放含病原体的污水。 -/
  dischargesPathogenSewage : FactStatus
  /-- 已经消毒处理。 -/
  disinfected : FactStatus
  /-- 符合国家相关标准。 -/
  meetsNationalStandard : FactStatus

@[legal_model] def pathogenSewageBreach (f : PathogenSewageFacts) : FactStatus :=
  dutyBreach f.dischargesPathogenSewage
    [f.disinfected, f.meetsNationalStandard]

@[legal_model] def pathogenSewageModel :
    LegalModel (PathogenSewageFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 281) "1"
        "含病原体的污水应当经过消毒处理，符合国家相关标准后，方可排放。"
     methods := [.literal]
     conclusion := "第281条以排放含病原体的污水为触发，要求同时经过消毒处理并符合国家相关标准；两项条件任一已确定未满足即触发违反。"
     scopeNote := "只判断消毒处理与符合国家相关标准两项条件；不判断病原体种类、具体消毒技术、标准数值或排放主体范围。"
     assumptions := ["消毒处理和标准符合性由外部事实核定。"]
     externalFacts := ["是否排放含病原体的污水、是否经过消毒处理、是否符合国家相关标准。"] },
   pathogenSewageBreach⟩

theorem pathogenSewage_iff (f : PathogenSewageFacts) :
    pathogenSewageModel.expected f = .established ↔
      f.dischargesPathogenSewage = .established ∧
        (f.disinfected = .negated ∨ f.meetsNationalStandard = .negated) := by
  dsimp only [pathogenSewageModel, pathogenSewageBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-- 第282条第1款禁止排放、倾倒的废弃物类别；`unknown` 表示类别未核定。 -/
@[legal_model, legal_non_action] inductive WasteKind where
  | industrialResidue
  | urbanGarbage
  | otherWaste
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "废弃物类别尚未核定的证据状态"] WasteKind.unknown

@[legal_model] def wasteKinds : LegalModel (List WasteKind) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 282) "1"
        "禁止向水体排放、倾倒工业废渣、城镇垃圾和其他废弃物。"
     methods := [.literal]
     conclusion := "第282条第1款明列工业废渣、城镇垃圾，并以“其他废弃物”保留开放类别。"
     scopeNote := "只登记工业废渣、城镇垃圾及其他废弃物的分类；其他废弃物是否成立留给外部核定。"
     externalFacts := ["拟排放或倾倒物属于工业废渣、城镇垃圾还是其他废弃物。"] },
   [.industrialResidue, .urbanGarbage, .otherWaste]⟩

@[legal_model] def wasteKindMapping : LegalModel.EnumerationMapping wasteKinds :=
  { entries := [("工业废渣", [.industrialResidue]), ("城镇垃圾", [.urbanGarbage]),
                ("其他废弃物", [.otherWaste])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure Art282P1Facts where
  /-- 向水体排放废弃物。 -/
  dischargesIntoWater : FactStatus
  /-- 向水体倾倒废弃物。 -/
  dumpsIntoWater : FactStatus
  /-- 废弃物类别。 -/
  wasteKind : WasteKind
  /-- 物质属于“其他废弃物”的外部核定。 -/
  otherWasteQualifies : FactStatus

@[legal_model] def wasteKindQualifies (k : WasteKind) (otherQualifies : FactStatus) : FactStatus :=
  match k with
  | .industrialResidue | .urbanGarbage => .established
  | .otherWaste => otherQualifies
  | .unknown => .undetermined

@[legal_model] def prohibitedWasteDisposal (f : Art282P1Facts) : FactStatus :=
  (f.dischargesIntoWater.or f.dumpsIntoWater).and
    (wasteKindQualifies f.wasteKind f.otherWasteQualifies)

@[legal_model] def art282P1Model : LegalModel (Art282P1Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 282) "1"
        "禁止向水体排放、倾倒工业废渣、城镇垃圾和其他废弃物。"
     methods := [.literal]
     conclusion := "第282条第1款禁止向水体排放、倾倒工业废渣、城镇垃圾和其他废弃物；工业废渣、城镇垃圾直接落入禁止，其他废弃物须经外部核定属于该开放类别。"
     scopeNote := "只判断第1款排放、倾倒废弃物禁令；不判断第282条第2款可溶性剧毒废渣、第3款存放场所义务或其他固体废物条款。"
     assumptions := ["废弃物类别由外部核定；“其他废弃物”不因未落入列举类别而当然不受禁止。"]
     externalFacts := ["是否向水体排放或倾倒、废弃物类别以及是否属于其他废弃物。"] },
   prohibitedWasteDisposal⟩

theorem art282P1_iff (f : Art282P1Facts) :
    art282P1Model.expected f = .established ↔
      (f.dischargesIntoWater = .established ∨ f.dumpsIntoWater = .established) ∧
        (f.wasteKind = .industrialResidue ∨ f.wasteKind = .urbanGarbage ∨
          (f.wasteKind = .otherWaste ∧ f.otherWasteQualifies = .established)) := by
  rcases f with ⟨dis, dump, kind, other⟩
  dsimp only [art282P1Model, prohibitedWasteDisposal, wasteKindQualifies]
  cases kind <;>
    simp [FactStatus.and_eq_established_iff, or_established_iff]

/-- 第282条第2款明列的可溶性剧毒废渣物质；开放“等”项另由外部事实核定。 -/
@[legal_model, legal_non_action] inductive ResidueSubstance where
  | mercury
  | cadmium
  | arsenic
  | chromium
  | lead
  | cyanide
  | yellowPhosphorus
  deriving DecidableEq, Repr

@[legal_model] def residueSubstances : LegalModel (List ResidueSubstance) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 282) "2"
        "禁止将含有汞、镉、砷、铬、铅、氰化物、黄磷等的可溶性剧毒废渣向水体排放、倾倒或者直接埋入地下。"
     methods := [.literal]
     conclusion := "第282条第2款明列汞、镉、砷、铬、铅、氰化物、黄磷等物质，并以“等”保留开放列举。"
     scopeNote := "只登记七项明列物质；“等”项其他物质由外部事实核定，不将列举视为封闭穷尽。"
     externalFacts := ["废渣是否含有汞、镉、砷、铬、铅、氰化物、黄磷或其他同类物质。"] },
   [.mercury, .cadmium, .arsenic, .chromium, .lead, .cyanide, .yellowPhosphorus]⟩

@[legal_model] def residueSubstanceMapping : LegalModel.EnumerationMapping residueSubstances :=
  { entries := [("汞", [.mercury]), ("镉", [.cadmium]), ("砷", [.arsenic]),
                ("铬", [.chromium]), ("铅", [.lead]), ("氰化物", [.cyanide]),
                ("黄磷", [.yellowPhosphorus])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def listedResiduePresent (xs : List ResidueSubstance) : FactStatus :=
  match xs with
  | [] => .negated
  | _ :: _ => .established

private theorem listedResiduePresent_iff (xs : List ResidueSubstance) :
    listedResiduePresent xs = .established ↔ xs ≠ [] := by
  cases xs with
  | nil => simp [listedResiduePresent]
  | cons _ _ => simp [listedResiduePresent]

@[legal_model] structure Art282P2Facts where
  /-- 属于含有明列物质或“等”项物质的可溶性剧毒废渣。 -/
  solubleHighlyToxicResidue : FactStatus
  /-- 废渣所含第2款明列物质。 -/
  residueSubstances : List ResidueSubstance
  /-- 废渣含有“等”项其他可溶性剧毒物质。 -/
  otherQualifyingSubstance : FactStatus
  /-- 向水体排放。 -/
  dischargesIntoWater : FactStatus
  /-- 向水体倾倒。 -/
  dumpsIntoWater : FactStatus
  /-- 直接埋入地下。 -/
  directlyBuriesUnderground : FactStatus

@[legal_model] def toxicResidueQualifies (f : Art282P2Facts) : FactStatus :=
  f.solubleHighlyToxicResidue.and
    ((listedResiduePresent f.residueSubstances).or f.otherQualifyingSubstance)

@[legal_model] def prohibitedToxicResidueDisposal (f : Art282P2Facts) : FactStatus :=
  ((f.dischargesIntoWater.or f.dumpsIntoWater).or f.directlyBuriesUnderground).and
    (toxicResidueQualifies f)

@[legal_model] def art282P2Model : LegalModel (Art282P2Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 282) "2"
        "禁止将含有汞、镉、砷、铬、铅、氰化物、黄磷等的可溶性剧毒废渣向水体排放、倾倒或者直接埋入地下。"
     methods := [.literal]
     conclusion := "第282条第2款禁止将含有汞、镉、砷、铬、铅、氰化物、黄磷等物质的可溶性剧毒废渣向水体排放、倾倒或者直接埋入地下；禁止对象须同时具备可溶性剧毒废渣属性与所列或“等”项物质条件。"
     scopeNote := "只判断第2款对可溶性剧毒废渣的三类处置禁令；不判断“可溶性剧毒废渣”的具体鉴别标准、第3款存放场所义务或其他危险废物条款。"
     assumptions := ["明列物质由列表记录，含任一明列物质即视为满足其一；“等”项由外部事实核定。"]
     externalFacts := ["废渣是否属于可溶性剧毒废渣、是否含有明列物质或其他同类物质、是否排放、倾倒或直接埋入地下。"] },
   prohibitedToxicResidueDisposal⟩

theorem art282P2_iff (f : Art282P2Facts) :
    art282P2Model.expected f = .established ↔
      (f.dischargesIntoWater = .established ∨ f.dumpsIntoWater = .established ∨
        f.directlyBuriesUnderground = .established) ∧
      f.solubleHighlyToxicResidue = .established ∧
      (f.residueSubstances ≠ [] ∨ f.otherQualifyingSubstance = .established) := by
  dsimp only [art282P2Model, prohibitedToxicResidueDisposal, toxicResidueQualifies]
  simp [FactStatus.and_eq_established_iff, or_established_iff, listedResiduePresent_iff,
    or_assoc]

@[legal_model] structure Art282P3Facts where
  /-- 场所存放可溶性剧毒废渣。 -/
  storesSolubleHighlyToxicResidue : FactStatus
  /-- 已采取防水措施。 -/
  waterproofMeasures : FactStatus
  /-- 已采取防渗漏措施。 -/
  seepageProofMeasures : FactStatus
  /-- 已采取防流失措施。 -/
  lossPreventionMeasures : FactStatus

@[legal_model] def toxicResidueStorageBreach (f : Art282P3Facts) : FactStatus :=
  dutyBreach f.storesSolubleHighlyToxicResidue
    [f.waterproofMeasures, f.seepageProofMeasures, f.lossPreventionMeasures]

@[legal_model] def art282P3Model : LegalModel (Art282P3Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 282) "3"
        "存放可溶性剧毒废渣的场所，应当采取防水、防渗漏、防流失的措施。"
     methods := [.literal]
     conclusion := "第282条第3款以存放可溶性剧毒废渣的场所为触发，规定防水、防渗漏、防流失三项并列措施；任一已确定未采取即触发违反。"
     scopeNote := "只判断存放场所三项措施义务；不判断场所建设标准、堆放结构或第2款处置禁令。"
     assumptions := ["措施实施情况由外部事实核定。"]
     externalFacts := ["场所是否存放可溶性剧毒废渣、是否采取防水、防渗漏、防流失措施。"] },
   toxicResidueStorageBreach⟩

theorem art282P3_iff (f : Art282P3Facts) :
    art282P3Model.expected f = .established ↔
      f.storesSolubleHighlyToxicResidue = .established ∧
        (f.waterproofMeasures = .negated ∨ f.seepageProofMeasures = .negated ∨
          f.lossPreventionMeasures = .negated) := by
  dsimp only [art282P3Model, toxicResidueStorageBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 四、黑臭水体治理（第283条） -/

@[legal_model] structure BlackOdorousWaterFacts where
  /-- 主体属于地方各级人民政府。 -/
  localGovernmentQualifies : FactStatus
  /-- 已组织开展本行政区域黑臭水体调查和治理工作。 -/
  organizesInvestigationAndTreatment : FactStatus
  /-- 已建立健全长效机制。 -/
  establishesLongTermMechanism : FactStatus
  /-- 已制定公布黑臭水体清单。 -/
  publishesList : FactStatus
  /-- 已科学制定黑臭水体治理方案。 -/
  formulatesTreatmentPlan : FactStatus
  /-- 已系统推进黑臭水体整治。 -/
  systematicallyPromotesRemediation : FactStatus
  /-- 已防止水体返黑返臭。 -/
  preventsReturn : FactStatus

@[legal_model] def blackOdorousWaterBreach (f : BlackOdorousWaterFacts) : FactStatus :=
  dutyBreach f.localGovernmentQualifies
    [f.organizesInvestigationAndTreatment, f.establishesLongTermMechanism,
     f.publishesList, f.formulatesTreatmentPlan,
     f.systematicallyPromotesRemediation, f.preventsReturn]

@[legal_model] def blackOdorousWaterModel :
    LegalModel (BlackOdorousWaterFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 283) "1"
        "地方各级人民政府应当组织开展本行政区域的黑臭水体调查和治理工作，建立健全长效机制，制定公布黑臭水体清单，科学制定黑臭水体治理方案，系统推进黑臭水体整治，防止水体返黑返臭。"
     methods := [.literal]
     conclusion := "第283条以地方各级人民政府为义务主体，规定组织开展调查治理、建立健全长效机制、制定公布清单、科学制定治理方案、系统推进整治、防止返黑返臭六项并列职责；任一已确定未履行即触发违反。"
     scopeNote := "只判断六项职责的履行状态；不判断黑臭水体认定标准、清单范围、治理方案科学性、长效机制具体内容或“各级”是否包含特定层级。"
     assumptions := ["“防止返黑返臭”按持续职责外部核定履行状态，不转化为具体数值指标。"]
     externalFacts := ["主体是否为地方各级人民政府、六项职责各自履行情况。"] },
   blackOdorousWaterBreach⟩

theorem blackOdorousWater_iff (f : BlackOdorousWaterFacts) :
    blackOdorousWaterModel.expected f = .established ↔
      f.localGovernmentQualifies = .established ∧
        (f.organizesInvestigationAndTreatment = .negated ∨
         f.establishesLongTermMechanism = .negated ∨
         f.publishesList = .negated ∨
         f.formulatesTreatmentPlan = .negated ∨
         f.systematicallyPromotesRemediation = .negated ∨
         f.preventsReturn = .negated) := by
  dsimp only [blackOdorousWaterModel, blackOdorousWaterBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 五、地下水调查评价与重点区管理（第284条、第285条） -/

@[legal_model] structure GroundwaterSurveyFacts where
  /-- 主体属于县级以上人民政府。 -/
  countyLevelOrAboveGovernment : FactStatus
  /-- 已组织有关部门开展地下水状况调查评价。 -/
  organizedSurveyEvaluation : FactStatus
  /-- 已包含地下水资源调查评价。 -/
  groundwaterResourcesEvaluation : FactStatus
  /-- 已包含地下水污染调查评价。 -/
  groundwaterPollutionEvaluation : FactStatus
  /-- 已包含水文地质勘查评价。 -/
  hydrogeologicalSurveyEvaluation : FactStatus
  /-- 已包含“等”项其他调查评价内容。 -/
  otherSurveyEvaluation : FactStatus
  /-- 地下水状况调查评价结论已经形成。 -/
  conclusionExists : FactStatus
  /-- 已依法向社会公开调查评价结论。 -/
  disclosedToSociety : FactStatus

@[legal_model] def groundwaterSurveyDutyBreach (f : GroundwaterSurveyFacts) : FactStatus :=
  dutyBreach f.countyLevelOrAboveGovernment
    [f.organizedSurveyEvaluation, f.groundwaterResourcesEvaluation,
     f.groundwaterPollutionEvaluation, f.hydrogeologicalSurveyEvaluation,
     f.otherSurveyEvaluation]

@[legal_model] def groundwaterConclusionDisclosureBreach
    (f : GroundwaterSurveyFacts) : FactStatus :=
  dutyBreach f.conclusionExists [f.disclosedToSociety]

@[legal_model] structure GroundwaterSurveyResult where
  surveyEvaluationBreach : FactStatus
  disclosureBreach : FactStatus

@[legal_model] def groundwaterSurveyModel :
    LegalModel (GroundwaterSurveyFacts → GroundwaterSurveyResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 284) "1"
        "县级以上人民政府应当组织水行政、自然资源、生态环境等有关部门开展地下水状况调查评价，包括地下水资源调查评价、地下水污染调查评价和水文地质勘查评价等。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 284) "2"
          "地下水状况调查评价结论是编制地下水保护利用和污染防治等规划以及管理地下水的重要依据，应当依法向社会公开。",
         .relatedProvision, "同版第284条第2款规定调查评价结论的重要依据地位与依法向社会公开义务。"⟩]
     conclusion := "第284条第1款要求县级以上人民政府组织有关部门开展地下水状况调查评价，包含地下水资源、地下水污染、水文地质勘查和其他“等”项；第2款规定形成结论后应依法向社会公开。第2款“重要依据”为规范地位，不单独转写为可违反的行为义务。"
     scopeNote := "只判断调查评价内容和结论公开义务；不判断“等”项部门与内容的具体范围、公开时限和方式、规划编制程序或未公开的救济。"
     assumptions := ["调查评价是否形成结论由外部事实核定；公开义务以结论存在为触发。"]
     externalFacts := ["主体是否为县级以上人民政府、调查评价内容各项是否完成、结论是否形成、是否依法向社会公开。"] },
   fun f =>
     { surveyEvaluationBreach := groundwaterSurveyDutyBreach f
       disclosureBreach := groundwaterConclusionDisclosureBreach f }⟩

theorem groundwaterSurvey_iff (f : GroundwaterSurveyFacts) :
    let r := groundwaterSurveyModel.expected f
    (r.surveyEvaluationBreach = .established ↔
      f.countyLevelOrAboveGovernment = .established ∧
        (f.organizedSurveyEvaluation = .negated ∨
         f.groundwaterResourcesEvaluation = .negated ∨
         f.groundwaterPollutionEvaluation = .negated ∨
         f.hydrogeologicalSurveyEvaluation = .negated ∨
         f.otherSurveyEvaluation = .negated)) ∧
    (r.disclosureBreach = .established ↔
      f.conclusionExists = .established ∧ f.disclosedToSociety = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [groundwaterSurveyModel, groundwaterSurveyDutyBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [groundwaterSurveyModel, groundwaterConclusionDisclosureBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

@[legal_model] structure KeyZoneFacts where
  /-- 主体属于国务院生态环境主管部门及其会同部门。 -/
  stateCouncilEcologyDeptQualifies : FactStatus
  /-- 已指导全国地下水污染防治重点区划定工作。 -/
  nationalGuidancePerformed : FactStatus
  /-- 主体属于省级人民政府生态环境主管部门及其会同部门。 -/
  provincialEcologyDeptQualifies : FactStatus
  /-- 根据本行政区域地下水污染防治需要应当划定重点区。 -/
  provincialNeedEstablished : FactStatus
  /-- 已划定地下水污染防治重点区。 -/
  designatedKeyZone : FactStatus
  /-- 已明确环境准入管理要求。 -/
  environmentalAccessRequirements : FactStatus
  /-- 已明确隐患排查管理要求。 -/
  hiddenDangerInvestigationRequirements : FactStatus
  /-- 已明确风险管控管理要求。 -/
  riskControlRequirements : FactStatus
  /-- 已明确“等”项其他管理要求。 -/
  otherManagementRequirements : FactStatus

@[legal_model] def nationalKeyZoneGuidanceBreach (f : KeyZoneFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDeptQualifies [f.nationalGuidancePerformed]

@[legal_model] def provincialKeyZoneDesignationBreach (f : KeyZoneFacts) : FactStatus :=
  dutyBreach (f.provincialEcologyDeptQualifies.and f.provincialNeedEstablished)
    [f.designatedKeyZone]

@[legal_model] def provincialKeyZoneRequirementsBreach (f : KeyZoneFacts) : FactStatus :=
  dutyBreach f.designatedKeyZone
    [f.environmentalAccessRequirements, f.hiddenDangerInvestigationRequirements,
     f.riskControlRequirements, f.otherManagementRequirements]

@[legal_model] structure KeyZoneResult where
  nationalGuidanceBreach : FactStatus
  provincialDesignationBreach : FactStatus
  provincialRequirementsBreach : FactStatus

@[legal_model] def keyZoneModel : LegalModel (KeyZoneFacts → KeyZoneResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 285) "1"
        "国务院生态环境主管部门会同国务院水行政、自然资源等有关部门，指导全国地下水污染防治重点区划定工作。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 285) "2"
          "省级人民政府生态环境主管部门会同水行政、自然资源等有关部门，根据本行政区域地下水污染防治的需要，划定地下水污染防治重点区，明确环境准入、隐患排查、风险管控等管理要求。",
         .relatedProvision, "同版第285条第2款规定省级部门划定重点区并明确管理要求的职责。"⟩]
     conclusion := "第285条第1款由国务院生态环境主管部门会同有关部门指导全国重点区划定工作；第2款由省级人民政府生态环境主管部门会同有关部门根据本行政区域需要划定重点区，并明确环境准入、隐患排查、风险管控等管理要求。省级划定以“根据需要”为外部触发条件，管理要求以重点区已经划定为触发。"
     scopeNote := "只判断国家指导、省级划定与省级管理要求三类职责的履行状态；不判断“根据需要”的判断标准、会同部门具体范围、重点区边界或上位规划。"
     assumptions := ["国家指导按持续职责外部核定；“等”项管理要求由外部事实核定。"]
     externalFacts := ["主体是否属于相应主管部门、国家指导是否履行、本行政区域是否需要划定重点区、是否划定重点区、各项管理要求是否明确。"] },
   fun f =>
     { nationalGuidanceBreach := nationalKeyZoneGuidanceBreach f
       provincialDesignationBreach := provincialKeyZoneDesignationBreach f
       provincialRequirementsBreach := provincialKeyZoneRequirementsBreach f }⟩

theorem keyZoneManagement_iff (f : KeyZoneFacts) :
    let r := keyZoneModel.expected f
    (r.nationalGuidanceBreach = .established ↔
      f.stateCouncilEcologyDeptQualifies = .established ∧
        f.nationalGuidancePerformed = .negated) ∧
    (r.provincialDesignationBreach = .established ↔
      f.provincialEcologyDeptQualifies = .established ∧
        f.provincialNeedEstablished = .established ∧
        f.designatedKeyZone = .negated) ∧
    (r.provincialRequirementsBreach = .established ↔
      f.designatedKeyZone = .established ∧
        (f.environmentalAccessRequirements = .negated ∨
         f.hiddenDangerInvestigationRequirements = .negated ∨
         f.riskControlRequirements = .negated ∨
         f.otherManagementRequirements = .negated)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [keyZoneModel, nationalKeyZoneGuidanceBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [keyZoneModel, provincialKeyZoneDesignationBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · dsimp only [keyZoneModel, provincialKeyZoneRequirementsBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 六、地下水禁建、防渗监测与分层开采（第286—288条） -/

@[legal_model] structure GroundwaterConstructionFacts where
  /-- 位于泉域保护范围。 -/
  inSpringProtectionArea : FactStatus
  /-- 位于岩溶强发育、存在较多落水洞和岩溶漏斗的区域。 -/
  inKarstStrongAreaWithSinkholes : FactStatus
  /-- 新建建设项目。 -/
  newConstruction : FactStatus
  /-- 改建建设项目。 -/
  alteration : FactStatus
  /-- 扩建建设项目。 -/
  expansion : FactStatus
  /-- 建设项目可能造成地下水污染。 -/
  mayCauseGroundwaterPollution : FactStatus

@[legal_model] def sensitiveGroundwaterArea (f : GroundwaterConstructionFacts) : FactStatus :=
  f.inSpringProtectionArea.or f.inKarstStrongAreaWithSinkholes

@[legal_model] def listedConstructionAct (f : GroundwaterConstructionFacts) : FactStatus :=
  (f.newConstruction.or f.alteration).or f.expansion

@[legal_model] def groundwaterConstructionProhibited
    (f : GroundwaterConstructionFacts) : FactStatus :=
  (sensitiveGroundwaterArea f).and
    ((listedConstructionAct f).and f.mayCauseGroundwaterPollution)

@[legal_model] def groundwaterConstructionModel :
    LegalModel (GroundwaterConstructionFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 286) "1"
        "在泉域保护范围以及岩溶强发育、存在较多落水洞和岩溶漏斗的区域，不得新建、改建、扩建可能造成地下水污染的建设项目。"
     methods := [.literal]
     conclusion := "第286条禁止在泉域保护范围以及岩溶强发育、存在较多落水洞和岩溶漏斗的区域新建、改建、扩建可能造成地下水污染的建设项目；地域要件、三类建设行为与可能造成污染要件须同时成立。"
     scopeNote := "只判断第286条禁止状态；不判断“可能造成地下水污染”的具体预测方法、“岩溶强发育”“较多”的数量标准、项目其他许可或第287条防渗义务。"
     assumptions := ["两类地域按择一落入建模；建设行为与污染可能性由外部事实核定。"]
     externalFacts := ["是否位于泉域保护范围或所列岩溶区域、是否属于新建、改建、扩建、项目是否可能造成地下水污染。"] },
   groundwaterConstructionProhibited⟩

theorem groundwaterConstructionBan_iff (f : GroundwaterConstructionFacts) :
    groundwaterConstructionModel.expected f = .established ↔
      (f.inSpringProtectionArea = .established ∨
        f.inKarstStrongAreaWithSinkholes = .established) ∧
        (f.newConstruction = .established ∨ f.alteration = .established ∨
          f.expansion = .established) ∧
          f.mayCauseGroundwaterPollution = .established := by
  dsimp only [groundwaterConstructionModel, groundwaterConstructionProhibited,
    sensitiveGroundwaterArea, listedConstructionAct]
  simp [FactStatus.and_eq_established_iff, or_established_iff, or_assoc]

/-- 第287条第1款列举的防渗漏义务场所类别；`other` 与 `unknown` 为补充状态。 -/
@[legal_model, legal_non_action] inductive SeepageSiteType where
  | chemicalParkOrProject
  | miningArea
  | tailingsPond
  | hazardousWasteDisposalSite
  | landfill
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第287条第1款“等”字所涵盖的其他场所类别"] SeepageSiteType.other
attribute [legal_auxiliary "场所类别尚未核定的证据状态"] SeepageSiteType.unknown

@[legal_model] def seepageSiteTypes : LegalModel (List SeepageSiteType) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 287) "1"
        "化工园区和化工项目、矿山开采区、尾矿库、危险废物处置场、垃圾填埋场等的运营、管理单位，应当采取防渗漏等措施，并建设地下水水质监测井进行监测，防止地下水污染。"
     methods := [.literal]
     conclusion := "第287条第1款列举化工园区和化工项目、矿山开采区、尾矿库、危险废物处置场、垃圾填埋场等场所的运营、管理单位。"
     scopeNote := "只登记五项明列场所；“等”项其他场所由外部事实核定，不将列举视为封闭。"
     externalFacts := ["场所是否属于前列五项或“等”项其他应防渗漏场所。"] },
   [.chemicalParkOrProject, .miningArea, .tailingsPond,
     .hazardousWasteDisposalSite, .landfill]⟩

@[legal_model] def seepageSiteTypeMapping : LegalModel.EnumerationMapping seepageSiteTypes :=
  { entries :=
      [("化工园区和化工项目", [.chemicalParkOrProject]),
       ("矿山开采区", [.miningArea]), ("尾矿库", [.tailingsPond]),
       ("危险废物处置场", [.hazardousWasteDisposalSite]),
       ("垃圾填埋场", [.landfill])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def seepageSiteQualifies (k : SeepageSiteType)
    (otherQualifies : FactStatus) : FactStatus :=
  match k with
  | .chemicalParkOrProject | .miningArea | .tailingsPond
  | .hazardousWasteDisposalSite | .landfill => .established
  | .other => otherQualifies
  | .unknown => .undetermined

@[legal_model] structure Art287P1Facts where
  /-- 场所类别。 -/
  siteType : SeepageSiteType
  /-- 属于“等”项其他场所的外部核定。 -/
  otherSiteQualifies : FactStatus
  /-- 主体属于场所运营、管理单位。 -/
  operatorOrManager : FactStatus
  /-- 已采取防渗漏等措施。 -/
  antiSeepageMeasures : FactStatus
  /-- 已建设地下水水质监测井。 -/
  monitoringWellsBuilt : FactStatus
  /-- 已进行地下水水质监测。 -/
  groundwaterMonitoringConducted : FactStatus
  /-- 已防止地下水污染。 -/
  preventsGroundwaterPollution : FactStatus

@[legal_model] def seepageFacilityBreach (f : Art287P1Facts) : FactStatus :=
  let trigger := f.operatorOrManager.and
    (seepageSiteQualifies f.siteType f.otherSiteQualifies)
  dutyBreach trigger
    [f.antiSeepageMeasures, f.monitoringWellsBuilt,
     f.groundwaterMonitoringConducted, f.preventsGroundwaterPollution]

@[legal_model] def art287P1Model : LegalModel (Art287P1Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 287) "1"
        "化工园区和化工项目、矿山开采区、尾矿库、危险废物处置场、垃圾填埋场等的运营、管理单位，应当采取防渗漏等措施，并建设地下水水质监测井进行监测，防止地下水污染。"
     methods := [.literal]
     conclusion := "第287条第1款以明列五类及其他“等”项场所的运营、管理单位为义务主体，要求采取防渗漏等措施、建设地下水水质监测井、进行监测并防止地下水污染；任一已确定未履行且主体与场所要件成立即触发违反。"
     scopeNote := "只判断第1款运营、管理单位义务；不判断“其他有效措施”外的具体技术标准、监测井密度、监测频次或第287条第2、3款规则。"
     assumptions := ["“等”项场所由外部事实核定；防渗、建井、监测与防止污染分别作为义务事实核定。"]
     externalFacts := ["场所类别、是否属于“等”项场所、是否属于运营管理单位、防渗漏措施、监测井建设、水质监测与防止污染情况。"] },
   seepageFacilityBreach⟩

theorem art287P1_iff (f : Art287P1Facts) :
    art287P1Model.expected f = .established ↔
      f.operatorOrManager = .established ∧
      (seepageSiteQualifies f.siteType f.otherSiteQualifies) = .established ∧
        (f.antiSeepageMeasures = .negated ∨ f.monitoringWellsBuilt = .negated ∨
         f.groundwaterMonitoringConducted = .negated ∨
         f.preventsGroundwaterPollution = .negated) := by
  dsimp only [art287P1Model, seepageFacilityBreach]
  rw [dutyBreach_iff]
  simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
    List.not_mem_nil, or_false]

@[legal_model] structure Art287P2Facts where
  /-- 主体属于加油站、采油厂等拥有地下油罐的运营者。 -/
  undergroundOilTankOperator : FactStatus
  /-- 已使用双层罐或者采取建造防渗池等其他有效措施。 -/
  doubleLayerTankOrEquivalentMeasure : FactStatus
  /-- 已进行防渗漏监测。 -/
  seepageMonitoringConducted : FactStatus
  /-- 已防止地下水污染。 -/
  preventsGroundwaterPollution : FactStatus

@[legal_model] def undergroundOilTankBreach (f : Art287P2Facts) : FactStatus :=
  dutyBreach f.undergroundOilTankOperator
    [f.doubleLayerTankOrEquivalentMeasure, f.seepageMonitoringConducted,
     f.preventsGroundwaterPollution]

@[legal_model] def art287P2Model : LegalModel (Art287P2Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 287) "2"
        "加油站、采油厂等的地下油罐应当使用双层罐或者采取建造防渗池等其他有效措施，并进行防渗漏监测，防止地下水污染。"
     methods := [.literal]
     conclusion := "第287条第2款以加油站、采油厂等地下油罐为对象，要求使用双层罐或者采取建造防渗池等其他有效措施、进行防渗漏监测并防止地下水污染；任一已确定未履行即触发违反。"
     scopeNote := "只判断第2款地下油罐三项义务；不判断“等”项主体范围、双层罐或防渗池的技术规范、其他有效措施等价性判断或第1、3款规则。"
     assumptions := ["双层罐与建造防渗池等其他有效措施作为同一替代要件的外部事实核定。"]
     externalFacts := ["主体是否为加油站、采油厂等地下油罐运营者、是否使用双层罐或采取等效措施、是否进行防渗漏监测、是否防止地下水污染。"] },
   undergroundOilTankBreach⟩

theorem art287P2_iff (f : Art287P2Facts) :
    art287P2Model.expected f = .established ↔
      f.undergroundOilTankOperator = .established ∧
        (f.doubleLayerTankOrEquivalentMeasure = .negated ∨
         f.seepageMonitoringConducted = .negated ∨
         f.preventsGroundwaterPollution = .negated) := by
  dsimp only [art287P2Model, undergroundOilTankBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-- 第287条第3款禁止以无防渗漏措施沟渠、坑塘输送或贮存的物质类别。 -/
@[legal_model, legal_non_action] inductive UnlinedContent where
  | toxicHarmfulWastewater
  | pathogenSewage
  | otherWaste
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "所输送或贮存物质类别尚未核定的证据状态"] UnlinedContent.unknown

@[legal_model] def unlinedContents : LegalModel (List UnlinedContent) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 287) "3"
        "禁止利用无防渗漏措施的沟渠、坑塘等输送或者贮存含有毒有害污染物的废水、含病原体的污水和其他废弃物。"
     methods := [.literal]
     conclusion := "第287条第3款明列含有毒有害污染物的废水、含病原体的污水和其他废弃物三类禁止以无防渗漏措施沟渠、坑塘等输送或贮存的物质。"
     scopeNote := "只登记三类物质；其他废弃物是否成立由外部核定。"
     externalFacts := ["所输送或贮存物质属于含毒有害污染物废水、含病原体污水还是其他废弃物。"] },
   [.toxicHarmfulWastewater, .pathogenSewage, .otherWaste]⟩

@[legal_model] def unlinedContentMapping : LegalModel.EnumerationMapping unlinedContents :=
  { entries := [("含有毒有害污染物的废水", [.toxicHarmfulWastewater]),
                ("含病原体的污水", [.pathogenSewage]),
                ("其他废弃物", [.otherWaste])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def unlinedContentQualifies (k : UnlinedContent)
    (otherQualifies : FactStatus) : FactStatus :=
  match k with
  | .toxicHarmfulWastewater | .pathogenSewage => .established
  | .otherWaste => otherQualifies
  | .unknown => .undetermined

@[legal_model] structure Art287P3Facts where
  /-- 利用无防渗漏措施的沟渠、坑塘等输送或者贮存物质。 -/
  usesUnlinedDitchOrPit : FactStatus
  /-- 所输送或贮存物质类别。 -/
  content : UnlinedContent
  /-- 属于“其他废弃物”的外部核定。 -/
  otherWasteQualifies : FactStatus

@[legal_model] def unlinedDitchProhibited (f : Art287P3Facts) : FactStatus :=
  f.usesUnlinedDitchOrPit.and
    (unlinedContentQualifies f.content f.otherWasteQualifies)

@[legal_model] def art287P3Model : LegalModel (Art287P3Facts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 287) "3"
        "禁止利用无防渗漏措施的沟渠、坑塘等输送或者贮存含有毒有害污染物的废水、含病原体的污水和其他废弃物。"
     methods := [.literal]
     conclusion := "第287条第3款禁止利用无防渗漏措施的沟渠、坑塘等输送或者贮存含有毒有害污染物的废水、含病原体的污水和其他废弃物；须同时具备无防渗漏措施沟渠、坑塘等利用行为与所列物质条件。"
     scopeNote := "只判断第3款禁止状态；不判断“其他废弃物”具体范围、沟渠、坑塘等是否属于人工或自然设施、与第287条第1、2款义务的竞合或处罚。"
     assumptions := ["物质类别由外部核定；“其他废弃物”不因未落入前两类而当然不受禁止。"]
     externalFacts := ["是否利用无防渗漏措施的沟渠、坑塘等输送或贮存、物质类别以及是否属于其他废弃物。"] },
   unlinedDitchProhibited⟩

theorem art287P3_iff (f : Art287P3Facts) :
    art287P3Model.expected f = .established ↔
      f.usesUnlinedDitchOrPit = .established ∧
        (f.content = .toxicHarmfulWastewater ∨ f.content = .pathogenSewage ∨
          (f.content = .otherWaste ∧ f.otherWasteQualifies = .established)) := by
  rcases f with ⟨uses, content, other⟩
  dsimp only [art287P3Model, unlinedDitchProhibited, unlinedContentQualifies]
  cases content <;> simp [FactStatus.and_eq_established_iff]

@[legal_model] structure MultilayerAquiferFacts where
  /-- 开采或者回灌多层含水层地下水。 -/
  multilayerExtractionOrRecharge : FactStatus
  /-- 已防止串层污染。 -/
  preventsCrossLayerPollution : FactStatus
  /-- 存在多层地下水。 -/
  multilayerGroundwater : FactStatus
  /-- 含水层水质差异大。 -/
  waterQualityDifferenceLarge : FactStatus
  /-- 已分层开采。 -/
  layeredExtraction : FactStatus
  /-- 存在已受污染的潜水。 -/
  pollutedPhreaticWater : FactStatus
  /-- 存在已受污染的承压水。 -/
  pollutedConfinedWater : FactStatus
  /-- 实施混合开采。 -/
  mixedExtraction : FactStatus

@[legal_model] def crossLayerPollutionBreach (f : MultilayerAquiferFacts) : FactStatus :=
  dutyBreach f.multilayerExtractionOrRecharge [f.preventsCrossLayerPollution]

@[legal_model] def layeredExtractionBreach (f : MultilayerAquiferFacts) : FactStatus :=
  dutyBreach (f.multilayerGroundwater.and f.waterQualityDifferenceLarge)
    [f.layeredExtraction]

/-- 读法A：“已受污染的潜水和承压水”指潜水和承压水均受污染。 -/
@[legal_model] def mixedExtractionProhibitedA (f : MultilayerAquiferFacts) : FactStatus :=
  (f.pollutedPhreaticWater.and f.pollutedConfinedWater).and f.mixedExtraction

/-- 读法B：“已受污染的潜水和承压水”指任一潜水或承压水受污染即落入。 -/
@[legal_model] def mixedExtractionProhibitedB (f : MultilayerAquiferFacts) : FactStatus :=
  (f.pollutedPhreaticWater.or f.pollutedConfinedWater).and f.mixedExtraction

@[legal_model] def mixedExtractionProhibitedConsensus
    (f : MultilayerAquiferFacts) : FactStatus :=
  consensus (mixedExtractionProhibitedA f) (mixedExtractionProhibitedB f)

@[legal_model] structure MultilayerAquiferResult where
  crossLayerBreach : FactStatus
  layeredExtractionBreach : FactStatus
  mixedExtractionProhibited : FactStatus

@[legal_model] def art288ReadingAModel :
    LegalModel (MultilayerAquiferFacts → MultilayerAquiferResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "2"
        "多层地下水的含水层水质差异大的，应当分层开采；对已受污染的潜水和承压水，不得混合开采。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "1"
          "多层含水层开采、回灌地下水应当防止串层污染。",
         .relatedProvision, "同版第288条第1款对多层含水层开采、回灌设防止串层污染义务。"⟩]
     conclusion := "读法A：第2款“对已受污染的潜水和承压水，不得混合开采”以潜水和承压水均已受污染且实施混合开采为禁止要件；第1款另设防止串层污染义务，水质差异大时设分层开采义务。"
     scopeNote := "与读法B并列，不预设优先；只核第288条，不判断地下水污染认定标准、混合开采技术或处罚。"
     assumptions := ["多层地下水、水质差异大及污染状态均由外部事实核定。"]
     externalFacts := ["是否开采或回灌多层含水层、是否防止串层污染、是否多层地下水、水质差异是否大、是否分层开采、潜水与承压水是否受污染、是否混合开采。"] },
   fun f =>
     { crossLayerBreach := crossLayerPollutionBreach f
       layeredExtractionBreach := layeredExtractionBreach f
       mixedExtractionProhibited := mixedExtractionProhibitedA f }⟩

@[legal_model] def art288ReadingBModel :
    LegalModel (MultilayerAquiferFacts → MultilayerAquiferResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "2"
        "多层地下水的含水层水质差异大的，应当分层开采；对已受污染的潜水和承压水，不得混合开采。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "1"
          "多层含水层开采、回灌地下水应当防止串层污染。",
         .relatedProvision, "同版第288条第1款对多层含水层开采、回灌设防止串层污染义务。"⟩]
     conclusion := "读法B：第2款“对已受污染的潜水和承压水，不得混合开采”以潜水或承压水任一受污染且实施混合开采为禁止要件；第1款另设防止串层污染义务，水质差异大时设分层开采义务。"
     scopeNote := "与读法A并列，不预设优先；只核第288条，不判断地下水污染认定标准、混合开采技术或处罚。"
     assumptions := ["多层地下水、水质差异大及污染状态均由外部事实核定。"]
     externalFacts := ["是否开采或回灌多层含水层、是否防止串层污染、是否多层地下水、水质差异是否大、是否分层开采、潜水与承压水是否受污染、是否混合开采。"] },
   fun f =>
     { crossLayerBreach := crossLayerPollutionBreach f
       layeredExtractionBreach := layeredExtractionBreach f
       mixedExtractionProhibited := mixedExtractionProhibitedB f }⟩

@[legal_model] def art288ConsensusModel :
    LegalModel (MultilayerAquiferFacts → MultilayerAquiferResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "2"
        "多层地下水的含水层水质差异大的，应当分层开采；对已受污染的潜水和承压水，不得混合开采。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨art288ReadingAModel.reading.source, .relatedProvision,
         "读法A：潜水和承压水均受污染才落入禁止。"⟩,
        ⟨art288ReadingBModel.reading.source, .relatedProvision,
         "读法B：潜水或承压水任一受污染即落入禁止。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 288) "1"
          "多层含水层开采、回灌地下水应当防止串层污染。",
         .relatedProvision, "同版第288条第1款对多层含水层开采、回灌设防止串层污染义务。"⟩]
     conclusion := "第288条第2款“已受污染的潜水和承压水”存在读法A（两者均受污染）与读法B（任一受污染）；两种读法并列保留，禁止结论仅在二者一致时保留，分歧或未定时默认未定。"
     scopeNote := "不判断地下水污染认定标准、混合开采技术或处罚，也不将该修饰范围分歧定性为立法漏洞。"
     assumptions := ["读法A与读法B对同一事实分别计算；共识合并仅在二者同取成立或同取否定时保留确定结论。"]
     externalFacts := ["是否开采或回灌多层含水层、是否防止串层污染、是否多层地下水、水质差异是否大、是否分层开采、潜水与承压水是否受污染、是否混合开采。"] },
   fun f =>
     { crossLayerBreach := crossLayerPollutionBreach f
       layeredExtractionBreach := layeredExtractionBreach f
       mixedExtractionProhibited := mixedExtractionProhibitedConsensus f }⟩

theorem art288_readingA_iff (f : MultilayerAquiferFacts) :
    let r := art288ReadingAModel.expected f
    (r.crossLayerBreach = .established ↔
      f.multilayerExtractionOrRecharge = .established ∧
        f.preventsCrossLayerPollution = .negated) ∧
    (r.layeredExtractionBreach = .established ↔
      f.multilayerGroundwater = .established ∧
        f.waterQualityDifferenceLarge = .established ∧
        f.layeredExtraction = .negated) ∧
    (r.mixedExtractionProhibited = .established ↔
      f.pollutedPhreaticWater = .established ∧
        f.pollutedConfinedWater = .established ∧
        f.mixedExtraction = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art288ReadingAModel, crossLayerPollutionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art288ReadingAModel, layeredExtractionBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · dsimp only [art288ReadingAModel, mixedExtractionProhibitedA]
    simp [FactStatus.and_eq_established_iff, and_assoc]

theorem art288_readingB_iff (f : MultilayerAquiferFacts) :
    let r := art288ReadingBModel.expected f
    (r.crossLayerBreach = .established ↔
      f.multilayerExtractionOrRecharge = .established ∧
        f.preventsCrossLayerPollution = .negated) ∧
    (r.layeredExtractionBreach = .established ↔
      f.multilayerGroundwater = .established ∧
        f.waterQualityDifferenceLarge = .established ∧
        f.layeredExtraction = .negated) ∧
    (r.mixedExtractionProhibited = .established ↔
      (f.pollutedPhreaticWater = .established ∨
        f.pollutedConfinedWater = .established) ∧
        f.mixedExtraction = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art288ReadingBModel, crossLayerPollutionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art288ReadingBModel, layeredExtractionBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · dsimp only [art288ReadingBModel, mixedExtractionProhibitedB]
    simp [FactStatus.and_eq_established_iff, or_established_iff]

theorem art288_consensus_iff (f : MultilayerAquiferFacts) :
    let r := art288ConsensusModel.expected f
    (r.crossLayerBreach = .established ↔
      f.multilayerExtractionOrRecharge = .established ∧
        f.preventsCrossLayerPollution = .negated) ∧
    (r.layeredExtractionBreach = .established ↔
      f.multilayerGroundwater = .established ∧
        f.waterQualityDifferenceLarge = .established ∧
        f.layeredExtraction = .negated) ∧
    (r.mixedExtractionProhibited = .established ↔
      mixedExtractionProhibitedA f = .established ∧
        mixedExtractionProhibitedB f = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art288ConsensusModel, crossLayerPollutionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art288ConsensusModel, layeredExtractionBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · cases hA : mixedExtractionProhibitedA f <;>
      cases hB : mixedExtractionProhibitedB f <;>
        simp [art288ConsensusModel, mixedExtractionProhibitedConsensus, consensus, hA, hB]

theorem art288_consensus_undetermined_on_conflict (f : MultilayerAquiferFacts)
    (h : mixedExtractionProhibitedA f ≠ mixedExtractionProhibitedB f) :
    (art288ConsensusModel.expected f).mixedExtractionProhibited = .undetermined := by
  dsimp only [art288ConsensusModel, mixedExtractionProhibitedConsensus]
  exact consensus_undetermined_of_ne _ _ h

example :
    let f : MultilayerAquiferFacts :=
      { multilayerExtractionOrRecharge := .negated
        preventsCrossLayerPollution := .negated
        multilayerGroundwater := .negated
        waterQualityDifferenceLarge := .negated
        layeredExtraction := .negated
        pollutedPhreaticWater := .established
        pollutedConfinedWater := .negated
        mixedExtraction := .established }
    (art288ReadingAModel.expected f).mixedExtractionProhibited = .negated ∧
      (art288ReadingBModel.expected f).mixedExtractionProhibited = .established ∧
      (art288ConsensusModel.expected f).mixedExtractionProhibited = .undetermined := by
  decide

/-! ## 七、地下工程、报废井回填与人工回灌（第289条、第290条） -/

@[legal_model] structure UndergroundWellFacts where
  /-- 建设地下工程设施或者进行地下勘探、采矿等活动。 -/
  undergroundEngineeringOrExplorationMining : FactStatus
  /-- 已采取防护措施。 -/
  takesProtectiveMeasures : FactStatus
  /-- 存在报废矿井、钻井或者取水井等。 -/
  abandonedMineWellOrIntakeWell : FactStatus
  /-- 已实施封井或者回填。 -/
  sealsOrBackfills : FactStatus

@[legal_model] def undergroundProtectionBreach (f : UndergroundWellFacts) : FactStatus :=
  dutyBreach f.undergroundEngineeringOrExplorationMining [f.takesProtectiveMeasures]

@[legal_model] def abandonedWellSealingBreach (f : UndergroundWellFacts) : FactStatus :=
  dutyBreach f.abandonedMineWellOrIntakeWell [f.sealsOrBackfills]

@[legal_model] structure UndergroundWellResult where
  protectionBreach : FactStatus
  sealingBreach : FactStatus

@[legal_model] def undergroundWellModel :
    LegalModel (UndergroundWellFacts → UndergroundWellResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 289) "1"
        "建设地下工程设施或者进行地下勘探、采矿等活动，应当采取防护措施，防止地下水污染。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 289) "2"
          "报废矿井、钻井或者取水井等，应当实施封井或者回填。",
         .relatedProvision, "同版第289条第2款对报废矿井、钻井或者取水井等设封井或者回填义务。"⟩]
     conclusion := "第289条第1款要求建设地下工程设施或者进行地下勘探、采矿等活动采取防护措施；第2款要求报废矿井、钻井或者取水井等实施封井或者回填。两款分别为独立触发，未采取防护措施与未封井或回填各自构成违反。"
     scopeNote := "只判断两款防护与封井、回填义务；不判断“等活动”“等”的开放范围、防护措施技术标准或报废认定程序。"
     assumptions := ["封井与回填作为同一替代义务的外部事实核定；“防止地下水污染”按防护措施目的理解，不另设独立结果要件。"]
     externalFacts := ["是否建设地下工程设施或进行地下勘探、采矿等活动、是否采取防护措施、是否存在报废矿井、钻井或取水井、是否封井或回填。"] },
   fun f =>
     { protectionBreach := undergroundProtectionBreach f
       sealingBreach := abandonedWellSealingBreach f }⟩

theorem undergroundWell_iff (f : UndergroundWellFacts) :
    let r := undergroundWellModel.expected f
    (r.protectionBreach = .established ↔
      f.undergroundEngineeringOrExplorationMining = .established ∧
        f.takesProtectiveMeasures = .negated) ∧
    (r.sealingBreach = .established ↔
      f.abandonedMineWellOrIntakeWell = .established ∧
        f.sealsOrBackfills = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [undergroundWellModel, undergroundProtectionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [undergroundWellModel, abandonedWellSealingBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

@[legal_model] structure ArtificialRechargeFacts where
  /-- 人工回灌补给地下水。 -/
  artificialRecharge : FactStatus
  /-- 符合相关水质标准。 -/
  meetsWaterQualityStandards : FactStatus
  /-- 地下水水质被恶化。 -/
  deterioratesGroundwaterQuality : FactStatus

@[legal_model] def artificialRechargeBreach (f : ArtificialRechargeFacts) : FactStatus :=
  f.artificialRecharge.and
    (f.meetsWaterQualityStandards.not.or f.deterioratesGroundwaterQuality)

@[legal_model] def artificialRechargeModel :
    LegalModel (ArtificialRechargeFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 290) "1"
        "人工回灌补给地下水，应当符合相关水质标准，不得恶化地下水水质。"
     methods := [.literal]
     conclusion := "第290条以人工回灌补给地下水为触发，要求符合相关水质标准且不得恶化地下水水质；不符合标准或者造成水质恶化任一成立即触发违反。"
     scopeNote := "只判断人工回灌的水质标准符合性与恶化禁止；不判断相关水质标准具体数值、恶化基线、回灌水源类别或与地下水污染事故条款的衔接。"
     assumptions := ["是否恶化由外部事实核定，不预设任何数值阈值。"]
     externalFacts := ["是否人工回灌补给地下水、是否符合相关水质标准、是否恶化地下水水质。"] },
   artificialRechargeBreach⟩

theorem artificialRecharge_iff (f : ArtificialRechargeFacts) :
    artificialRechargeModel.expected f = .established ↔
      f.artificialRecharge = .established ∧
        (f.meetsWaterQualityStandards = .negated ∨
          f.deterioratesGroundwaterQuality = .established) := by
  dsimp only [artificialRechargeModel, artificialRechargeBreach]
  simp [FactStatus.and_eq_established_iff, or_established_iff, not_established_iff]

/-! ## 八、水污染事故应急预案与危险化学品企业（第291条） -/

@[legal_model] structure EmergencyPreparationFacts where
  /-- 属于可能发生水污染事故的企业事业单位。 -/
  mayCauseWaterPollutionAccident : FactStatus
  /-- 已制定有关水污染事故的应急预案。 -/
  planFormulated : FactStatus
  /-- 已做好应急准备。 -/
  preparationsMade : FactStatus
  /-- 已定期进行演练。 -/
  regularDrillsConducted : FactStatus
  /-- 属于生产、储存危险化学品的企业事业单位。 -/
  producesOrStoresHazardousChemicals : FactStatus
  /-- 已采取封堵措施。 -/
  blockingMeasures : FactStatus
  /-- 已采取围挡措施。 -/
  containmentMeasures : FactStatus
  /-- 已采取转移措施。 -/
  transferMeasures : FactStatus
  /-- 已采取“等”项其他措施。 -/
  otherMeasures : FactStatus
  /-- 消防废物被直接排入水体。 -/
  firefightingWasteDirectlyDischarged : FactStatus

@[legal_model] def emergencyPlanBreach (f : EmergencyPreparationFacts) : FactStatus :=
  dutyBreach f.mayCauseWaterPollutionAccident
    [f.planFormulated, f.preparationsMade, f.regularDrillsConducted]

@[legal_model] def hazardousChemicalBreach (f : EmergencyPreparationFacts) : FactStatus :=
  dutyBreach f.producesOrStoresHazardousChemicals
    [f.blockingMeasures, f.containmentMeasures, f.transferMeasures, f.otherMeasures,
     f.firefightingWasteDirectlyDischarged.not]

@[legal_model] structure EmergencyPreparationResult where
  emergencyPlanBreach : FactStatus
  hazardousChemicalBreach : FactStatus

@[legal_model] def emergencyPreparationModel :
    LegalModel (EmergencyPreparationFacts → EmergencyPreparationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 291) "1"
        "可能发生水污染事故的企业事业单位，应当制定有关水污染事故的应急预案，做好应急准备，并定期进行演练。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 291) "2"
          "生产、储存危险化学品的企业事业单位，应当采取封堵、围挡、转移等措施，防止在处理安全生产事故过程中产生的可能严重污染水体的消防废物直接排入水体。",
         .relatedProvision, "同版第291条第2款对生产、储存危险化学品企业事业单位设封堵、围挡、转移等措施及防止消防废物直接排入水体的义务。"⟩]
     conclusion := "第291条第1款以可能发生水污染事故的企业事业单位为对象，要求制定应急预案、做好应急准备并定期演练；第2款以生产、储存危险化学品的企业事业单位为对象，要求采取封堵、围挡、转移等措施并防止消防废物直接排入水体。两款分别触发，任一已确定未履行即触发相应违反。"
     scopeNote := "只判断两款的应急预案、准备、演练及危险化学品企业措施与防止直接排放义务；不判断“可能发生”“可能严重污染”的风险判断、措施充分性、演练频次或事故后应急响应。"
     assumptions := ["“封堵、围挡、转移等措施”的“等”项由 otherMeasures 外部核定；直接排入水体按结果事实核定。"]
     externalFacts := ["是否属于可能发生水污染事故或生产、储存危险化学品的企业事业单位、应急预案、应急准备、定期演练、封堵、围挡、转移及其他措施、消防废物是否直接排入水体。"] },
   fun f =>
     { emergencyPlanBreach := emergencyPlanBreach f
       hazardousChemicalBreach := hazardousChemicalBreach f }⟩

theorem emergencyPreparation_iff (f : EmergencyPreparationFacts) :
    let r := emergencyPreparationModel.expected f
    (r.emergencyPlanBreach = .established ↔
      f.mayCauseWaterPollutionAccident = .established ∧
        (f.planFormulated = .negated ∨ f.preparationsMade = .negated ∨
          f.regularDrillsConducted = .negated)) ∧
    (r.hazardousChemicalBreach = .established ↔
      f.producesOrStoresHazardousChemicals = .established ∧
        (f.blockingMeasures = .negated ∨ f.containmentMeasures = .negated ∨
         f.transferMeasures = .negated ∨ f.otherMeasures = .negated ∨
         f.firefightingWasteDirectlyDischarged = .established)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [emergencyPreparationModel, emergencyPlanBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [emergencyPreparationModel, hazardousChemicalBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, not_negated_iff, List.not_mem_nil, or_false]

/-! ## 九、事故应急响应、报告与船舶事故分工（第292条） -/

@[legal_model] structure AccidentResponseFacts where
  /-- 企业事业单位发生事故或者其他突发性事件，造成或者可能造成水污染事故。 -/
  enterpriseIncident : FactStatus
  /-- 立即启动本单位应急预案。 -/
  startsPlanImmediately : FactStatus
  /-- 采取隔离等应急措施。 -/
  takesIsolationEmergencyMeasures : FactStatus
  /-- 防止水污染物进入水体。 -/
  preventsPollutantsEnteringWater : FactStatus
  /-- 向事故发生地县级以上地方人民政府或者生态环境主管部门报告。 -/
  reportsToLocalGovernmentOrEcology : FactStatus
  /-- 生态环境主管部门接到报告。 -/
  ecologyDeptReceivesReport : FactStatus
  /-- 生态环境主管部门及时向本级人民政府报告。 -/
  reportsToSameLevelGovernment : FactStatus
  /-- 抄送水行政、应急管理等有关部门。 -/
  copiesWaterAndEmergencyDepartments : FactStatus
  /-- 造成渔业污染事故或者渔业船舶造成水污染事故。 -/
  fishingPollutionOrFishingVesselAccident : FactStatus
  /-- 向事故发生地渔业渔政主管部门报告。 -/
  reportsToFisheryDept : FactStatus
  /-- 接受调查处理（渔业渔政主管部门）。 -/
  acceptsFisheryInvestigation : FactStatus
  /-- 其他船舶造成水污染事故。 -/
  otherVesselAccident : FactStatus
  /-- 向事故发生地海事管理机构报告。 -/
  reportsToMaritimeDept : FactStatus
  /-- 接受调查处理（海事管理机构）。 -/
  acceptsMaritimeInvestigation : FactStatus
  /-- 给渔业造成损害。 -/
  causesFisheryDamage : FactStatus
  /-- 海事管理机构通知渔业渔政主管部门参与调查处理。 -/
  maritimeNotifiesFisheryDept : FactStatus

@[legal_model] def enterpriseResponseBreach (f : AccidentResponseFacts) : FactStatus :=
  dutyBreach f.enterpriseIncident
    [f.startsPlanImmediately, f.takesIsolationEmergencyMeasures,
     f.preventsPollutantsEnteringWater, f.reportsToLocalGovernmentOrEcology]

@[legal_model] def ecologyDeptReportingBreach (f : AccidentResponseFacts) : FactStatus :=
  dutyBreach f.ecologyDeptReceivesReport
    [f.reportsToSameLevelGovernment, f.copiesWaterAndEmergencyDepartments]

@[legal_model] def fishingAccidentReportingBreach (f : AccidentResponseFacts) : FactStatus :=
  dutyBreach f.fishingPollutionOrFishingVesselAccident
    [f.reportsToFisheryDept, f.acceptsFisheryInvestigation]

@[legal_model] def otherVesselReportingBreach (f : AccidentResponseFacts) : FactStatus :=
  dutyBreach f.otherVesselAccident
    [f.reportsToMaritimeDept, f.acceptsMaritimeInvestigation]

@[legal_model] def maritimeFisheryNotificationBreach
    (f : AccidentResponseFacts) : FactStatus :=
  dutyBreach (f.otherVesselAccident.and f.causesFisheryDamage)
    [f.maritimeNotifiesFisheryDept]

@[legal_model] structure AccidentResponseResult where
  enterpriseResponseBreach : FactStatus
  ecologyDeptReportingBreach : FactStatus
  fishingAccidentReportingBreach : FactStatus
  otherVesselReportingBreach : FactStatus
  maritimeFisheryNotificationBreach : FactStatus

@[legal_model] def accidentResponseModel :
    LegalModel (AccidentResponseFacts → AccidentResponseResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 292) "1"
        "企业事业单位发生事故或者其他突发性事件，造成或者可能造成水污染事故的，应当立即启动本单位的应急预案，采取隔离等应急措施，防止水污染物进入水体，并向事故发生地县级以上地方人民政府或者生态环境主管部门报告。生态环境主管部门接到报告后，应当及时向本级人民政府报告，并抄送水行政、应急管理等有关部门。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 292) "2"
          "造成渔业污染事故或者渔业船舶造成水污染事故的，应当向事故发生地渔业渔政主管部门报告，接受调查处理。其他船舶造成水污染事故的，应当向事故发生地海事管理机构报告，接受调查处理；给渔业造成损害的，海事管理机构应当通知渔业渔政主管部门参与调查处理。",
         .relatedProvision, "同版第292条第2款分别规定渔业污染事故、渔业船舶事故与其他船舶事故的报告、调查处理及海事通知义务。"⟩]
     conclusion := "第292条第1款要求造成或可能造成水污染事故的企业事业单位立即启动预案、采取隔离等应急措施、防止污染物进入水体并报告；生态环境主管部门接到报告后向本级政府报告并抄送有关部门。第2款区分渔业污染事故或渔业船舶事故与其他船舶事故，分别规定向渔业渔政主管部门或海事管理机构报告并接受调查处理；其他船舶给渔业造成损害的，海事管理机构应通知渔业渔政主管部门参与调查处理。"
     scopeNote := "只判断各报告的触发与履行状态；不判断“立即”“及时”的具体时限、“隔离等应急措施”的具体内容、报告对象二选一之后内部转送义务、事故调查处理程序或处罚。报告地方政府而非生态环境主管部门本身不触发第1款后半句生态环境主管部门的转报、抄送义务。"
     assumptions := ["第2款“渔业污染事故或者渔业船舶造成水污染事故”合并为同一报告义务触发事实；其他船舶排除渔业船舶已由外部事实区分。"]
     externalFacts := ["是否发生事故或突发性事件并造成或可能造成水污染事故、是否立即启动预案、是否采取应急措施、是否防止污染物进入水体、是否向地方政府或生态环境主管部门报告、生态环境主管部门是否接到报告并转报抄送、是否渔业污染事故或渔业船舶事故、是否报告渔业渔政部门并接受调查、是否其他船舶事故、是否报告海事部门并接受调查、是否给渔业造成损害、海事部门是否通知渔业渔政部门参与。"] },
   fun f =>
     { enterpriseResponseBreach := enterpriseResponseBreach f
       ecologyDeptReportingBreach := ecologyDeptReportingBreach f
       fishingAccidentReportingBreach := fishingAccidentReportingBreach f
       otherVesselReportingBreach := otherVesselReportingBreach f
       maritimeFisheryNotificationBreach := maritimeFisheryNotificationBreach f }⟩

theorem accidentResponseReporting_iff (f : AccidentResponseFacts) :
    let r := accidentResponseModel.expected f
    (r.enterpriseResponseBreach = .established ↔
      f.enterpriseIncident = .established ∧
        (f.startsPlanImmediately = .negated ∨
         f.takesIsolationEmergencyMeasures = .negated ∨
         f.preventsPollutantsEnteringWater = .negated ∨
         f.reportsToLocalGovernmentOrEcology = .negated)) ∧
    (r.ecologyDeptReportingBreach = .established ↔
      f.ecologyDeptReceivesReport = .established ∧
        (f.reportsToSameLevelGovernment = .negated ∨
         f.copiesWaterAndEmergencyDepartments = .negated)) ∧
    (r.fishingAccidentReportingBreach = .established ↔
      f.fishingPollutionOrFishingVesselAccident = .established ∧
        (f.reportsToFisheryDept = .negated ∨
         f.acceptsFisheryInvestigation = .negated)) ∧
    (r.otherVesselReportingBreach = .established ↔
      f.otherVesselAccident = .established ∧
        (f.reportsToMaritimeDept = .negated ∨
         f.acceptsMaritimeInvestigation = .negated)) ∧
    (r.maritimeFisheryNotificationBreach = .established ↔
      f.otherVesselAccident = .established ∧
        f.causesFisheryDamage = .established ∧
        f.maritimeNotifiesFisheryDept = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [accidentResponseModel, enterpriseResponseBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [accidentResponseModel, ecologyDeptReportingBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [accidentResponseModel, fishingAccidentReportingBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [accidentResponseModel, otherVesselReportingBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [accidentResponseModel, maritimeFisheryNotificationBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]

-- 企业只向地方政府报告、生态环境主管部门未接到报告时，不触发第292条第1款后半句转报抄送义务。
example (f : AccidentResponseFacts)
    (h : f.ecologyDeptReceivesReport = .negated) :
    (accidentResponseModel.expected f).ecologyDeptReportingBreach = .negated := by
  dsimp only [accidentResponseModel, ecologyDeptReportingBreach]
  unfold dutyBreach
  rw [h]
  rfl

/-! ## 十、饮用水安全突发事件应急预案（第293条） -/

@[legal_model] structure DrinkingWaterPlanFacts where
  /-- 主体属于设区的市、县级人民政府。 -/
  cityOrCountyGovernment : FactStatus
  /-- 已组织制定饮用水安全突发事件应急预案。 -/
  organizesPlanFormulation : FactStatus
  /-- 主体属于饮用水供水单位。 -/
  drinkingWaterSupplyUnit : FactStatus
  /-- 已制定相应的突发事件应急预案。 -/
  formulatesCorrespondingPlan : FactStatus
  /-- 已报所在地设区的市、县级人民政府备案。 -/
  filesPlanWithLocalGovernment : FactStatus
  /-- 已定期进行演练。 -/
  regularDrillsConducted : FactStatus

@[legal_model] def drinkingWaterGovernmentPlanBreach
    (f : DrinkingWaterPlanFacts) : FactStatus :=
  dutyBreach f.cityOrCountyGovernment [f.organizesPlanFormulation]

@[legal_model] def drinkingWaterSupplyUnitPlanBreach
    (f : DrinkingWaterPlanFacts) : FactStatus :=
  dutyBreach f.drinkingWaterSupplyUnit
    [f.formulatesCorrespondingPlan, f.filesPlanWithLocalGovernment,
     f.regularDrillsConducted]

@[legal_model] structure DrinkingWaterPlanResult where
  governmentPlanBreach : FactStatus
  supplyUnitPlanBreach : FactStatus

@[legal_model] def drinkingWaterPlanModel :
    LegalModel (DrinkingWaterPlanFacts → DrinkingWaterPlanResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 293) "1"
        "设区的市、县级人民政府应当组织制定饮用水安全突发事件应急预案。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 293) "2"
          "饮用水供水单位应当根据所在地饮用水安全突发事件应急预案，制定相应的突发事件应急预案，报所在地设区的市、县级人民政府备案，并定期进行演练。",
         .relatedProvision, "同版第293条第2款规定饮用水供水单位制定相应预案、报政府备案并定期演练。"⟩]
     conclusion := "第293条第1款要求设区的市、县级人民政府组织制定饮用水安全突发事件应急预案；第2款要求饮用水供水单位根据所在地预案制定相应预案、报所在地设区的市、县级人民政府备案并定期演练。两款分别触发，任一已确定未履行即触发相应违反。"
     scopeNote := "只判断政府组织制定预案与供水单位制定、备案、演练义务；不判断预案内容标准、备案程序、演练频次或第293条第3款事故应急措施。"
     assumptions := ["主体身份、预案制定、备案与演练由外部事实核定。"]
     externalFacts := ["主体是否为设区的市、县级人民政府或饮用水供水单位、是否组织制定预案、是否制定相应预案、是否备案、是否定期演练。"] },
   fun f =>
     { governmentPlanBreach := drinkingWaterGovernmentPlanBreach f
       supplyUnitPlanBreach := drinkingWaterSupplyUnitPlanBreach f }⟩

theorem drinkingWaterPlan_iff (f : DrinkingWaterPlanFacts) :
    let r := drinkingWaterPlanModel.expected f
    (r.governmentPlanBreach = .established ↔
      f.cityOrCountyGovernment = .established ∧
        f.organizesPlanFormulation = .negated) ∧
    (r.supplyUnitPlanBreach = .established ↔
      f.drinkingWaterSupplyUnit = .established ∧
        (f.formulatesCorrespondingPlan = .negated ∨
         f.filesPlanWithLocalGovernment = .negated ∨
         f.regularDrillsConducted = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [drinkingWaterPlanModel, drinkingWaterGovernmentPlanBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [drinkingWaterPlanModel, drinkingWaterSupplyUnitPlanBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

@[legal_model] structure DrinkingWaterIncidentFacts where
  /-- 饮用水水源发生水污染事故，或者发生其他可能影响饮用水安全的突发性事件。 -/
  sourcePollutionOrSuddenEvent : FactStatus
  /-- 主体属于饮用水供水单位。 -/
  drinkingWaterSupplyUnit : FactStatus
  /-- 已采取应急处理措施。 -/
  takesEmergencyTreatmentMeasures : FactStatus
  /-- 已向所在地设区的市、县级人民政府报告。 -/
  reportsToLocalGovernment : FactStatus
  /-- 已向社会公开。 -/
  disclosesToSociety : FactStatus
  /-- 主体属于有关人民政府。 -/
  relevantLocalGovernment : FactStatus
  /-- 已及时启动应急预案。 -/
  timelyStartsPlan : FactStatus
  /-- 已采取有效措施保障供水安全。 -/
  takesEffectiveMeasuresToProtectSupply : FactStatus

@[legal_model] def supplyUnitIncidentBreach (f : DrinkingWaterIncidentFacts) : FactStatus :=
  dutyBreach (f.sourcePollutionOrSuddenEvent.and f.drinkingWaterSupplyUnit)
    [f.takesEmergencyTreatmentMeasures, f.reportsToLocalGovernment,
     f.disclosesToSociety]

@[legal_model] def governmentIncidentBreach (f : DrinkingWaterIncidentFacts) : FactStatus :=
  dutyBreach (f.sourcePollutionOrSuddenEvent.and f.relevantLocalGovernment)
    [f.timelyStartsPlan, f.takesEffectiveMeasuresToProtectSupply]

@[legal_model] structure DrinkingWaterIncidentResult where
  supplyUnitIncidentBreach : FactStatus
  governmentIncidentBreach : FactStatus

@[legal_model] def drinkingWaterIncidentModel :
    LegalModel (DrinkingWaterIncidentFacts → DrinkingWaterIncidentResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 293) "3"
        "饮用水水源发生水污染事故，或者发生其他可能影响饮用水安全的突发性事件，饮用水供水单位应当采取应急处理措施，向所在地设区的市、县级人民政府报告，并向社会公开。有关人民政府应当根据实际情况及时启动应急预案，采取有效措施，保障供水安全。"
     methods := [.literal]
     conclusion := "第293条第3款以饮用水水源水污染事故或其他可能影响饮用水安全的突发性事件为触发：饮用水供水单位应采取应急处理措施、向所在地设区的市、县级人民政府报告并向社会公开；有关人民政府应及时启动应急预案并采取有效措施保障供水安全。两类主体义务分别判断。"
     scopeNote := "只判断供水单位与有关人民政府应急义务的触发和履行；不判断“及时”“有效措施”“根据实际情况”的具体标准、报告时限、公开方式或责任后果。"
     assumptions := ["供水单位与有关人民政府身份由外部事实核定；触发事件成立时两类义务分别计算。"]
     externalFacts := ["是否发生水源水污染事故或其他影响饮用水安全的突发性事件、是否属于饮用水供水单位或有关人民政府、是否采取应急处理措施、是否报告、是否公开、是否及时启动预案、是否采取有效措施保障供水安全。"] },
   fun f =>
     { supplyUnitIncidentBreach := supplyUnitIncidentBreach f
       governmentIncidentBreach := governmentIncidentBreach f }⟩

theorem drinkingWaterIncident_iff (f : DrinkingWaterIncidentFacts) :
    let r := drinkingWaterIncidentModel.expected f
    (r.supplyUnitIncidentBreach = .established ↔
      f.sourcePollutionOrSuddenEvent = .established ∧
        f.drinkingWaterSupplyUnit = .established ∧
        (f.takesEmergencyTreatmentMeasures = .negated ∨
         f.reportsToLocalGovernment = .negated ∨
         f.disclosesToSociety = .negated)) ∧
    (r.governmentIncidentBreach = .established ↔
      f.sourcePollutionOrSuddenEvent = .established ∧
        f.relevantLocalGovernment = .established ∧
        (f.timelyStartsPlan = .negated ∨
         f.takesEffectiveMeasuresToProtectSupply = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [drinkingWaterIncidentModel, supplyUnitIncidentBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · dsimp only [drinkingWaterIncidentModel, governmentIncidentBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]

/-! ## 十一、水污染防治资金用途（第295条） -/

/-- 第295条明列的政府安排水污染防治资金用途；第4项本身为开放授权事项。 -/
@[legal_model, legal_non_action] inductive FundingPurpose where
  | techResearchDemo
  | surveyAndTreatmentActivities
  | emergencyResponse
  | otherGovernmentMatters
  deriving DecidableEq, Repr

@[legal_model] def fundingPurposes : LegalModel (List FundingPurpose) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 295) "1"
        "各级人民政府应当加强水污染防治，安排必要的资金用于下列事项：（一）水污染防治的科学技术研究开发、示范工程和项目；（二）各级人民政府及其有关部门组织实施的水生态环境状况调查评估、流域水污染治理、集中式饮用水水源地保护、城镇污水处理管网建设和维护、入河排污口排查整治、黑臭水体整治、地下水生态环境保护、水污染防治监督管理能力建设等活动；（三）各级人民政府及其有关部门对水污染事故的应急处置；（四）各级人民政府规定的涉及水污染防治的其他事项。"
     methods := [.literal]
     conclusion := "第295条明列四类水污染防治资金用途：科技研究开发、示范工程和项目；政府及有关部门组织实施的水生态环境调查评估、流域治理、饮用水水源保护、管网建设维护、入河排污口整治、黑臭水体整治、地下水生态保护、监管能力建设等活动；水污染事故应急处置；以及各级人民政府规定的其他涉及水污染防治事项。"
     scopeNote := "只登记四类用途；第四项“其他事项”由各级人民政府规定，属开放事项。"
     externalFacts := ["资金用于哪一类事项；第四项事项是否经各级人民政府规定。"] },
   [.techResearchDemo, .surveyAndTreatmentActivities, .emergencyResponse,
     .otherGovernmentMatters]⟩

@[legal_model] def fundingPurposeMapping : LegalModel.EnumerationMapping fundingPurposes :=
  { entries :=
      [("水污染防治的科学技术研究开发、示范工程和项目", [.techResearchDemo]),
       ("水生态环境状况调查评估",
        [.surveyAndTreatmentActivities]),
       ("水污染事故的应急处置", [.emergencyResponse]),
       ("各级人民政府规定的涉及水污染防治的其他事项", [.otherGovernmentMatters])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def fundingPurposeQualifies (p : FundingPurpose)
    (otherPrescribedByGovernment : FactStatus) : FactStatus :=
  match p with
  | .techResearchDemo | .surveyAndTreatmentActivities | .emergencyResponse => .established
  | .otherGovernmentMatters => otherPrescribedByGovernment

@[legal_model] structure WaterPollutionFundingFacts where
  /-- 主体属于各级人民政府。 -/
  localGovernmentQualifies : FactStatus
  /-- 已安排必要的资金。 -/
  arrangesNecessaryFunds : FactStatus
  /-- 资金拟用于的用途。 -/
  purpose : FundingPurpose
  /-- 第四项“其他事项”已经各级人民政府规定。 -/
  otherPurposePrescribedByGovernment : FactStatus

@[legal_model] def waterPollutionFundingBreach
    (f : WaterPollutionFundingFacts) : FactStatus :=
  dutyBreach f.localGovernmentQualifies
    [f.arrangesNecessaryFunds,
     fundingPurposeQualifies f.purpose f.otherPurposePrescribedByGovernment]

@[legal_model] def waterPollutionFundingModel :
    LegalModel (WaterPollutionFundingFacts → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 295) "1"
        "各级人民政府应当加强水污染防治，安排必要的资金用于下列事项：（一）水污染防治的科学技术研究开发、示范工程和项目；（二）各级人民政府及其有关部门组织实施的水生态环境状况调查评估、流域水污染治理、集中式饮用水水源地保护、城镇污水处理管网建设和维护、入河排污口排查整治、黑臭水体整治、地下水生态环境保护、水污染防治监督管理能力建设等活动；（三）各级人民政府及其有关部门对水污染事故的应急处置；（四）各级人民政府规定的涉及水污染防治的其他事项。"
     methods := [.literal]
     conclusion := "第295条要求各级人民政府加强水污染防治，安排必要的资金用于四类明列或政府规定事项。模型检验资金安排义务及资金用途是否落入法定范围；未安排必要资金或者用于法定范围外事项且主体成立时触发违反。"
     scopeNote := "只判断资金安排与用途范围；不判断“必要资金”的具体数额、预算程序、“加强水污染防治”的一般政策性表述或其他财政条款。"
     assumptions := ["资金是否必要及用途性质由外部事实核定；第四项“其他事项”须经各级政府规定。"]
     externalFacts := ["主体是否为各级人民政府、是否安排必要资金、资金用途类别、第四项事项是否经各级政府规定。"] },
   waterPollutionFundingBreach⟩

theorem waterPollutionFunding_iff (f : WaterPollutionFundingFacts) :
    waterPollutionFundingModel.expected f = .established ↔
      f.localGovernmentQualifies = .established ∧
        (f.arrangesNecessaryFunds = .negated ∨
         fundingPurposeQualifies f.purpose f.otherPurposePrescribedByGovernment = .negated) := by
  dsimp only [waterPollutionFundingModel, waterPollutionFundingBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

end CnLaw.Semantics.Ecology.EcologicalCode.WaterPollutionSupp
