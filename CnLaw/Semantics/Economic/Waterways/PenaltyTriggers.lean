import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国航道法》第37、38、41、42、43、44、45、46条 · 恢复通航、法律责任触发与罚款档次

2016年7月2日修正并施行本（版本键2016-07-02，与既有
Waterways 模块一致），全法共48条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Economic.S046）；镜像
将条件与处置分字段存放的条文，引文按各字段拼合的完整
原文核对，待语料修复后复核。

本专题只核八条：第37条断航恢复通航方案的提出与报批；
第38条航道建设活动违法的转致处罚；第41条未设置航标等
设施的责令改正与罚款；第42条五项列举行为对单位与个人
的罚款档次与赔偿；第43条非法采砂的转致处罚与损害通航
条件的采砂处罚；第44条环境违法的转致处罚；第45条不
依法履行职责的责令改正与处分；第46条治安管理处罚与
刑事责任。既有登记第24、25、26、27、28、29、31、32、33、
39、40条不重证，第47条专用航道不适用与第48条施行不在
本专题内，施行条款不另写本地日期比较。

金额约定：罚款区间以整数分计、档次含本数，五万元以下
即0分至5000000分，二千元以下即0分至200000分，五万元
以上三十万元以下即5000000分至30000000分。并列行为、
并列主体、并列处置逐项独立入参；造成损失、构成违反
治安管理行为、构成犯罪等附加事实未定时只影响依赖该
事实的结论，强三值析取中任一分支确立时结论即确立，
不把未定当作否定。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.Waterways.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 一项触发结论，见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineOneTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 单位罚款区间、个人罚款区间与两项触发结论。 -/
@[legal_model] structure TwoFinesTwoTriggerResult where
  unitFine : Option FineRange
  individualFine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与四项触发结论。 -/
@[legal_model] structure FineFourTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article37 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 37 "1"
        "本法施行前建设的拦河闸坝造成通航河流断航，需要恢复通航且具备建设通航建筑物条件的，由发展改革部门会同水行政主管部门、交通运输主管部门提出恢复通航方案，报本级人民政府决定。"
     methods := [.literal]
     conclusion := "本法施行前建设的拦河闸坝造成通航河流断航，需要恢复通航且具备建设通航建筑物条件时，触发由发展改革部门会同水行政主管部门、交通运输主管部门提出恢复通航方案，并触发报本级人民政府决定。"
     scopeNote := "只核第37条提出恢复通航方案、报本级人民政府决定两项触发，依次为第一、第二项结论；断航、需要恢复通航、具备建设通航建筑物条件逐项独立入参并合取。"
     externalFacts := ["本法施行前建设的拦河闸坝是否造成通航河流断航",
       "是否需要恢复通航",
       "是否具备建设通航建筑物条件"] },
   fun preLawDamCutOff restorationNeeded navigationStructureFeasible =>
     ⟨((preLawDamCutOff.and restorationNeeded).and navigationStructureFeasible), ((preLawDamCutOff.and restorationNeeded).and navigationStructureFeasible)⟩⟩

theorem article37_established :
    (article37.expected .established .established .established).firstTrigger = .established ∧
      (article37.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article37_gates :
    (article37.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article37.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article37.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article37.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article37_characterization (preLawDamCutOff : FactStatus) (restorationNeeded : FactStatus) (navigationStructureFeasible : FactStatus) :
    ((article37.expected preLawDamCutOff restorationNeeded navigationStructureFeasible).firstTrigger = .established ↔
        ((preLawDamCutOff = .established ∧ restorationNeeded = .established) ∧ navigationStructureFeasible = .established)) ∧
      ((article37.expected preLawDamCutOff restorationNeeded navigationStructureFeasible).secondTrigger = .established ↔
        ((preLawDamCutOff = .established ∧ restorationNeeded = .established) ∧ navigationStructureFeasible = .established)) := by
  simp [article37, factStatus_and_established_iff]


@[legal_model] def article38 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 38 "1"
        "航道建设、勘察、设计、施工、监理单位在航道建设活动中违反本法规定的，由县级以上人民政府交通运输主管部门依照有关招标投标和工程建设管理的法律、行政法规的规定处罚。"
     methods := [.literal]
     conclusion := "航道建设、勘察、设计、施工、监理单位任一在航道建设活动中违反本法规定时，触发由县级以上人民政府交通运输主管部门依照有关招标投标和工程建设管理的法律、行政法规的规定处罚。"
     scopeNote := "只核第38条依照有关招标投标和工程建设管理的法律、行政法规的规定处罚一项触发；五类单位主体逐项独立入参，违反本法规定明示入参并合取，具体处罚种类与幅度不在本结论内。"
     externalFacts := ["主体是否为航道建设单位",
       "主体是否为勘察单位",
       "主体是否为设计单位",
       "主体是否为施工单位",
       "主体是否为监理单位",
       "是否在航道建设活动中违反本法规定"] },
   fun waterwayConstructionUnit surveyUnit designUnit constructionUnit supervisionUnit violatesThisLaw =>
     ⟨(((((waterwayConstructionUnit.or surveyUnit).or designUnit).or constructionUnit).or supervisionUnit).and violatesThisLaw)⟩⟩

theorem article38_established :
    (article38.expected .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article38_gates :
    (article38.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article38.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article38_characterization (waterwayConstructionUnit : FactStatus) (surveyUnit : FactStatus) (designUnit : FactStatus) (constructionUnit : FactStatus) (supervisionUnit : FactStatus) (violatesThisLaw : FactStatus) :
    ((article38.expected waterwayConstructionUnit surveyUnit designUnit constructionUnit supervisionUnit violatesThisLaw).firstTrigger = .established ↔
        (((((waterwayConstructionUnit = .established ∨ surveyUnit = .established) ∨ designUnit = .established) ∨ constructionUnit = .established) ∨ supervisionUnit = .established) ∧ violatesThisLaw = .established)) := by
  simp [article38, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article41 :
    LegalModel (FactStatus → FactStatus → FineOneTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 41 "1"
        "在通航水域上建设桥梁等建筑物，建设单位未按照规定设置航标等设施的，由负责航道管理的部门或者海事管理机构责令改正，处五万元以下罚款。"
     methods := [.literal]
     conclusion := "在通航水域上建设桥梁等建筑物，建设单位未按照规定设置航标等设施时，触发责令改正与五万元以下罚款。"
     scopeNote := "只核第41条罚款区间与责令改正触发，罚款为区间字段、责令改正为第一项触发；建设桥梁等建筑物与未按照规定设置航标等设施逐项独立入参并合取，罚款以整数分计、五万元以下含本数且下限为零。"
     externalFacts := ["是否在通航水域上建设桥梁等建筑物",
       "建设单位是否未按照规定设置航标等设施"] },
   fun buildsBridgeOrStructure failsToInstallNavigationMarks =>
     ⟨gatedFine (buildsBridgeOrStructure.and failsToInstallNavigationMarks) 0 5000000, (buildsBridgeOrStructure.and failsToInstallNavigationMarks)⟩⟩

theorem article41_established :
    (article41.expected .established .established).fine = some ⟨0, 5000000⟩ ∧
      (article41.expected .established .established).firstTrigger = .established := by
  decide

theorem article41_gates :
    (article41.expected .undetermined .undetermined).fine = none ∧
      (article41.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article41.expected .negated .negated).fine = none ∧
      (article41.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article41_characterization (buildsBridgeOrStructure : FactStatus) (failsToInstallNavigationMarks : FactStatus) (range : FineRange) :
    ((article41.expected buildsBridgeOrStructure failsToInstallNavigationMarks).fine = some range ↔
        (buildsBridgeOrStructure = .established ∧ failsToInstallNavigationMarks = .established) ∧ range = ⟨0, 5000000⟩) ∧
      ((article41.expected buildsBridgeOrStructure failsToInstallNavigationMarks).firstTrigger = .established ↔
        (buildsBridgeOrStructure = .established ∧ failsToInstallNavigationMarks = .established)) := by
  simp [article41, gatedFine_eq_some_iff, factStatus_and_established_iff]


@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TwoFinesTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 42 "1"
        "违反本法规定，有下列行为之一的，由负责航道管理的部门责令改正，对单位处五万元以下罚款，对个人处二千元以下罚款；造成损失的，依法承担赔偿责任：在航道内设置渔具或者水产养殖设施；在航道和航道保护范围内倾倒砂石、泥土、垃圾以及其他废弃物；在通航建筑物及其引航道和船舶调度区内从事货物装卸、水上加油、船舶维修、捕鱼等，影响通航建筑物正常运行；危害航道设施安全；其他危害航道通航安全的行为。"
     methods := [.literal]
     conclusion := "有第42条列举行为之一时，触发责令改正，对单位触发五万元以下罚款、对个人触发二千元以下罚款，造成损失另触发依法承担赔偿责任。"
     scopeNote := "只核第42条单位罚款区间、个人罚款区间与责令改正、赔偿责任两项触发，单位与个人罚款依次为两个区间字段，其余依次为第一、第二项触发；列举行为逐项独立入参，第三项四类活动与影响通航建筑物正常运行合取，主体为单位或者个人逐项独立入参，罚款以整数分计、含本数且下限为零。"
     externalFacts := ["是否在航道内设置渔具",
       "是否在航道内设置水产养殖设施",
       "是否在航道和航道保护范围内倾倒砂石",
       "是否在航道和航道保护范围内倾倒泥土",
       "是否在航道和航道保护范围内倾倒垃圾",
       "是否在航道和航道保护范围内倾倒其他废弃物",
       "是否在通航建筑物及其引航道和船舶调度区内从事货物装卸",
       "是否在通航建筑物及其引航道和船舶调度区内从事水上加油",
       "是否在通航建筑物及其引航道和船舶调度区内从事船舶维修",
       "是否在通航建筑物及其引航道和船舶调度区内捕鱼",
       "是否影响通航建筑物正常运行",
       "是否危害航道设施安全",
       "是否有其他危害航道通航安全的行为",
       "主体是否为单位",
       "主体是否为个人",
       "是否造成损失"] },
   fun setsFishingGear setsAquacultureFacility dumpsSandGravel dumpsSoil dumpsGarbage dumpsOtherWaste cargoHandlingInLock refuellingInLock vesselRepairInLock fishingInLock impairsLockOperation endangersWaterwayFacilitySafety otherNavigationSafetyHazard subjectIsUnit subjectIsIndividual lossCaused =>
     ⟨gatedFine (((((((((setsFishingGear.or setsAquacultureFacility).or dumpsSandGravel).or dumpsSoil).or dumpsGarbage).or dumpsOtherWaste).or ((((cargoHandlingInLock.or refuellingInLock).or vesselRepairInLock).or fishingInLock).and impairsLockOperation)).or endangersWaterwayFacilitySafety).or otherNavigationSafetyHazard).and subjectIsUnit) 0 5000000, gatedFine (((((((((setsFishingGear.or setsAquacultureFacility).or dumpsSandGravel).or dumpsSoil).or dumpsGarbage).or dumpsOtherWaste).or ((((cargoHandlingInLock.or refuellingInLock).or vesselRepairInLock).or fishingInLock).and impairsLockOperation)).or endangersWaterwayFacilitySafety).or otherNavigationSafetyHazard).and subjectIsIndividual) 0 200000, ((((((((setsFishingGear.or setsAquacultureFacility).or dumpsSandGravel).or dumpsSoil).or dumpsGarbage).or dumpsOtherWaste).or ((((cargoHandlingInLock.or refuellingInLock).or vesselRepairInLock).or fishingInLock).and impairsLockOperation)).or endangersWaterwayFacilitySafety).or otherNavigationSafetyHazard), (((((((((setsFishingGear.or setsAquacultureFacility).or dumpsSandGravel).or dumpsSoil).or dumpsGarbage).or dumpsOtherWaste).or ((((cargoHandlingInLock.or refuellingInLock).or vesselRepairInLock).or fishingInLock).and impairsLockOperation)).or endangersWaterwayFacilitySafety).or otherNavigationSafetyHazard).and lossCaused)⟩⟩

theorem article42_established :
    (article42.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).unitFine = some ⟨0, 5000000⟩ ∧
      (article42.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).individualFine = some ⟨0, 200000⟩ ∧
      (article42.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article42.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).unitFine = none ∧
      (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).individualFine = none ∧
      (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article42.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).unitFine = none ∧
      (article42.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).individualFine = none ∧
      (article42.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article42.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article42_characterization (setsFishingGear : FactStatus) (setsAquacultureFacility : FactStatus) (dumpsSandGravel : FactStatus) (dumpsSoil : FactStatus) (dumpsGarbage : FactStatus) (dumpsOtherWaste : FactStatus) (cargoHandlingInLock : FactStatus) (refuellingInLock : FactStatus) (vesselRepairInLock : FactStatus) (fishingInLock : FactStatus) (impairsLockOperation : FactStatus) (endangersWaterwayFacilitySafety : FactStatus) (otherNavigationSafetyHazard : FactStatus) (subjectIsUnit : FactStatus) (subjectIsIndividual : FactStatus) (lossCaused : FactStatus) (unitRange individualRange : FineRange) :
    ((article42.expected setsFishingGear setsAquacultureFacility dumpsSandGravel dumpsSoil dumpsGarbage dumpsOtherWaste cargoHandlingInLock refuellingInLock vesselRepairInLock fishingInLock impairsLockOperation endangersWaterwayFacilitySafety otherNavigationSafetyHazard subjectIsUnit subjectIsIndividual lossCaused).unitFine = some unitRange ↔
        (((((((((setsFishingGear = .established ∨ setsAquacultureFacility = .established) ∨ dumpsSandGravel = .established) ∨ dumpsSoil = .established) ∨ dumpsGarbage = .established) ∨ dumpsOtherWaste = .established) ∨ ((((cargoHandlingInLock = .established ∨ refuellingInLock = .established) ∨ vesselRepairInLock = .established) ∨ fishingInLock = .established) ∧ impairsLockOperation = .established)) ∨ endangersWaterwayFacilitySafety = .established) ∨ otherNavigationSafetyHazard = .established) ∧ subjectIsUnit = .established) ∧ unitRange = ⟨0, 5000000⟩) ∧
      ((article42.expected setsFishingGear setsAquacultureFacility dumpsSandGravel dumpsSoil dumpsGarbage dumpsOtherWaste cargoHandlingInLock refuellingInLock vesselRepairInLock fishingInLock impairsLockOperation endangersWaterwayFacilitySafety otherNavigationSafetyHazard subjectIsUnit subjectIsIndividual lossCaused).individualFine = some individualRange ↔
        (((((((((setsFishingGear = .established ∨ setsAquacultureFacility = .established) ∨ dumpsSandGravel = .established) ∨ dumpsSoil = .established) ∨ dumpsGarbage = .established) ∨ dumpsOtherWaste = .established) ∨ ((((cargoHandlingInLock = .established ∨ refuellingInLock = .established) ∨ vesselRepairInLock = .established) ∨ fishingInLock = .established) ∧ impairsLockOperation = .established)) ∨ endangersWaterwayFacilitySafety = .established) ∨ otherNavigationSafetyHazard = .established) ∧ subjectIsIndividual = .established) ∧ individualRange = ⟨0, 200000⟩) ∧
      ((article42.expected setsFishingGear setsAquacultureFacility dumpsSandGravel dumpsSoil dumpsGarbage dumpsOtherWaste cargoHandlingInLock refuellingInLock vesselRepairInLock fishingInLock impairsLockOperation endangersWaterwayFacilitySafety otherNavigationSafetyHazard subjectIsUnit subjectIsIndividual lossCaused).firstTrigger = .established ↔
        ((((((((setsFishingGear = .established ∨ setsAquacultureFacility = .established) ∨ dumpsSandGravel = .established) ∨ dumpsSoil = .established) ∨ dumpsGarbage = .established) ∨ dumpsOtherWaste = .established) ∨ ((((cargoHandlingInLock = .established ∨ refuellingInLock = .established) ∨ vesselRepairInLock = .established) ∨ fishingInLock = .established) ∧ impairsLockOperation = .established)) ∨ endangersWaterwayFacilitySafety = .established) ∨ otherNavigationSafetyHazard = .established)) ∧
      ((article42.expected setsFishingGear setsAquacultureFacility dumpsSandGravel dumpsSoil dumpsGarbage dumpsOtherWaste cargoHandlingInLock refuellingInLock vesselRepairInLock fishingInLock impairsLockOperation endangersWaterwayFacilitySafety otherNavigationSafetyHazard subjectIsUnit subjectIsIndividual lossCaused).secondTrigger = .established ↔
        (((((((((setsFishingGear = .established ∨ setsAquacultureFacility = .established) ∨ dumpsSandGravel = .established) ∨ dumpsSoil = .established) ∨ dumpsGarbage = .established) ∨ dumpsOtherWaste = .established) ∨ ((((cargoHandlingInLock = .established ∨ refuellingInLock = .established) ∨ vesselRepairInLock = .established) ∨ fishingInLock = .established) ∧ impairsLockOperation = .established)) ∨ endangersWaterwayFacilitySafety = .established) ∨ otherNavigationSafetyHazard = .established) ∧ lossCaused = .established)) := by
  simp [article42, gatedFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article43Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 43 "1"
        "在河道内依法划定的砂石禁采区采砂、无证采砂、未按批准的范围和作业方式采砂等非法采砂的，依照有关法律、行政法规的规定处罚。"
     methods := [.literal]
     conclusion := "在河道内依法划定的砂石禁采区采砂、无证采砂、未按批准的范围或者作业方式采砂等非法采砂任一确立时，触发依照有关法律、行政法规的规定处罚。"
     scopeNote := "只核第43条第1款依照有关法律、行政法规的规定处罚一项触发；禁采区采砂、无证采砂、未按批准的范围采砂、未按批准的作业方式采砂与其他非法采砂逐项独立入参，具体处罚种类与幅度不在本结论内。"
     externalFacts := ["是否在河道内依法划定的砂石禁采区采砂",
       "是否无证采砂",
       "是否未按批准的范围采砂",
       "是否未按批准的作业方式采砂",
       "是否有其他非法采砂行为"] },
   fun sandMiningInProhibitedZone sandMiningWithoutPermit sandMiningOutsideApprovedScope sandMiningOutsideApprovedMethod otherIllegalSandMining =>
     ⟨((((sandMiningInProhibitedZone.or sandMiningWithoutPermit).or sandMiningOutsideApprovedScope).or sandMiningOutsideApprovedMethod).or otherIllegalSandMining)⟩⟩

theorem article43Paragraph1_established :
    (article43Paragraph1.expected .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article43Paragraph1_gates :
    (article43Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article43Paragraph1.expected .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article43Paragraph1_characterization (sandMiningInProhibitedZone : FactStatus) (sandMiningWithoutPermit : FactStatus) (sandMiningOutsideApprovedScope : FactStatus) (sandMiningOutsideApprovedMethod : FactStatus) (otherIllegalSandMining : FactStatus) :
    ((article43Paragraph1.expected sandMiningInProhibitedZone sandMiningWithoutPermit sandMiningOutsideApprovedScope sandMiningOutsideApprovedMethod otherIllegalSandMining).firstTrigger = .established ↔
        ((((sandMiningInProhibitedZone = .established ∨ sandMiningWithoutPermit = .established) ∨ sandMiningOutsideApprovedScope = .established) ∨ sandMiningOutsideApprovedMethod = .established) ∨ otherIllegalSandMining = .established)) := by
  simp [article43Paragraph1, factStatus_or_established_iff]


@[legal_model] def article43Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineFourTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 43 "2"
        "违反本法规定，在航道和航道保护范围内采砂，损害航道通航条件的，由负责航道管理的部门责令停止违法行为，没收违法所得，可以扣押或者没收非法采砂船舶，并处五万元以上三十万元以下罚款；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "在航道或者航道保护范围内采砂并损害航道通航条件时，触发责令停止违法行为、没收违法所得、可以扣押或者没收非法采砂船舶与五万元以上三十万元以下罚款，造成损失另触发依法承担赔偿责任。"
     scopeNote := "只核第43条第2款罚款区间与责令停止违法行为、没收违法所得、可以扣押或者没收非法采砂船舶、赔偿责任四项触发，罚款为区间字段，其余依次为第一至第四项触发；在航道采砂与在航道保护范围内采砂逐项独立入参并与损害航道通航条件合取，罚款以整数分计、含本数，扣押与没收的实际选择不在本结论内。"
     externalFacts := ["是否违反本法规定在航道内采砂",
       "是否违反本法规定在航道保护范围内采砂",
       "是否损害航道通航条件",
       "是否造成损失"] },
   fun sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused =>
     ⟨gatedFine ((sandMiningInWaterway.or sandMiningInProtectionZone).and harmsNavigationConditions) 5000000 30000000, ((sandMiningInWaterway.or sandMiningInProtectionZone).and harmsNavigationConditions), ((sandMiningInWaterway.or sandMiningInProtectionZone).and harmsNavigationConditions), ((sandMiningInWaterway.or sandMiningInProtectionZone).and harmsNavigationConditions), (((sandMiningInWaterway.or sandMiningInProtectionZone).and harmsNavigationConditions).and lossCaused)⟩⟩

theorem article43Paragraph2_established :
    (article43Paragraph2.expected .established .established .established .established).fine = some ⟨5000000, 30000000⟩ ∧
      (article43Paragraph2.expected .established .established .established .established).firstTrigger = .established ∧
      (article43Paragraph2.expected .established .established .established .established).secondTrigger = .established ∧
      (article43Paragraph2.expected .established .established .established .established).thirdTrigger = .established ∧
      (article43Paragraph2.expected .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article43Paragraph2_gates :
    (article43Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).fine = none ∧
      (article43Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article43Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article43Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article43Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article43Paragraph2.expected .negated .negated .negated .negated).fine = none ∧
      (article43Paragraph2.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article43Paragraph2.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article43Paragraph2.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article43Paragraph2.expected .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article43Paragraph2_characterization (sandMiningInWaterway : FactStatus) (sandMiningInProtectionZone : FactStatus) (harmsNavigationConditions : FactStatus) (lossCaused : FactStatus) (range : FineRange) :
    ((article43Paragraph2.expected sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused).fine = some range ↔
        ((sandMiningInWaterway = .established ∨ sandMiningInProtectionZone = .established) ∧ harmsNavigationConditions = .established) ∧ range = ⟨5000000, 30000000⟩) ∧
      ((article43Paragraph2.expected sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused).firstTrigger = .established ↔
        ((sandMiningInWaterway = .established ∨ sandMiningInProtectionZone = .established) ∧ harmsNavigationConditions = .established)) ∧
      ((article43Paragraph2.expected sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused).secondTrigger = .established ↔
        ((sandMiningInWaterway = .established ∨ sandMiningInProtectionZone = .established) ∧ harmsNavigationConditions = .established)) ∧
      ((article43Paragraph2.expected sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused).thirdTrigger = .established ↔
        ((sandMiningInWaterway = .established ∨ sandMiningInProtectionZone = .established) ∧ harmsNavigationConditions = .established)) ∧
      ((article43Paragraph2.expected sandMiningInWaterway sandMiningInProtectionZone harmsNavigationConditions lossCaused).fourthTrigger = .established ↔
        (((sandMiningInWaterway = .established ∨ sandMiningInProtectionZone = .established) ∧ harmsNavigationConditions = .established) ∧ lossCaused = .established)) := by
  simp [article43Paragraph2, gatedFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 44 "1"
        "违反法律规定，污染环境、破坏生态或者有其他环境违法行为的，依照《中华人民共和国环境保护法》等法律的规定处罚。"
     methods := [.literal]
     conclusion := "违反法律规定，污染环境、破坏生态或者有其他环境违法行为任一确立时，触发依照《中华人民共和国环境保护法》等法律的规定处罚。"
     scopeNote := "只核第44条依照《中华人民共和国环境保护法》等法律的规定处罚一项触发；污染环境、破坏生态与其他环境违法行为逐项独立入参，具体处罚种类与幅度不在本结论内。"
     externalFacts := ["是否违反法律规定污染环境",
       "是否违反法律规定破坏生态",
       "是否有其他违反法律规定的环境违法行为"] },
   fun pollutesEnvironment damagesEcology otherEnvironmentalViolation =>
     ⟨((pollutesEnvironment.or damagesEcology).or otherEnvironmentalViolation)⟩⟩

theorem article44_established :
    (article44.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article44_gates :
    (article44.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article44.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article44_characterization (pollutesEnvironment : FactStatus) (damagesEcology : FactStatus) (otherEnvironmentalViolation : FactStatus) :
    ((article44.expected pollutesEnvironment damagesEcology otherEnvironmentalViolation).firstTrigger = .established ↔
        ((pollutesEnvironment = .established ∨ damagesEcology = .established) ∨ otherEnvironmentalViolation = .established)) := by
  simp [article44, factStatus_or_established_iff]


@[legal_model] def article45Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 45 "1"
        "交通运输主管部门以及其他有关部门不依法履行本法规定的职责的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "交通运输主管部门或者其他有关部门不依法履行本法规定的职责时，触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第45条第1款对直接负责的主管人员和其他直接责任人员依法给予处分一项触发；两类部门主体逐项独立入参并与不依法履行本法规定的职责合取。"
     externalFacts := ["主体是否为交通运输主管部门",
       "主体是否为其他有关部门",
       "是否不依法履行本法规定的职责"] },
   fun transportDepartment otherRelevantDepartment failsToPerformDuties =>
     ⟨((transportDepartment.or otherRelevantDepartment).and failsToPerformDuties)⟩⟩

theorem article45Paragraph1_established :
    (article45Paragraph1.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article45Paragraph1_gates :
    (article45Paragraph1.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45Paragraph1.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article45Paragraph1_characterization (transportDepartment : FactStatus) (otherRelevantDepartment : FactStatus) (failsToPerformDuties : FactStatus) :
    ((article45Paragraph1.expected transportDepartment otherRelevantDepartment failsToPerformDuties).firstTrigger = .established ↔
        ((transportDepartment = .established ∨ otherRelevantDepartment = .established) ∧ failsToPerformDuties = .established)) := by
  simp [article45Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article45Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 45 "2"
        "负责航道管理的机构不依法履行本法规定的职责的，由其上级主管部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "负责航道管理的机构不依法履行本法规定的职责时，触发由其上级主管部门责令改正，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第45条第2款上级主管部门责令改正、直接负责的主管人员和其他直接责任人员处分两项触发，依次为第一、第二项结论；主体类别与不依法履行本法规定的职责逐项独立入参并合取。"
     externalFacts := ["主体是否为负责航道管理的机构",
       "是否不依法履行本法规定的职责"] },
   fun waterwayManagementInstitution failsToPerformDuties =>
     ⟨(waterwayManagementInstitution.and failsToPerformDuties), (waterwayManagementInstitution.and failsToPerformDuties)⟩⟩

theorem article45Paragraph2_established :
    (article45Paragraph2.expected .established .established).firstTrigger = .established ∧
      (article45Paragraph2.expected .established .established).secondTrigger = .established := by
  decide

theorem article45Paragraph2_gates :
    (article45Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45Paragraph2.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article45Paragraph2.expected .negated .negated).firstTrigger = .negated ∧
      (article45Paragraph2.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article45Paragraph2_characterization (waterwayManagementInstitution : FactStatus) (failsToPerformDuties : FactStatus) :
    ((article45Paragraph2.expected waterwayManagementInstitution failsToPerformDuties).firstTrigger = .established ↔
        (waterwayManagementInstitution = .established ∧ failsToPerformDuties = .established)) ∧
      ((article45Paragraph2.expected waterwayManagementInstitution failsToPerformDuties).secondTrigger = .established ↔
        (waterwayManagementInstitution = .established ∧ failsToPerformDuties = .established)) := by
  simp [article45Paragraph2, factStatus_and_established_iff]


@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 46 "1"
        "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定构成违反治安管理行为时触发依法给予治安管理处罚，违反本法规定构成犯罪时触发依法追究刑事责任。"
     scopeNote := "只核第46条治安管理处罚、刑事责任两项触发，依次为第一、第二项结论；违反本法规定、构成违反治安管理行为、构成犯罪逐项独立入参，两路分别合取互不替代，具体处罚与罪名不在本结论内。"
     externalFacts := ["是否违反本法规定",
       "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun violatesThisLaw constitutesPublicSecurityViolation constitutesCrime =>
     ⟨(violatesThisLaw.and constitutesPublicSecurityViolation), (violatesThisLaw.and constitutesCrime)⟩⟩

theorem article46_established :
    (article46.expected .established .established .established).firstTrigger = .established ∧
      (article46.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article46_gates :
    (article46.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article46.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article46.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article46.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article46_characterization (violatesThisLaw : FactStatus) (constitutesPublicSecurityViolation : FactStatus) (constitutesCrime : FactStatus) :
    ((article46.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesPublicSecurityViolation = .established)) ∧
      ((article46.expected violatesThisLaw constitutesPublicSecurityViolation constitutesCrime).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article46, factStatus_and_established_iff]
