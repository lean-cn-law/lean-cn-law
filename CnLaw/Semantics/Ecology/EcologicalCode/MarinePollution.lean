import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 海洋污染防治核心规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（`cn_07_001`）。逐条原文锚定
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 中
`法律/生态环境法典/第0334条.md` 至 `第0393条.md`。本模块只覆盖其中第349、352、
353、357、359、363、371、379、384、388条中可判定的禁令、许可前置与但书，不把
“严格控制”“有条件的地区”等开放标准改写成数值阈值。

阅读导航：
- 第349条：入海排污口禁设区域、两类排污口与法律、行政法规但书；
- 第352条：绝对禁止排海物质、附条件的放射性废水及“严格控制”的边界；
- 第353条：含病原体污水排海前处理与达标两项前置条件；
- 第357条：岸滩固体废物弃置、堆放、处理禁止及其但书；
- 第359条：内水、领海绝对禁止过境转移与管辖其他海域事先书面同意；
- 第363条：沿海陆域不符合国家产业政策的严重污染生产项目清单及兜底项；
- 第371条：个人、未经批准单位及境外废弃物的海洋倾倒禁止与单位申请程序；
- 第379条：海上焚烧的定义、正常操作附带行为除外及放射性物质海上处置；
- 第384条：污染危害性货物船舶事先申报与经批准方可进出港、装卸；
- 第388条：冲滩拆船禁止、拆解部件不得入水及污染防治义务的独立边界。

建模口径：事实未核定用 `FactStatus.undetermined` 保留；法律、行政法规另有规定、
国家产业政策符合性、污染海洋环境或破坏海洋生态、危险废物属性等开放概念或外核事实
均作为外部输入，不自行设定阈值。公开定理分别对应同题 coverage 分片记录。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.MarinePollution
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的等价式，与具体法条及事实内容无关"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑取反成立为否定的等价式，与具体法条及事实内容无关"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取任意状态与否定恒为否定，与具体法条及事实内容无关"]
private theorem and_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑析取任意状态与否定保持原状态，与具体法条及事实内容无关"]
private theorem or_negated (a : FactStatus) : a.or .negated = a := by
  cases a <;> rfl

/-! ## 第349条：入海排污口禁设区域 -/

@[legal_model, legal_non_action] inductive OutfallRegion where
  | protectedArea | importantFisheryWater | bathingBeach | ecologicalRedline | otherSpecial
  | outside
  deriving DecidableEq

attribute [legal_auxiliary "已查明不属于第349条第1款所列四类区域或其他需要特别保护区域的区域状态"]
  OutfallRegion.outside

@[legal_model] def outfallRegions : LegalModel (List OutfallRegion) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 349, "1"⟩,
        "在自然保护地、重要渔业水域、海水浴场、生态保护红线区域及其他需要特别保护的区域，禁止新设工业排污口和城镇污水集中处理设施排污口；法律、行政法规另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "第1款前半句明列四类区域，并以“其他需要特别保护的区域”兜底，共形成五类受保护区域范围。"
     scopeNote := "仅列本款受保护区域类别；具体地块或海域是否实际属于某类区域须另行核定。"
     externalFacts := ["具体区域是否属于自然保护地、重要渔业水域、海水浴场、生态保护红线区域或其他需要特别保护的区域。"] },
   [.protectedArea, .importantFisheryWater, .bathingBeach, .ecologicalRedline, .otherSpecial]⟩

@[legal_model] def outfallRegionTerms : LegalModel.EnumerationMapping outfallRegions :=
  { entries := [("自然保护地", [.protectedArea]),
      ("重要渔业水域", [.importantFisheryWater]),
      ("海水浴场", [.bathingBeach]),
      ("生态保护红线区域", [.ecologicalRedline]),
      ("其他需要特别保护的区域", [.otherSpecial])] }

@[legal_model, legal_non_action] inductive OutfallType where
  | industrial | urbanTreatment | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第349条第1款禁止新设的工业排污口和城镇污水集中处理设施排污口"]
  OutfallType.other

@[legal_model] def outfallTypes : LegalModel (List OutfallType) :=
  ⟨{ source := outfallRegions.reading.source
     methods := [.literal]
     conclusion := "禁止新设的排污口仅限工业排污口与城镇污水集中处理设施排污口两类。"
     scopeNote := "仅列第1款禁止新设的两类排污口；农业排口等其他类型不在本款禁止范围内。"
     externalFacts := ["拟设排污口是否属于工业排污口或城镇污水集中处理设施排污口。"] },
   [.industrial, .urbanTreatment]⟩

@[legal_model] def outfallTypeTerms : LegalModel.EnumerationMapping outfallTypes :=
  { entries := [("工业排污口", [.industrial]),
      ("城镇污水集中处理设施排污口", [.urbanTreatment])] }

@[legal_auxiliary "把未核定的区域选择映射为三值事实状态"]
private def outfallRegionStatus : Option OutfallRegion → FactStatus
  | none => .undetermined
  | some .outside => .negated
  | some _ => .established

@[legal_auxiliary "把排污口类型映射为是否属于本款禁止的两类"]
private def outfallTypeStatus : OutfallType → FactStatus
  | .industrial | .urbanTreatment => .established
  | .other => .negated

@[legal_model] def newOutfallProhibition :
    LegalModel (Option OutfallRegion → OutfallType → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := outfallRegions.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨outfallTypes.reading.source, .relatedProvision,
       "同款禁止新设的两类排污口。"⟩]
     conclusion := "拟设排污口位于明列区域或其他需要特别保护区域、属于工业排污口或城镇污水集中处理设施排污口且系新设的，落入禁止；存在法律、行政法规另有规定时不落入禁止。"
     scopeNote := "仅核第349条第1款新设禁止；不把既有排污口、农业排口或其他排污口纳入禁止，也不判断第2款深水离岸设置要求。"
     externalFacts := ["具体区域类别、排污口类型、是否为新设，以及是否存在法律、行政法规另有规定的例外。"] },
   fun region kind novel exception =>
     (outfallRegionStatus region).and
       ((outfallTypeStatus kind).and (novel.and exception.not))⟩

theorem new_outfall_prohibition_iff (region : Option OutfallRegion) (kind : OutfallType)
    (novel exception : FactStatus) :
    newOutfallProhibition.expected region kind novel exception = .established ↔
      (match region with
       | none => False
       | some .outside => False
       | some _ => True) ∧
      (kind = .industrial ∨ kind = .urbanTreatment) ∧
      novel = .established ∧ exception = .negated := by
  cases region with
  | none => cases kind <;> cases novel <;> cases exception <;> decide
  | some r => cases r <;> cases kind <;> cases novel <;> cases exception <;> decide

theorem new_outfall_exception_defeats (region : Option OutfallRegion) (kind : OutfallType)
    (novel : FactStatus) :
    newOutfallProhibition.expected region kind novel .established = .negated := by
  cases region with
  | none => cases kind <;> cases novel <;> decide
  | some r => cases r <;> cases kind <;> cases novel <;> decide

example : newOutfallProhibition.expected none .industrial .established .negated = .undetermined := by
  decide

/-! ## 第352条：向海域排放的禁止物质与“严格控制”边界 -/

@[legal_model, legal_non_action] inductive DischargeSubstance where
  | oil | acid | alkali | highlyToxicWaste | radioactive | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第352条明列的油类、酸液、碱液、剧毒废液、放射性废水或第3款受控废水"]
  DischargeSubstance.other

@[legal_model] def dischargeSubstances : LegalModel (List DischargeSubstance) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 352, "1"⟩,
        "禁止向海域排放油类、酸液、碱液、剧毒废液。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", 352, "2"⟩,
          "禁止向海域排放污染海洋环境、破坏海洋生态的放射性废水。"⟩, .relatedProvision,
        "第2款单列放射性废水并附加污染环境、破坏生态条件。"⟩]
     conclusion := "第352条明列的五类物质包括第1款油类、酸液、碱液、剧毒废液及第2款放射性废水。"
     scopeNote := "仅列本条第1、2款禁止物质；第3款严格控制对象不列入绝对禁止清单。"
     externalFacts := ["排放物是否属于油类、酸液、碱液、剧毒废液或放射性废水。"] },
   [.oil, .acid, .alkali, .highlyToxicWaste, .radioactive]⟩

@[legal_model] def dischargeSubstanceTerms : LegalModel.EnumerationMapping dischargeSubstances :=
  { entries := [("油类", [.oil]), ("酸液", [.acid]), ("碱液", [.alkali]),
      ("剧毒废液", [.highlyToxicWaste]), ("放射性废水", [.radioactive])] }

@[legal_model] def seaDischargeRules :
    LegalModel (DischargeSubstance → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := dischargeSubstances.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨dischargeSubstances.reading.source.atPosition 352 "2"
          "禁止向海域排放污染海洋环境、破坏海洋生态的放射性废水。", .relatedProvision,
        "第2款放射性废水的禁止以污染海洋环境、破坏海洋生态为条件。"⟩,
       ⟨dischargeSubstances.reading.source.atPosition 352 "3"
          "严格控制向海域排放含有不易降解的有机物和重金属的废水。", .relatedProvision,
        "第3款仅要求严格控制，未设绝对禁止。"⟩]
     conclusion := "第1款四类物质向海域排放绝对禁止；第2款放射性废水须同时具备污染海洋环境、破坏海洋生态条件；第3款仅触发严格控制义务，不当然构成禁止。"
     scopeNote := "仅核第352条；不把“严格控制”解释为绝对禁止，也不为第2款条件设定阈值或指标。"
     externalFacts := ["排放物质类别、是否向海域排放、放射性废水是否污染海洋环境或破坏海洋生态、是否属于含有不易降解有机物和重金属的废水。"] },
   fun substance toSea radioactiveHarmful controlled =>
     let forbidden := match substance with
       | .oil | .acid | .alkali | .highlyToxicWaste => toSea
       | .radioactive => toSea.and radioactiveHarmful
       | .other => .negated
     (forbidden, toSea.and controlled)⟩

theorem sea_discharge_forbidden_iff (substance : DischargeSubstance)
    (toSea radioactiveHarmful controlled : FactStatus) :
    (seaDischargeRules.expected substance toSea radioactiveHarmful controlled).1 = .established ↔
      ((substance = .oil ∨ substance = .acid ∨ substance = .alkali ∨
          substance = .highlyToxicWaste) ∧ toSea = .established) ∨
        (substance = .radioactive ∧ toSea = .established ∧
          radioactiveHarmful = .established) := by
  cases substance <;> cases toSea <;> cases radioactiveHarmful <;> cases controlled <;> decide

theorem strict_control_not_prohibition (toSea radioactiveHarmful controlled : FactStatus) :
    (seaDischargeRules.expected .other toSea radioactiveHarmful controlled).1 = .negated := by
  simp [seaDischargeRules]

theorem strict_control_trigger_iff (toSea controlled : FactStatus) :
    (seaDischargeRules.expected .other toSea .negated controlled).2 = .established ↔
      toSea = .established ∧ controlled = .established := by
  simp [seaDischargeRules, FactStatus.and_eq_established_iff]

example : (seaDischargeRules.expected .radioactive .established .undetermined .negated).1 =
    .undetermined := by
  decide

/-! ## 第353条：含病原体污水排海前的处理与达标 -/

@[legal_model, legal_non_action] inductive PathogenSewage where
  | medical | domestic | industrial | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第353条明列的医疗污水、生活污水或工业废水"]
  PathogenSewage.other

@[legal_model] def pathogenSewageTypes : LegalModel (List PathogenSewage) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 353, "1"⟩,
        "含病原体的医疗污水、生活污水和工业废水应当经过处理，符合有关排放标准后，方可排入海域。"⟩
     methods := [.literal]
     conclusion := "第353条明列医疗污水、生活污水和工业废水三类含病原体污水。"
     scopeNote := "仅列三类污水；病原体存在及其余污水类型须另行核定，排放标准由外部标准核定。"
     externalFacts := ["污水是否含病原体、是否属于医疗污水、生活污水或工业废水。"] },
   [.medical, .domestic, .industrial]⟩

@[legal_model] def pathogenSewageTypeTerms : LegalModel.EnumerationMapping pathogenSewageTypes :=
  { entries := [("医疗污水", [.medical]),
      ("生活污水", [.domestic]),
      ("工业废水", [.industrial])] }

@[legal_auxiliary "把污水类别映射为是否属于第353条明列三类"]
private def pathogenSewageStatus : PathogenSewage → FactStatus
  | .other => .negated
  | _ => .established

@[legal_model] def pathogenDischarge :
    LegalModel (PathogenSewage → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := pathogenSewageTypes.reading.source
     methods := [.literal, .systematic]
     conclusion := "属于三类污水且含病原体的，须先经处理并符合有关排放标准，方可排入海域；缺少处理或不符合标准即构成违反。"
     scopeNote := "仅核第353条排放前置条件；不判断排放标准的具体指标，不把处理完成等同于标准达标。"
     externalFacts := ["是否含病原体、污水类别、是否已排入海域、是否经过处理、是否符合有关排放标准。"] },
   fun kind pathogen discharged treated meetsStandard =>
     (pathogenSewageStatus kind).and
       (pathogen.and (discharged.and (treated.not.or meetsStandard.not)))⟩

theorem pathogen_violation_iff (kind : PathogenSewage) (pathogen discharged treated
    meetsStandard : FactStatus) :
    pathogenDischarge.expected kind pathogen discharged treated meetsStandard = .established ↔
      kind ≠ .other ∧ pathogen = .established ∧ discharged = .established ∧
        (treated = .negated ∨ meetsStandard = .negated) := by
  simp only [pathogenDischarge, pathogenSewageStatus, FactStatus.and_eq_established_iff,
    or_established_iff, not_established_iff]
  cases kind <;> simp

theorem pathogen_standard_pending (kind : PathogenSewage) (pathogen discharged : FactStatus)
    (covered : kind ≠ .other) (hp : pathogen = .established)
    (hd : discharged = .established) :
    pathogenDischarge.expected kind pathogen discharged .established .undetermined =
      .undetermined := by
  cases kind <;> cases pathogen <;> cases discharged <;>
    simp_all [pathogenDischarge, pathogenSewageStatus, FactStatus.not, FactStatus.and,
      FactStatus.or]

example : pathogenDischarge.expected .medical .established .established .established .negated =
    .established := by
  decide

/-! ## 第357条：岸滩固体废物弃置、堆放、处理禁止 -/

@[legal_model, legal_non_action] inductive ShoreWasteActivity where
  | dump | stack | treat | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第357条第2款弃置、堆放或处理固体废物的其他活动"]
  ShoreWasteActivity.other

@[legal_model] def shoreWasteActivities : LegalModel (List ShoreWasteActivity) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 357, "2"⟩,
        "禁止在岸滩弃置、堆放或者处理固体废物；法律、行政法规另有规定的除外。"⟩
     methods := [.literal, .systematic]
     conclusion := "第357条第2款禁止在岸滩实施弃置、堆放、处理固体废物三类行为，并以法律、行政法规另有规定为例外。"
     scopeNote := "仅列第2款禁止的三类行为；固体废物是否属于法定范围另行核定，第1款陆域防止义务另核。"
     externalFacts := ["具体活动是否属于弃置、堆放或处理固体废物，以及是否存在法律、行政法规另有规定的例外。"] },
   [.dump, .stack, .treat]⟩

@[legal_model] def shoreWasteActivityTerms : LegalModel.EnumerationMapping shoreWasteActivities :=
  { entries := [("弃置", [.dump]), ("堆放", [.stack]), ("处理", [.treat])] }

@[legal_auxiliary "把岸滩活动类别映射为是否属于第357条第2款明列三类"]
private def shoreWasteStatus : ShoreWasteActivity → FactStatus
  | .other => .negated
  | _ => .established

@[legal_model] def shoreSolidWasteProhibition :
    LegalModel (ShoreWasteActivity → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := shoreWasteActivities.reading.source
     methods := [.literal, .systematic]
     conclusion := "在岸滩实施明列三类废物行为且无法律、行政法规另有规定的，构成禁止。"
     scopeNote := "只核第357条第2款；不判断“岸滩”范围或固体废物定义，不把沿海陆域第1款义务并入本条禁止。"
     externalFacts := ["活动地点是否属于岸滩、活动类别，以及是否存在法律、行政法规另有规定的例外。"] },
   fun activity onBeach exception =>
     (onBeach.and (shoreWasteStatus activity)).and exception.not⟩

theorem shore_waste_prohibition_iff (activity : ShoreWasteActivity) (onBeach exception : FactStatus) :
    shoreSolidWasteProhibition.expected activity onBeach exception = .established ↔
      activity ≠ .other ∧ onBeach = .established ∧ exception = .negated := by
  cases activity <;> cases onBeach <;> cases exception <;> decide

theorem shore_waste_exception_defeats (activity : ShoreWasteActivity) (onBeach : FactStatus) :
    shoreSolidWasteProhibition.expected activity onBeach .established = .negated := by
  cases activity <;> cases onBeach <;> decide

/-! ## 第359条：危险废物过境转移与管辖其他海域事先书面同意 -/

@[legal_model, legal_non_action] inductive TransitZone where
  | internalWaters | territorialSea | otherJurisdiction | outside
  deriving DecidableEq

attribute [legal_auxiliary "已查明不属于第359条内水、领海或中华人民共和国管辖的其他海域"]
  TransitZone.outside

@[legal_model] def transitZones : LegalModel (List TransitZone) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 359, "1"⟩,
        "禁止经中华人民共和国内水、领海过境转移危险废物。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", 359, "2"⟩,
          "经中华人民共和国管辖的其他海域转移危险废物的，应当事先取得国务院生态环境主管部门的书面同意。"⟩,
        .relatedProvision, "第2款另定管辖其他海域转移危险废物的事先书面同意要求。"⟩,
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", 359, "3"⟩,
          "本法所称内水，是指我国领海基线向内陆一侧的所有海域。"⟩, .relatedProvision,
        "第3款定义内水范围。"⟩]
     conclusion := "第359条按海域位置分为内水、领海与中华人民共和国管辖的其他海域三类，分别适用绝对禁止与事先书面同意要求。"
     scopeNote := "仅列第359条海域类别；领海基线、具体海域归属及危险废物属性另行核定。"
     externalFacts := ["具体海域是否属于内水、领海或中华人民共和国管辖的其他海域，以及所转移物质是否属于危险废物。"] },
   [.internalWaters, .territorialSea, .otherJurisdiction]⟩

@[legal_model] def transitZoneTerms : LegalModel.EnumerationMapping transitZones :=
  { entries := [("内水", [.internalWaters]), ("领海", [.territorialSea]),
      ("中华人民共和国管辖的其他海域", [.otherJurisdiction])] }

@[legal_auxiliary "把未核定的海域选择映射为是否位于内水或领海"]
private def internalTerritorialStatus : Option TransitZone → FactStatus
  | none => .undetermined
  | some .internalWaters => .established
  | some .territorialSea => .established
  | some _ => .negated

@[legal_auxiliary "把未核定的海域选择映射为是否位于中华人民共和国管辖的其他海域"]
private def otherJurisdictionStatus : Option TransitZone → FactStatus
  | none => .undetermined
  | some .otherJurisdiction => .established
  | some _ => .negated

@[legal_model] def hazardousWasteTransit :
    LegalModel (Option TransitZone → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := transitZones.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨transitZones.reading.source.atPosition 359 "2"
          "经中华人民共和国管辖的其他海域转移危险废物的，应当事先取得国务院生态环境主管部门的书面同意。",
        .relatedProvision, "第2款另定其他海域事先书面同意要求。"⟩,
       ⟨transitZones.reading.source.atPosition 359 "3"
          "本法所称内水，是指我国领海基线向内陆一侧的所有海域。", .relatedProvision,
        "第3款定义内水。"⟩]
     conclusion := "经内水、领海过境转移危险废物的绝对禁止；经管辖其他海域转移危险废物的，须在转移前取得国务院生态环境主管部门书面同意，未事先取得即构成违反。"
     scopeNote := "分别核内水、领海与管辖其他海域两类规则；不把第1款过境转移的绝对禁止扩张到管辖其他海域，也不把第2款书面同意要求套用于内水、领海。"
     externalFacts := ["海域类别、是否属于危险废物、是否实施过境转移或其他海域转移、是否取得书面同意及取得时间是否在转移之前。"] },
   fun zone dangerous transit other consent before =>
     let internalProhibition :=
       (internalTerritorialStatus zone).and (dangerous.and transit)
     let consentOK := consent.and before
     let otherBreach :=
       (otherJurisdictionStatus zone).and (dangerous.and (other.and consentOK.not))
     (internalProhibition, otherBreach)⟩

theorem hazardous_transit_iff (zone : Option TransitZone) (dangerous transit other
    consent before : FactStatus) :
    (hazardousWasteTransit.expected zone dangerous transit other consent before).1 =
      .established ↔
      (zone = some .internalWaters ∨ zone = some .territorialSea) ∧
        dangerous = .established ∧ transit = .established := by
  cases zone with
  | none => cases dangerous <;> cases transit <;> cases other <;> cases consent <;> cases before <;> decide
  | some z =>
    cases z <;> cases dangerous <;> cases transit <;> cases other <;> cases consent <;>
      cases before <;> decide

theorem hazardous_other_sea_iff (zone : Option TransitZone) (dangerous transit other
    consent before : FactStatus) :
    (hazardousWasteTransit.expected zone dangerous transit other consent before).2 =
      .established ↔
      zone = some .otherJurisdiction ∧ dangerous = .established ∧ other = .established ∧
        (consent = .negated ∨ before = .negated) := by
  cases zone with
  | none => cases dangerous <;> cases transit <;> cases other <;> cases consent <;> cases before <;> decide
  | some z =>
    cases z <;> cases dangerous <;> cases transit <;> cases other <;> cases consent <;>
      cases before <;> decide

theorem hazardous_written_consent_must_precede (consent : FactStatus) :
    (hazardousWasteTransit.expected (some .otherJurisdiction) .established .negated
      .established consent .negated).2 = .established := by
  cases consent <;> decide

theorem hazardous_zone_unknown_pending :
    (hazardousWasteTransit.expected none .established .established .established
        .undetermined .undetermined).1 = .undetermined ∧
      (hazardousWasteTransit.expected none .established .established .established
        .undetermined .undetermined).2 = .undetermined := by
  decide

example : (hazardousWasteTransit.expected (some .internalWaters) .established .established
    .negated .established .established).1 = .established := by
  decide

/-! ## 第363条：沿海陆域不符合国家产业政策的严重污染生产项目 -/

@[legal_model, legal_non_action] inductive CoastalProject where
  | pulpPaper | chemical | printingDyeing | leather | electroplating | brewing
  | oilRefining | shoreShipbreaking | otherHeavilyPolluting | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第363条明列八类及其他严重污染海洋环境生产项目的其他生产项目"]
  CoastalProject.other

@[legal_model] def coastalProjects : LegalModel (List CoastalProject) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 363, "1"⟩,
        "禁止在沿海陆域建设不符合国家产业政策的化学制浆造纸、化工、印染、制革、电镀、酿造、炼油、岸边冲滩拆船及其他严重污染海洋环境的生产项目。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_07_001", "2026-08-15", 357, "3"⟩,
       "本法所称沿海陆域，是指与海岸相连，或者通过管道、沟、渠、设施，直接或者间接向海洋排放污染物及其相关活动的一带区域。"⟩,
       .relatedProvision, "第357条第3款定义沿海陆域，用于核定本条规定的地域范围。"⟩]
     conclusion := "第363条明列八类生产项目，并以“其他严重污染海洋环境的生产项目”兜底，共九类项目范围。"
     scopeNote := "仅列生产项目类别；具体项目是否属于明列类型或其他严重污染项目、是否符合国家产业政策须另行核定。"
     externalFacts := ["拟建项目类别、是否位于沿海陆域、是否符合国家产业政策。"] },
   [.pulpPaper, .chemical, .printingDyeing, .leather, .electroplating, .brewing,
     .oilRefining, .shoreShipbreaking, .otherHeavilyPolluting]⟩

@[legal_model] def coastalProjectTerms : LegalModel.EnumerationMapping coastalProjects :=
  { entries := [("化学制浆造纸", [.pulpPaper]), ("化工", [.chemical]),
      ("印染", [.printingDyeing]), ("制革", [.leather]),
      ("电镀", [.electroplating]), ("酿造", [.brewing]),
      ("炼油", [.oilRefining]), ("岸边冲滩拆船", [.shoreShipbreaking]),
      ("其他严重污染海洋环境的生产项目", [.otherHeavilyPolluting])] }

@[legal_auxiliary "把生产项目类别映射为是否属于第363条明列或兜底的九类项目"]
private def coastalProjectStatus : CoastalProject → FactStatus
  | .other => .negated
  | _ => .established

@[legal_model] def coastalHeavyProjectProhibition :
    LegalModel (CoastalProject → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := coastalProjects.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨coastalProjects.reading.source.atPosition 357 "3"
       "本法所称沿海陆域，是指与海岸相连，或者通过管道、沟、渠、设施，直接或者间接向海洋排放污染物及其相关活动的一带区域。",
       .relatedProvision, "同法第357条第3款界定沿海陆域。"⟩]
     conclusion := "在沿海陆域建设属于九类范围且不符合国家产业政策的生产项目的，构成禁止；符合国家产业政策的不落入本条禁止。"
     scopeNote := "仅核第363条；不判断国家产业政策的具体内容，也不把沿海陆域等同于岸滩或海域。"
     externalFacts := ["项目是否属于明列八类或其他严重污染海洋环境生产项目、是否位于沿海陆域、是否符合国家产业政策。"] },
   fun project coastalLand conformsPolicy =>
     (coastalProjectStatus project).and (coastalLand.and conformsPolicy.not)⟩

theorem coastal_project_prohibition_iff (project : CoastalProject) (coastalLand
    conformsPolicy : FactStatus) :
    coastalHeavyProjectProhibition.expected project coastalLand conformsPolicy = .established ↔
      project ≠ .other ∧ coastalLand = .established ∧ conformsPolicy = .negated := by
  cases project <;> cases coastalLand <;> cases conformsPolicy <;> decide

theorem coastal_project_policy_conforming (project : CoastalProject) (coastalLand : FactStatus) :
    coastalHeavyProjectProhibition.expected project coastalLand .established = .negated := by
  cases project <;> cases coastalLand <;> decide

theorem coastal_project_policy_pending (project : CoastalProject)
    (covered : project ≠ .other) :
    coastalHeavyProjectProhibition.expected project .established .undetermined = .undetermined := by
  cases project <;> simp_all [coastalHeavyProjectProhibition, coastalProjectStatus,
    FactStatus.not, FactStatus.and]

/-! ## 第371条：海洋倾倒许可、个人与境外废弃物禁止 -/

@[legal_model, legal_non_action] inductive DumpingActor where
  | individual | unit | other
  deriving DecidableEq

attribute [legal_auxiliary "不属于第371条任何个人或产生废弃物的单位的其他主体"]
  DumpingActor.other

@[legal_model] def dumpingActors : LegalModel (List DumpingActor) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 371, "1"⟩,
        "任何个人和未经批准的单位，不得向中华人民共和国管辖海域倾倒任何废弃物。"⟩
     methods := [.literal]
     conclusion := "第371条第1款分别规定任何个人与未经批准的单位两类不得倾倒主体，第2款许可程序针对产生废弃物的单位。"
     scopeNote := "仅列个人与单位两类主体；境外废弃物禁止另见第4款，不据此判断单位内部人员归属。"
     externalFacts := ["倾倒主体是否属于个人或单位。"] },
   [.individual, .unit]⟩

@[legal_model] def dumpingActorTerms : LegalModel.EnumerationMapping dumpingActors :=
  { entries := [("个人", [.individual]), ("单位", [.unit])] }

@[legal_auxiliary "把未核定的倾倒主体选择映射为是否属于个人"]
private def actorIndividualStatus : Option DumpingActor → FactStatus
  | none => .undetermined
  | some .individual => .established
  | some _ => .negated

@[legal_auxiliary "把未核定的倾倒主体选择映射为是否属于单位"]
private def actorUnitStatus : Option DumpingActor → FactStatus
  | none => .undetermined
  | some .unit => .established
  | some _ => .negated

@[legal_model] def oceanDumpingProhibition :
    LegalModel (FactStatus → FactStatus → Option DumpingActor → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := dumpingActors.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", 371, "2"⟩,
          "需要倾倒废弃物的，产生废弃物的单位应当向国务院生态环境主管部门海域派出机构提出书面申请，并出具废弃物特性和成分检验报告，取得倾倒许可证后，方可倾倒。"⟩,
        .relatedProvision, "第2款许可路径限于产生废弃物的单位。"⟩,
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", 371, "4"⟩,
          "禁止中华人民共和国境外的废弃物在中华人民共和国管辖海域倾倒。"⟩,
        .relatedProvision, "第4款绝对禁止境外废弃物在管辖海域倾倒。"⟩]
     conclusion := "向中华人民共和国管辖海域倾倒废弃物的，境外废弃物绝对禁止；个人倾倒绝对禁止；单位未取得倾倒许可证即倾倒构成违反；取得许可证的单位倾倒不因本模型落入第1款、第2款禁止。"
     scopeNote := "仅核第371条第1、2、4款；不判断许可证条件遵守（第375条）或倾倒区限制，也不把第2款程序扩张到个人。"
     externalFacts := ["是否在中华人民共和国管辖海域、是否实施倾倒、废弃物是否来自境外、主体是否为个人或单位、单位是否取得倾倒许可证。"] },
   fun inJurisdiction dumping actor permit foreign =>
     let actorBreach :=
       (actorIndividualStatus actor).or ((actorUnitStatus actor).and permit.not)
     (inJurisdiction.and dumping).and (foreign.or actorBreach)⟩

theorem ocean_dumping_violation_iff (inJurisdiction dumping foreign : FactStatus)
    (actor : Option DumpingActor) (permit : FactStatus) :
    oceanDumpingProhibition.expected inJurisdiction dumping actor permit foreign = .established ↔
      inJurisdiction = .established ∧ dumping = .established ∧
        (foreign = .established ∨
          match actor with
          | some .individual => True
          | some .unit => permit = .negated
          | _ => False) := by
  cases actor with
  | none =>
    cases inJurisdiction <;> cases dumping <;> cases foreign <;> cases permit <;> decide
  | some a =>
    cases a <;> cases inJurisdiction <;> cases dumping <;> cases foreign <;> cases permit <;> decide

theorem ocean_dumping_individual_cannot_use_permit (permit foreign : FactStatus) :
    oceanDumpingProhibition.expected .established .established (some .individual) permit foreign =
      .established := by
  cases permit <;> cases foreign <;> decide

theorem ocean_dumping_foreign_absolute (actor : Option DumpingActor) (permit : FactStatus) :
    oceanDumpingProhibition.expected .established .established actor permit .established =
      .established := by
  cases actor with
  | none => cases permit <;> decide
  | some a => cases a <;> cases permit <;> decide

@[legal_model] def oceanDumpingProcedure :
    LegalModel (Option DumpingActor → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := dumpingActors.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨dumpingActors.reading.source.atPosition 371 "2"
       "需要倾倒废弃物的，产生废弃物的单位应当向国务院生态环境主管部门海域派出机构提出书面申请，并出具废弃物特性和成分检验报告，取得倾倒许可证后，方可倾倒。",
       .relatedProvision, "第2款书面申请、检验报告与倾倒许可证三项要求。"⟩]
     conclusion := "产生废弃物的单位需要倾倒的，须提出书面申请、出具废弃物特性和成分检验报告并取得倾倒许可证后，方可倾倒；三项均须具备。"
     scopeNote := "仅核第371条第2款单位申请程序；个人不适用该许可路径，具体受理与审查机关职权另核。"
     externalFacts := ["主体是否为单位、是否需要倾倒废弃物、是否提出书面申请、是否出具废弃物特性和成分检验报告、是否取得倾倒许可证。"] },
   fun actor needs application report permit =>
     let applies := (actorUnitStatus actor).and needs
     let documentsOK := application.and (report.and permit)
     (applies, applies.and documentsOK.not)⟩

theorem ocean_dumping_procedure_iff (actor : Option DumpingActor) (needs application report
    permit : FactStatus) :
    (oceanDumpingProcedure.expected actor needs application report permit).2 = .established ↔
      actor = some .unit ∧ needs = .established ∧
        (application = .negated ∨ report = .negated ∨ permit = .negated) := by
  cases actor with
  | none => cases needs <;> cases application <;> cases report <;> cases permit <;> decide
  | some a =>
    cases a <;> cases needs <;> cases application <;> cases report <;> cases permit <;> decide

theorem ocean_dumping_report_alone_insufficient (application permit : FactStatus) :
    (oceanDumpingProcedure.expected (some .unit) .established application .negated permit).2 =
      .established := by
  cases application <;> cases permit <;> decide

theorem ocean_dumping_actor_unknown_pending :
    oceanDumpingProhibition.expected .established .established none .negated .negated =
        .undetermined ∧
      oceanDumpingProhibition.expected .established .established none .established .negated =
        .undetermined ∧
      (oceanDumpingProcedure.expected none .established .negated .negated .negated).1 =
        .undetermined ∧
      (oceanDumpingProcedure.expected none .established .negated .negated .negated).2 =
        .undetermined := by
  decide

/-! ## 第379条：海上焚烧定义、正常操作除外及放射性物质海上处置 -/

@[legal_model] def seaIncineration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 379, "1"⟩,
        "禁止海上焚烧废弃物。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_07_001", "2026-08-15", 379, "3"⟩,
       "本法所称海上焚烧，是指以热摧毁为目的，在海上焚烧设施上，故意焚烧废弃物或者其他物质的行为，但是船舶、平台或者其他人工构造物正常操作中所附带发生的行为除外。"⟩,
       .relatedProvision, "第3款界定海上焚烧的设施、目的、故意与正常操作附带行为除外。"⟩]
     conclusion := "海上焚烧须同时具备在海上、在海上焚烧设施上、以热摧毁为目的、故意及焚烧废弃物；船舶、平台或其他人工构造物正常操作中所附带发生的行为不在定义范围内。"
     scopeNote := "第1款禁止对象文字为废弃物；第3款定义另提其他物质，是否将第1款禁止扩张至非废弃物物质留待法学复核，本模型只以焚烧废弃物为禁止对象。"
     externalFacts := ["行为是否发生在海上、是否在海上焚烧设施上、是否以热摧毁为目的、是否故意、焚烧对象是否为废弃物，以及是否属于正常操作中所附带发生的行为。"] },
   fun atSea facility thermalPurpose intentional objectIsWaste incidental =>
     atSea.and (facility.and (thermalPurpose.and
       (intentional.and (objectIsWaste.and incidental.not))))⟩

theorem sea_incineration_prohibition_iff (atSea facility thermalPurpose intentional
    objectIsWaste incidental : FactStatus) :
    seaIncineration.expected atSea facility thermalPurpose intentional objectIsWaste
      incidental = .established ↔
      atSea = .established ∧ facility = .established ∧ thermalPurpose = .established ∧
        intentional = .established ∧ objectIsWaste = .established ∧ incidental = .negated := by
  simp [seaIncineration, FactStatus.and_eq_established_iff, not_established_iff]

theorem sea_incineration_incidental_excluded (atSea facility thermalPurpose intentional
    objectIsWaste : FactStatus) :
    seaIncineration.expected atSea facility thermalPurpose intentional objectIsWaste
      .established = .negated := by
  simp [seaIncineration, FactStatus.not, and_negated]

theorem sea_incineration_incidental_pending (atSea facility thermalPurpose intentional
    objectIsWaste : FactStatus)
    (h1 : atSea = .established) (h2 : facility = .established)
    (h3 : thermalPurpose = .established) (h4 : intentional = .established)
    (h5 : objectIsWaste = .established) :
    seaIncineration.expected atSea facility thermalPurpose intentional objectIsWaste
      .undetermined = .undetermined := by
  subst h1; subst h2; subst h3; subst h4; subst h5; decide

@[legal_model] def radioactiveSeaDisposal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 379, "2"⟩,
        "禁止在海上处置污染海洋环境、破坏海洋生态的放射性废物或者其他放射性物质。"⟩
     methods := [.literal]
     conclusion := "在海上处置放射性废物或其他放射性物质，且该处置污染海洋环境、破坏海洋生态的，构成禁止。"
     scopeNote := "仅核第379条第2款；放射性废物、其他放射性物质的认定及污染海洋环境、破坏海洋生态的认定均属外部核定，不设定数值阈值。"
     externalFacts := ["是否在海上实施处置、处置对象是否为放射性废物或其他放射性物质、是否污染海洋环境或破坏海洋生态。"] },
   fun disposal radioactive pollutesOrDamages =>
     disposal.and (radioactive.and pollutesOrDamages)⟩

theorem radioactive_sea_disposal_iff (disposal radioactive pollutesOrDamages : FactStatus) :
    radioactiveSeaDisposal.expected disposal radioactive pollutesOrDamages = .established ↔
      disposal = .established ∧ radioactive = .established ∧ pollutesOrDamages = .established := by
  simp [radioactiveSeaDisposal, FactStatus.and_eq_established_iff]

example : radioactiveSeaDisposal.expected .established .established .undetermined = .undetermined := by
  decide

/-! ## 第384条：污染危害性货物船舶事先申报与批准 -/

@[legal_model] def hazardousCargoPort :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 384, "1"⟩,
        "载运具有污染危害性货物进出港口的船舶，其承运人、货物所有人或者代理人，应当事先向海事管理机构申报。经批准后，方可进出港口或者装卸作业。"⟩
     methods := [.literal, .systematic]
     conclusion := "载运污染危害性货物的船舶进出港口或者装卸作业，须事先向海事管理机构申报并取得批准；缺少事先申报或缺少批准均构成违反。"
     scopeNote := "仅核第384条申报与批准两项前置；承运人、货物所有人或者代理人之间具体由谁申报不在此分配，不判断污染危害性货物目录或海事管理机构职权。"
     externalFacts := ["所载货物是否具有污染危害性、是否实施进出港口或装卸作业、是否事先申报、是否取得批准。"] },
   fun hazardous portOperation priorDeclaration approval =>
     hazardous.and (portOperation.and (priorDeclaration.not.or approval.not))⟩

theorem hazardous_cargo_violation_iff (hazardous portOperation priorDeclaration
    approval : FactStatus) :
    hazardousCargoPort.expected hazardous portOperation priorDeclaration approval =
      .established ↔
      hazardous = .established ∧ portOperation = .established ∧
        (priorDeclaration = .negated ∨ approval = .negated) := by
  simp [hazardousCargoPort, FactStatus.and_eq_established_iff, or_established_iff,
    not_established_iff]

theorem hazardous_cargo_approval_does_not_cure (priorDeclaration : FactStatus) :
    hazardousCargoPort.expected .established .established priorDeclaration .established =
      priorDeclaration.not := by
  simp [hazardousCargoPort, FactStatus.not, FactStatus.established_and, or_negated]

/-! ## 第388条：冲滩拆船禁止、拆解部件不得入水与污染防治义务 -/

@[legal_model] def dismantlingControls :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 388, "1"⟩,
        "从事船舶拆解的单位，应当采取有效的污染防治措施，在船舶拆解前将船舶污染物减至最小量，对拆解产生的船舶污染物、废弃物和其他有害物质进行安全与环境无害化处置，防止污染海洋环境。拆解的船舶部件不得入水。"⟩
     methods := [.literal, .systematic]
     conclusion := "从事船舶拆解的单位须采取有效污染防治措施、拆解前将污染物减至最小量并安全与环境无害化处置拆解产生物；拆解的船舶部件不得入水。三项义务任一项未履行即构成防治义务违反，部件入水单独构成违反。"
     scopeNote := "仅核第388条第1款；不判断“有效”“减至最小量”“安全与环境无害化”的具体技术标准，第2款冲滩禁止另核。"
     externalFacts := ["主体是否从事船舶拆解、是否采取有效污染防治措施、是否在拆解前将船舶污染物减至最小量、是否安全与环境无害化处置、拆解部件是否入水。"] },
   fun unitEngaged effectivePrevention minimizedBefore safeDisposal partsEnterWater =>
     let measuresBreach := unitEngaged.and
       (effectivePrevention.not.or (minimizedBefore.not.or safeDisposal.not))
     let partsViolation := unitEngaged.and partsEnterWater
     (measuresBreach, partsViolation)⟩

theorem dismantling_controls_iff (unitEngaged effectivePrevention minimizedBefore
    safeDisposal partsEnterWater : FactStatus) :
    ((dismantlingControls.expected unitEngaged effectivePrevention minimizedBefore
        safeDisposal partsEnterWater).1 = .established ↔
      unitEngaged = .established ∧
        (effectivePrevention = .negated ∨ minimizedBefore = .negated ∨
          safeDisposal = .negated)) ∧
    ((dismantlingControls.expected unitEngaged effectivePrevention minimizedBefore
        safeDisposal partsEnterWater).2 = .established ↔
      unitEngaged = .established ∧ partsEnterWater = .established) := by
  simp only [dismantlingControls, FactStatus.and_eq_established_iff, or_established_iff,
    not_established_iff]
  simp

@[legal_model] def beachShipbreaking :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 388, "2"⟩,
        "禁止采取冲滩方式在海岸进行船舶拆解作业。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_07_001", "2026-08-15", 388, "1"⟩,
       "从事船舶拆解的单位，应当采取有效的污染防治措施，在船舶拆解前将船舶污染物减至最小量，对拆解产生的船舶污染物、废弃物和其他有害物质进行安全与环境无害化处置，防止污染海洋环境。拆解的船舶部件不得入水。"⟩,
       .relatedProvision, "第1款义务与第2款冲滩禁止并列，不因履行第1款而免除第2款禁止。"⟩]
     conclusion := "在海岸采取冲滩方式进行船舶拆解作业的，构成绝对禁止，无但书。"
     scopeNote := "仅核第388条第2款；不判断“冲滩方式”具体作业形态，也不把海岸限于岸滩。"
     externalFacts := ["作业是否在海岸实施、是否采取冲滩方式、是否属于船舶拆解作业。"] },
   fun onCoast beachMethod operation =>
     onCoast.and (beachMethod.and operation)⟩

theorem beach_shipbreaking_iff (onCoast beachMethod operation : FactStatus) :
    beachShipbreaking.expected onCoast beachMethod operation = .established ↔
      onCoast = .established ∧ beachMethod = .established ∧ operation = .established := by
  simp [beachShipbreaking, FactStatus.and_eq_established_iff]

theorem beach_breaking_not_cured_by_controls (partsEnterWater : FactStatus) :
    (dismantlingControls.expected .established .established .established .established
        partsEnterWater).1 = .negated ∧
      beachShipbreaking.expected .established .established .established = .established := by
  simp [dismantlingControls, beachShipbreaking, FactStatus.not, FactStatus.and,
    FactStatus.or]

example : beachShipbreaking.expected .established .established .undetermined = .undetermined := by
  decide

-- 防止条号、款号与引文因相邻条文错移而失去对应关系。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [outfallRegions.reading, outfallTypes.reading, newOutfallProhibition.reading,
      dischargeSubstances.reading, seaDischargeRules.reading,
      pathogenSewageTypes.reading, pathogenDischarge.reading,
      shoreWasteActivities.reading, shoreSolidWasteProhibition.reading,
      transitZones.reading, hazardousWasteTransit.reading,
      coastalProjects.reading, coastalHeavyProjectProhibition.reading,
      dumpingActors.reading, oceanDumpingProhibition.reading, oceanDumpingProcedure.reading,
      seaIncineration.reading, radioactiveSeaDisposal.reading,
      hazardousCargoPort.reading, dismantlingControls.reading, beachShipbreaking.reading].map positions =
      [[(349, "1")],
       [(349, "1")],
       [(349, "1"), (349, "1")],
       [(352, "1"), (352, "2")],
       [(352, "1"), (352, "2"), (352, "3")],
       [(353, "1")],
       [(353, "1")],
       [(357, "2")],
       [(357, "2")],
       [(359, "1"), (359, "2"), (359, "3")],
       [(359, "1"), (359, "2"), (359, "3")],
       [(363, "1"), (357, "3")],
       [(363, "1"), (357, "3")],
       [(371, "1")],
       [(371, "1"), (371, "2"), (371, "4")],
       [(371, "1"), (371, "2")],
       [(379, "1"), (379, "3")],
       [(379, "2")],
       [(384, "1")],
       [(388, "1")],
       [(388, "2"), (388, "1")]] := by decide

end CnLaw.Semantics.Ecology.EcologicalCode.MarinePollution
