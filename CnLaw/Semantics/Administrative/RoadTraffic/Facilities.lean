import CnLaw.Semantics.Administrative.RoadTraffic.Indications
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Generated.SkeletonProofs

/-! Law Arts. 28–30, 33–34 and Regulations Arts. 33–34, 36–37.
Queries identify local triggers, not the legality of conduct under every
source. Qualitative conditions remain inputs to be assessed at the site. -/
namespace CnLaw.Semantics.RoadTrafficFacilities

open RoadTrafficBorrowing (Fact)
open RoadTrafficIndications (Signal installationRulesApply crossingFacilityRequired)

@[legal_model, legal_non_action] inductive Intervention where
  | install | move | occupy | damage
  deriving DecidableEq, Repr

/-- Any individual or organisation. Live police commands are outside this list. -/
@[legal_model] def interventionBan (s : Signal) (_ : Intervention) (authorised : Fact) : Fact :=
  if installationRulesApply s then authorised.negate else .no

/-- Plants, billboards, pipelines and like objects beside roads or in dividers. -/
@[legal_model] def roadsideCompliant (adequateDistance blocksStreetLamp blocksTrafficLight blocksSign
    obstructsSight affectsPassage : Fact) : Fact :=
  adequateDistance.both (blocksStreetLamp.either (blocksTrafficLight.either
    (blocksSign.either (obstructsSight.either affectsPassage)))).negate

@[legal_model, legal_non_action] inductive Asset where
  | road | carPark | ancillary
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Phase where
  | planning | design | construction
  deriving DecidableEq, Repr

@[legal_model] def projectCompliant (_ : Asset) (_ : Phase) (safe freeFlow adjustmentNeeded
    timelyAdjustment : Fact) : Fact :=
  (safe.both freeFlow).both (adjustmentNeeded.negate.either timelyAdjustment)

/-- Law 29(2). A road in use with frequent crashes and a serious safety
hazard at a car park or ancillary facility are alternative findings. -/
@[legal_auxiliary "道交法第29条第2款三类隐患发现输入结构"] inductive Finding where
  | road (inUse frequentCrashes : Fact)
  | carPark (seriousHazard : Fact)
  | ancillary (seriousHazard : Fact)

@[legal_model] def Finding.qualifies : Finding → Fact
  | .road inUse crashes => inUse.both crashes
  | .carPark hazard | .ancillary hazard => hazard

@[legal_auxiliary "道交法第29条第2款隐患报告与处理义务分派标签"] inductive Response where
  | authorityReportPromptly | authorityRecommendPreventionAndRemediation
  | localGovernmentDecidePromptly

/-- Government action is assessed at the stage when a qualifying report
has reached it. A reporting duty alone does not prove actual receipt. -/
@[legal_model] def responseDuty (finding : Finding) (discoveredByTrafficAuthority reportReceived : Fact) :
    Response → Fact
  | .authorityReportPromptly | .authorityRecommendPreventionAndRemediation =>
      finding.qualifies.both discoveredByTrafficAuthority
  | .localGovernmentDecidePromptly => finding.qualifies.both reportReceived

@[legal_model] structure Damage where
  roadDamaged : Fact
  facilityDamagedOrLost : Fact
  discoveredByTrafficAuthority : Fact
  endangersTrafficSafety : Fact
  warningSignPresent : Fact

@[legal_auxiliary "道交法第30条道路设施损毁处置义务分派标签"] inductive DamageDuty where
  | maintainerOrManagerPostWarning | maintainerOrManagerRepairPromptly
  | trafficAuthorityTakePromptMeasures | trafficAuthorityDirectTraffic
  | trafficAuthorityNotifyMaintainerOrManager

@[legal_model] def Damage.existsAtSite (d : Damage) : Fact :=
  d.roadDamaged.either d.facilityDamagedOrLost

@[legal_model] def damageDuty (d : Damage) : DamageDuty → Fact
  | .maintainerOrManagerPostWarning | .maintainerOrManagerRepairPromptly => d.existsAtSite
  | .trafficAuthorityTakePromptMeasures | .trafficAuthorityDirectTraffic |
    .trafficAuthorityNotifyMaintainerOrManager =>
      d.existsAtSite.both (d.discoveredByTrafficAuthority.both
        (d.endangersTrafficSafety.both d.warningSignPresent.negate))

@[legal_auxiliary "三值逻辑合取引理"] private theorem both_yes (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem either_yes (x y : Fact) :
    x.either y = .yes ↔ x = .yes ∨ y = .yes := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑否定引理"] private theorem neg_yes (x : Fact) :
    x.negate = .yes ↔ x = .no := by cases x <;> decide

theorem police_response_iff (d : Damage) :
    damageDuty d .trafficAuthorityTakePromptMeasures = .yes ↔
      (d.roadDamaged = .yes ∨ d.facilityDamagedOrLost = .yes) ∧
      d.discoveredByTrafficAuthority = .yes ∧ d.endangersTrafficSafety = .yes ∧
      d.warningSignPresent = .no := by
  simp only [damageDuty, Damage.existsAtSite, both_yes, either_yes, neg_yes]

theorem warning_preserves_repair (d : Damage) :
    damageDuty { d with warningSignPresent := .yes } .trafficAuthorityDirectTraffic = .no ∧
    damageDuty { d with warningSignPresent := .yes } .maintainerOrManagerRepairPromptly =
      damageDuty d .maintainerOrManagerRepairPromptly := by
  refine ⟨?_, rfl⟩
  change d.existsAtSite.both (d.discoveredByTrafficAuthority.both
    (d.endangersTrafficSafety.both .no)) = .no
  cases d.existsAtSite <;> cases d.discoveredByTrafficAuthority <;>
    cases d.endangersTrafficSafety <;> decide

@[legal_auxiliary "道交法第33条第1款停车场配建与管理义务分派标签"] inductive ParkingDuty where
  | provideOrAddParking | promptlyRebuildOrExtend | noUnauthorisedClosureOrConversion

/-- Covered new construction, reconstruction or expansion, including public
buildings, commercial districts, housing and large or medium buildings. -/
@[legal_model] def parkingDuty (coveredDevelopment insufficientSpaces carParkInUse : Fact) : ParkingDuty → Fact
  | .provideOrAddParking => coveredDevelopment
  | .promptlyRebuildOrExtend => insufficientSpaces
  | .noUnauthorisedClosureOrConversion => carParkInUse

@[legal_auxiliary "跨道交法第33条第2款与实施条例第33条的泊位施划主体分类"] inductive Agency where
  | cityDepartment | otherRelevantDepartment | unrelated | unknown
  deriving DecidableEq, Repr

@[legal_model] structure ParkingSite where
  urbanRoad : Fact
  affectsPedestrians : Fact
  affectsVehicles : Fact

@[legal_model] def ParkingSite.suitable (s : ParkingSite) : Fact :=
  s.urbanRoad.both (s.affectsPedestrians.negate.both s.affectsVehicles.negate)

/-- A relevant municipal department is a relevant government department.
The other relevant category is conditional, not a claim that a particular
nonmunicipal body has jurisdiction. -/
@[legal_model] def lawMarking (a : Agency) (s : ParkingSite) : Fact :=
  s.suitable.both (match a with
    | .cityDepartment | .otherRelevantDepartment => .yes
    | .unrelated => .no
    | .unknown => .unknown)

@[legal_model] def regulationMarking (a : Agency) (s : ParkingSite) : Fact :=
  s.suitable.both (match a with
    | .cityDepartment => .yes
    | .otherRelevantDepartment | .unrelated => .no
    | .unknown => .unknown)

/-- Power to prescribe use times for the spaces under Regulations Art. 33. -/
@[legal_model] def regulationSetHours (a : Agency) (s : ParkingSite) : Fact := regulationMarking a s

theorem municipal_marking_iff (a : Agency) (s : ParkingSite) :
    regulationMarking a s = .yes ↔ a = .cityDepartment ∧ s.urbanRoad = .yes ∧
      s.affectsPedestrians = .no ∧ s.affectsVehicles = .no := by
  cases a <;> simp [regulationMarking, ParkingSite.suitable, both_yes, neg_yes]

theorem regulation_implies_law (a : Agency) (s : ParkingSite)
    (h : regulationMarking a s = .yes) : lawMarking a s = .yes := by
  have city := ((municipal_marking_iff a s).mp h).1
  subst a
  exact h

theorem marking_scope_difference_iff (a : Agency) (s : ParkingSite) :
    (lawMarking a s = .yes ∧ regulationMarking a s = .no) ↔
      a = .otherRelevantDepartment ∧ s.suitable = .yes := by
  unfold lawMarking regulationMarking
  cases a <;> cases s.suitable <;> decide

@[legal_model, legal_non_action] inductive Frontage where
  | school | kindergarten | hospital | elderCareHome | other | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非道交法第34条列举四类场所用于排除触发"] Frontage.other
attribute [legal_auxiliary "门前场所类别未知时的三值认识边界"] Frontage.unknown

@[legal_auxiliary "道交法第34条第1款门前人行横道与提示标志义务分派标签"] inductive FrontageDuty where
  | markCrosswalk | installReminderSign

@[legal_model] def frontageDuty (place : Frontage) (crossingFacilityExists : Fact) (_ : FrontageDuty) : Fact :=
  match place with
  | .school | .kindergarten | .hospital | .elderCareHome => crossingFacilityExists.negate
  | .other => .no
  | .unknown => Fact.unknown.both crossingFacilityExists.negate

/-- A planned tactile path on the sidewalk of a main urban road and the
national standard for any installed tactile path are separate checks. -/
@[legal_model] def tactileDuties (mainUrbanRoadSidewalk tactilePathInstalled : Fact) : Fact × Fact :=
  (mainUrbanRoadSidewalk, tactilePathInstalled)

@[legal_model, legal_non_action] inductive BusService where
  | publicBus | longDistanceCoach
  deriving DecidableEq, Repr

@[legal_auxiliary "实施条例第34条线路或车站开辟调整行为标签"] inductive BusChange where
  | openRoute | adjustRoute | openStation | adjustStation

@[legal_model] def busChangeCompliant (_ : BusService) (_ : BusChange) (meetsPlan safe freeFlow : Fact) : Fact :=
  meetsPlan.both (safe.both freeFlow)

@[legal_model, legal_non_action] inductive DangerousSegment where
  | sharpBend | steepSlope | cliffEdge | waterside | otherDanger | ordinary | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "等危险路段兜底类别"] DangerousSegment.otherDanger
attribute [legal_auxiliary "普通非危险路段用于排除触发"] DangerousSegment.ordinary
attribute [legal_auxiliary "路段危险属性未知时的三值认识边界"] DangerousSegment.unknown

@[legal_auxiliary "实施条例第36条危险路段警告与防护义务分派标签"] inductive Protection where
  | standardWarningSign | standardProtectiveFacility

/-- The responsible maintenance or management department owes both duties. -/
@[legal_model] def protectionDuty (segment : DangerousSegment) (_ : Protection) : Fact :=
  match segment with
  | .ordinary => .no
  | .unknown => .unknown
  | _ => .yes

/-- Duty of the competent sign or marking authority to improve promptly. -/
@[legal_model] def improvementDuty (nonstandard easyForMotorDriversToMisread : Fact) : Fact :=
  nonstandard.both easyForMotorDriversToMisread

@[legal_model] def lightingCompliant (meetsConstructionCode functional : Fact) : Fact :=
  meetsConstructionCode.both functional

theorem improvement_iff (nonstandard misread : Fact) :
    improvementDuty nonstandard misread = .yes ↔ nonstandard = .yes ∧ misread = .yes :=
  both_yes _ _

example : interventionBan (.light .motor) .move .no = .yes ∧
    interventionBan (.officer .gesture) .install .no = .no ∧
    interventionBan (.sign .warning) .occupy .unknown = .unknown ∧
    interventionBan (.marking .instruction) .damage .no = .yes ∧
    roadsideCompliant .yes .no .no .no .no .no = .yes ∧
    roadsideCompliant .yes .no .yes .no .no .no = .no := by decide

example : projectCompliant .road .planning .yes .yes .no .no = .yes ∧
    projectCompliant .ancillary .construction .yes .yes .yes .no = .no ∧
    responseDuty (.road .no .yes) .yes .no .authorityReportPromptly = .no ∧
    responseDuty (.road .yes .yes) .yes .no .authorityReportPromptly = .yes ∧
    responseDuty (.carPark .yes) .yes .no .authorityRecommendPreventionAndRemediation = .yes ∧
    responseDuty (.carPark .yes) .yes .no .localGovernmentDecidePromptly = .no ∧
    responseDuty (.ancillary .yes) .yes .yes .localGovernmentDecidePromptly = .yes ∧
    responseDuty (.road .yes .unknown) .yes .no .authorityReportPromptly = .unknown := by decide

@[legal_auxiliary "道路设施损毁示例场景常量"] private def loss : Damage :=
  ⟨.no, .yes, .yes, .yes, .no⟩

example : damageDuty loss .maintainerOrManagerPostWarning = .yes ∧
    damageDuty loss .trafficAuthorityNotifyMaintainerOrManager = .yes ∧
    damageDuty { loss with discoveredByTrafficAuthority := .no }
      .trafficAuthorityTakePromptMeasures = .no ∧
    damageDuty { loss with warningSignPresent := .unknown } .trafficAuthorityDirectTraffic = .unknown ∧
    damageDuty { loss with warningSignPresent := .yes } .maintainerOrManagerRepairPromptly = .yes := by decide

@[legal_auxiliary "城市道路泊位示例场景常量"] private def clearSite : ParkingSite :=
  ⟨.yes, .no, .no⟩

example : parkingDuty .yes .no .no .provideOrAddParking = .yes ∧
    parkingDuty .no .yes .yes .promptlyRebuildOrExtend = .yes ∧
    parkingDuty .no .no .yes .noUnauthorisedClosureOrConversion = .yes ∧
    regulationSetHours .cityDepartment clearSite = .yes ∧
    lawMarking .otherRelevantDepartment clearSite = .yes ∧
    regulationMarking .otherRelevantDepartment clearSite = .no ∧
    lawMarking .cityDepartment { clearSite with affectsPedestrians := .yes } = .no ∧
    regulationMarking .cityDepartment { clearSite with affectsVehicles := .yes } = .no ∧
    lawMarking .unknown clearSite = .unknown ∧
    regulationMarking .cityDepartment { clearSite with urbanRoad := .unknown } = .unknown := by decide

example : frontageDuty .school .no .markCrosswalk = .yes ∧
    frontageDuty .school .no .installReminderSign = .yes ∧
    crossingFacilityRequired .no .no = .no ∧
    frontageDuty .hospital .yes .markCrosswalk = .no ∧
    frontageDuty .kindergarten .unknown .markCrosswalk = .unknown ∧
    frontageDuty .elderCareHome .no .installReminderSign = .yes ∧
    tactileDuties .yes .no = (.yes, .no) ∧ tactileDuties .no .yes = (.no, .yes) ∧
    busChangeCompliant .publicBus .openRoute .yes .yes .yes = .yes ∧
    busChangeCompliant .longDistanceCoach .adjustStation .yes .no .yes = .no ∧
    protectionDuty .waterside .standardWarningSign = .yes ∧
    protectionDuty .cliffEdge .standardProtectiveFacility = .yes ∧
    protectionDuty .ordinary .standardWarningSign = .no ∧
    improvementDuty .yes .no = .no ∧ improvementDuty .yes .yes = .yes ∧
    lightingCompliant .yes .no = .no ∧ lightingCompliant .yes .yes = .yes := by decide

@[legal_auxiliary "道交法第30条第2款前款引用解析辅助函数"] def damageReference : Option TextPosition := do
  let ref ← Generated.resolvedRefs.find? fun r =>
    r.site.sec.lawId == "road_traffic_safety_law" &&
    r.site.sec.articleId == ArticleId.ordinary 30 && r.site.path == "2" &&
    r.target.sec.lawId == "road_traffic_safety_law" &&
    r.target.sec.articleId == ArticleId.ordinary 30 && r.target.path == "1" && r.words == "前款"
  guard ref.ok
  TextPosition.ofPath? Generated.corpusDigest? ref.target.sec [1]

open Generated
@[legal_auxiliary "验证设施与规划条文定位及前款引用可解析"] theorem facility_citations_resolve :
    damageReference = TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_30 [1] ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_28 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_28 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_29 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_29 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_30 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_30 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_33 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_33 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_34 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_34 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_33 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_34 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_36 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_37 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_37 [2]).isSome = true := by
  decide +kernel

@[legal_source] def sourceLaw28 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 28, "1-2"⟩
  quotation := "任何单位和个人不得擅自设置、移动、占用、损毁交通信号灯、交通标志、交通标线。道路两侧及隔离带上种植的树木或者其他植物，设置的广告牌、管线等，应当与交通设施保持必要的距离，不得遮挡路灯、交通信号灯、交通标志，不得妨碍安全视距，不得影响通行。"

@[legal_source] def sourceLaw29 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 29, "1-2"⟩
  quotation := "道路、停车场和道路配套设施的规划、设计、建设，应当符合道路交通安全、畅通的要求，并根据交通需求及时调整。公安机关交通管理部门发现已经投入使用的道路存在交通事故频发路段，或者停车场、道路配套设施存在交通安全严重隐患的，应当及时向当地人民政府报告，并提出防范交通事故、消除隐患的建议，当地人民政府应当及时作出处理决定。"

@[legal_source] def sourceLaw30 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 30, "1-2"⟩
  quotation := "道路出现坍塌、坑漕、水毁、隆起等损毁或者交通信号灯、交通标志、交通标线等交通设施损毁、灭失的，道路、交通设施的养护部门或者管理部门应当设置警示标志并及时修复。公安机关交通管理部门发现前款情形，危及交通安全，尚未设置警示标志的，应当及时采取安全措施，疏导交通，并通知道路、交通设施的养护部门或者管理部门。"

@[legal_source] def sourceLaw33 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 33, "1-2"⟩
  quotation := "新建、改建、扩建的公共建筑、商业街区、居住区、大（中）型建筑等，应当配建、增建停车场；停车泊位不足的，应当及时改建或者扩建；投入使用的停车场不得擅自停止使用或者改作他用。在城市道路范围内，在不影响行人、车辆通行的情况下，政府有关部门可以施划停车泊位。"

@[legal_source] def sourceLaw34 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 34, "1-2"⟩
  quotation := "学校、幼儿园、医院、养老院门前的道路没有行人过街设施的，应当施划人行横道线，设置提示标志。城市主要道路的人行道，应当按照规划设置盲道。盲道的设置应当符合国家标准。"

@[legal_source] def sourceReg33 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 33, "1"⟩
  quotation := "城市人民政府有关部门可以在不影响行人、车辆通行的情况下，在城市道路上施划停车泊位，并规定停车泊位的使用时间。"

@[legal_source] def sourceReg34 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 34, "1"⟩
  quotation := "开辟或者调整公共汽车、长途汽车的行驶路线或者车站，应当符合交通规划和安全、畅通的要求。"

@[legal_source] def sourceReg36 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 36, "1"⟩
  quotation := "道路或者交通设施养护部门、管理部门应当在急弯、陡坡、临崖、临水等危险路段，按照国家标准设置警告标志和安全防护设施。"

@[legal_source] def sourceReg37 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 37, "1-2"⟩
  quotation := "道路交通标志、标线不规范，机动车驾驶人容易发生辨认错误的，交通标志、标线的主管部门应当及时予以改善。道路照明设施应当符合道路建设技术规范，保持照明功能完好。"

@[legal_model] def law28ModelBinding :
    LegalModel ((Signal → Intervention → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw28
     methods := [.literal]
     conclusion := "道交法第28条规定不得擅自干预交通设施及道路两侧与隔离带遮挡/妨碍视距禁令。"
     scopeNote := "擅自干预禁令适用于交通信号灯、标志、标线，不适用于交警现场指挥。"
     externalFacts := ["交通信号类别、干预行为、是否经授权及两侧植物广告牌遮挡与影响事实。"] },
   (interventionBan, roadsideCompliant)⟩

@[legal_model] def interventionScope : LegalModel (List Intervention) :=
  ⟨law28ModelBinding.reading, [.install, .move, .occupy, .damage]⟩

@[legal_model] def interventionMapping : LegalModel.EnumerationMapping interventionScope :=
  { entries :=
      [("设置", [.install]),
       ("移动", [.move]),
       ("占用", [.occupy]),
       ("损毁", [.damage])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law29ModelBinding :
    LegalModel ((Asset → Phase → Fact → Fact → Fact → Fact → Fact) ×
      (Finding → Fact) × (Finding → Fact → Fact → Response → Fact)) :=
  ⟨{ source := sourceLaw29
     methods := [.literal]
     conclusion := "道交法第29条规定道路及配套设施规划设计建设要求与隐患发现、报告及政府处理义务。"
     scopeNote := "当地人民政府及时作出处理决定以已收到合格报告为评估阶段。"
     externalFacts := ["设施类别、建设阶段、安全畅通与需求调整、隐患发现及报告送达事实。"] },
   (projectCompliant, Finding.qualifies, responseDuty)⟩

@[legal_model] def assetScope : LegalModel (List Asset) :=
  ⟨law29ModelBinding.reading, [.road, .carPark, .ancillary]⟩

@[legal_model] def assetMapping : LegalModel.EnumerationMapping assetScope :=
  { entries :=
      [("道路", [.road]),
       ("停车场", [.carPark]),
       ("道路配套设施", [.ancillary])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def phaseScope : LegalModel (List Phase) :=
  ⟨law29ModelBinding.reading, [.planning, .design, .construction]⟩

@[legal_model] def phaseMapping : LegalModel.EnumerationMapping phaseScope :=
  { entries :=
      [("规划", [.planning]),
       ("设计", [.design]),
       ("建设", [.construction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law30ModelBinding :
    LegalModel ((Damage → Fact) × (Damage → DamageDuty → Fact)) :=
  ⟨{ source := sourceLaw30
     methods := [.literal]
     conclusion := "道交法第30条规定道路与交通设施损毁时养护管理部门警示修复义务及尚未设警示标志时交管部门应急处置义务。"
     scopeNote := "已设警示标志仅排除第2款交管部门应急接管条件，不免除第1款及时修复义务。"
     externalFacts := ["道路或设施损毁、交管部门发现、危及交通安全及警示标志设置现状。"] },
   (Damage.existsAtSite, damageDuty)⟩

@[legal_model] def law33ModelBinding :
    LegalModel ((Fact → Fact → Fact → ParkingDuty → Fact) ×
      (ParkingSite → Fact) × (Agency → ParkingSite → Fact)) :=
  ⟨{ source := sourceLaw33
     methods := [.literal]
     conclusion := "道交法第33条规定停车场配建改扩建义务及城市道路范围内政府有关部门施划停车泊位条件。"
     scopeNote := "“政府有关部门”与实施条例第33条“城市人民政府有关部门”分别建模对照。"
     externalFacts := ["建设项目类型、泊位不足、在用状态、城市道路范围、通行影响及施划主体。"] },
   (parkingDuty, ParkingSite.suitable, lawMarking)⟩

@[legal_model] def law34ModelBinding :
    LegalModel ((Frontage → Fact → FrontageDuty → Fact) × (Fact → Fact → Fact × Fact)) :=
  ⟨{ source := sourceLaw34
     methods := [.literal]
     conclusion := "道交法第34条规定四类特定场所门前无过街设施时的斑马线与提示标志义务及主要道路人行道盲道要求。"
     scopeNote := "规划设置盲道与已设盲道符合国标分开核验。"
     externalFacts := ["门前场所类别、过街设施存在情况、是否城市主要道路人行道及盲道设置状态。"] },
   (frontageDuty, tactileDuties)⟩

/-- The two outputs of tactileDuties, in order. The standard applies to an
installed path independently of the duty to provide one under the plan. -/
@[legal_model, legal_non_action] inductive TactileRequirement where
  | provisionUnderPlan
  | complianceWithNationalStandard
  deriving DecidableEq, Repr

@[legal_model] def tactileScope : LegalModel (List TactileRequirement) :=
  ⟨law34ModelBinding.reading, [.provisionUnderPlan, .complianceWithNationalStandard]⟩

@[legal_model] def tactileMapping : LegalModel.EnumerationMapping tactileScope :=
  tactileScope.mapAtoms
    [("城市主要道路的人行道，应当按照规划设置盲道", .provisionUnderPlan),
     ("盲道的设置应当符合国家标准", .complianceWithNationalStandard)]

@[legal_model] def frontageScope : LegalModel (List Frontage) :=
  ⟨law34ModelBinding.reading, [.school, .kindergarten, .hospital, .elderCareHome]⟩

@[legal_model] def frontageMapping : LegalModel.EnumerationMapping frontageScope :=
  { entries :=
      [("学校", [.school]),
       ("幼儿园", [.kindergarten]),
       ("医院", [.hospital]),
       ("养老院", [.elderCareHome])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg33ModelBinding :
    LegalModel ((Agency → ParkingSite → Fact) × (Agency → ParkingSite → Fact)) :=
  ⟨{ source := sourceReg33
     methods := [.literal]
     conclusion := "实施条例第33条规定城市人民政府有关部门施划停车泊位并规定使用时间的条件。"
     scopeNote := "主体限定为城市人民政府有关部门，较道交法第33条第2款更具体。"
     externalFacts := ["施划机关是否城市人民政府有关部门、城市道路及对行人与车辆通行影响。"] },
   (regulationMarking, regulationSetHours)⟩

@[legal_model] def reg34ModelBinding :
    LegalModel (BusService → BusChange → Fact → Fact → Fact → Fact) :=
  ⟨{ source := sourceReg34
     methods := [.literal]
     conclusion := "实施条例第34条规定开辟或调整公共汽车、长途汽车路线或车站的规划及安全畅通要求。"
     scopeNote := "四类路线/车站变更共享三项合规要件。"
     externalFacts := ["客运类别、变更类型及是否符合交通规划、安全与畅通要求。"] },
   busChangeCompliant⟩

@[legal_model] def busServiceScope : LegalModel (List BusService) :=
  ⟨reg34ModelBinding.reading, [.publicBus, .longDistanceCoach]⟩

@[legal_model] def busServiceMapping : LegalModel.EnumerationMapping busServiceScope :=
  { entries :=
      [("公共汽车", [.publicBus]),
       ("长途汽车", [.longDistanceCoach])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg36ModelBinding : LegalModel (DangerousSegment → Protection → Fact) :=
  ⟨{ source := sourceReg36
     methods := [.literal]
     conclusion := "实施条例第36条规定急弯、陡坡、临崖、临水等危险路段按国标设置警告标志和安全防护设施。"
     scopeNote := "普通路段不触发本条危险路段义务。"
     externalFacts := ["路段危险特征类别。"] },
   protectionDuty⟩

@[legal_model] def dangerousSegmentScope : LegalModel (List DangerousSegment) :=
  ⟨reg36ModelBinding.reading, [.sharpBend, .steepSlope, .cliffEdge, .waterside]⟩

@[legal_model] def dangerousSegmentMapping : LegalModel.EnumerationMapping dangerousSegmentScope :=
  { entries :=
      [("急弯", [.sharpBend]),
       ("陡坡", [.steepSlope]),
       ("临崖", [.cliffEdge]),
       ("临水", [.waterside])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg37ModelBinding :
    LegalModel ((Fact → Fact → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg37
     methods := [.literal]
     conclusion := "实施条例第37条规定不规范易误认标志标线及时改善义务及道路照明设施规范完好要求。"
     scopeNote := "两款分别独立评估。"
     externalFacts := ["标志标线是否不规范且易致驾驶人辨认错误、照明设施是否符合规范且功能完好。"] },
   (improvementDuty, lightingCompliant)⟩

end CnLaw.Semantics.RoadTrafficFacilities
