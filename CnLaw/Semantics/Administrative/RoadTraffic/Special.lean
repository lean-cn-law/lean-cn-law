import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayAccess
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.SkeletonProofs

/-! Law 53–55, Regulations 66–67. Separate the permission in the law
from restrictions on sirens. Ordinary horns are outside this siren test. -/
namespace CnLaw.Semantics.RoadTrafficSpecial

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpresswayAccess (Road entryForbidden)

@[legal_model, legal_non_action] inductive EmergencyVehicle where
  | police | fire | ambulance | engineeringRescue | other | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非道交法第53条列举四类特种车辆"] EmergencyVehicle.other
attribute [legal_auxiliary "特种车辆类别未知时的三值认识边界"] EmergencyVehicle.unknown

@[legal_model] def EmergencyVehicle.listed : EmergencyVehicle → Fact
  | .other => .no
  | .unknown => .unknown
  | _ => .yes

@[legal_model] structure EmergencyRun where
  vehicle : EmergencyVehicle
  urgent : Fact
  safe : Fact
  obstructed : Fact
  sirenBanZone : Fact
  urban : Fact
  night : Fact
  convoy : Fact
  aheadUsedSiren : Fact

@[legal_model] def lawSirenPermission (s : EmergencyRun) : Fact := s.vehicle.listed.both s.urgent

@[legal_model] def lawBeaconPermission (s : EmergencyRun) : Fact := s.vehicle.listed.both s.urgent

/-- Art. 53(2) denies both devices and the priority described in paragraph 1. -/
@[legal_auxiliary "道交法第53条第2款非执行紧急任务禁止事项分派标签"] inductive NonUrgentRestriction where
  | noSiren | noBeacon | noPriority

@[legal_model] def nonUrgentRestriction (s : EmergencyRun) (_ : NonUrgentRestriction) : Fact :=
  s.vehicle.listed.both s.urgent.negate

@[legal_auxiliary "道交法第53条第1款免受限制通行规则类别标签"] inductive ConstraintKind where
  | route | direction | speed | trafficLight | other
  deriving DecidableEq, Repr

@[legal_model] def emergencyExemption (s : EmergencyRun) : ConstraintKind → Fact
  | .other => .no
  | _ => (s.vehicle.listed.both s.urgent).both s.safe

/-- Other vehicles and pedestrians encountering a vehicle on an emergency
mission. Ensuring safety qualifies the exemptions, not this duty to yield. -/
@[legal_model] def othersMustYield (s : EmergencyRun) : Fact := s.vehicle.listed.both s.urgent

/-- Regulation 66 is assessed within its opening condition. Absence
of an intermittent permission is not itself a prohibition. -/
@[legal_model] def sirenScope (s : EmergencyRun) : Fact := (lawSirenPermission s).both s.obstructed

@[legal_model] def sirenException (s : EmergencyRun) : Fact :=
  s.sirenBanZone.either ((s.urban.both s.night).either (s.convoy.both s.aheadUsedSiren))

@[legal_model] def regSirenBan (s : EmergencyRun) : Fact := (sirenScope s).both (sirenException s)

@[legal_model] def intermittentPermission (s : EmergencyRun) : Fact :=
  (sirenScope s).both (sirenException s).negate

@[legal_auxiliary "三值逻辑合取引理"] private theorem both_yes (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem either_yes (a b : Fact) :
    a.either b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

theorem siren_overlap_iff (s : EmergencyRun) :
    (lawSirenPermission s = .yes ∧ regSirenBan s = .yes) ↔
      s.vehicle.listed = .yes ∧ s.urgent = .yes ∧ s.obstructed = .yes ∧
      (s.sirenBanZone = .yes ∨ (s.urban = .yes ∧ s.night = .yes) ∨
        (s.convoy = .yes ∧ s.aheadUsedSiren = .yes)) := by
  simp only [regSirenBan, sirenScope, lawSirenPermission, sirenException, both_yes,
    either_yes, and_assoc]
  exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩

theorem intermittent_excludes_ban (s : EmergencyRun) (b : regSirenBan s = .yes) :
    intermittentPermission s = .no := by
  obtain ⟨a, e⟩ := (both_yes _ _).mp b
  simp [intermittentPermission, a, e, Fact.negate, Fact.both]

theorem emergency_exemption_iff (s : EmergencyRun) (k : ConstraintKind) :
    emergencyExemption s k = .yes ↔
      k ≠ .other ∧ s.vehicle.listed = .yes ∧ s.urgent = .yes ∧ s.safe = .yes := by
  cases k <;> simp [emergencyExemption, both_yes, and_assoc]

@[legal_auxiliary "救护车紧急任务示例常量"] private def run : EmergencyRun :=
  ⟨.ambulance,.yes,.yes,.yes,.no,.yes,.no,.no,.no⟩

example : lawSirenPermission run = .yes ∧ intermittentPermission run = .yes ∧
    regSirenBan run = .no ∧ regSirenBan {run with sirenBanZone := .yes} = .yes ∧
    regSirenBan {run with vehicle := .fire, night := .yes} = .yes ∧
    regSirenBan {run with vehicle := .police, convoy := .yes, aheadUsedSiren := .yes} = .yes ∧
    regSirenBan {run with convoy := .no, aheadUsedSiren := .yes} = .no ∧
    regSirenBan {run with night := .unknown} = .unknown ∧
    intermittentPermission {run with night := .unknown} = .unknown ∧
    intermittentPermission {run with obstructed := .no} = .no ∧
    lawSirenPermission {run with obstructed := .no} = .yes ∧
    lawBeaconPermission {run with night := .yes} = .yes := by decide

example : let idle := {run with urgent := .no}
    nonUrgentRestriction idle .noSiren = .yes ∧ nonUrgentRestriction idle .noBeacon = .yes ∧
    nonUrgentRestriction idle .noPriority = .yes ∧ othersMustYield idle = .no ∧
    emergencyExemption run .route = .yes ∧ emergencyExemption run .other = .no ∧
    emergencyExemption {run with vehicle := .engineeringRescue} .direction = .yes ∧
    emergencyExemption {run with vehicle := .other} .speed = .no ∧
    emergencyExemption {run with safe := .no} .trafficLight = .no ∧
    emergencyExemption {run with safe := .unknown} .speed = .unknown ∧
    othersMustYield {run with safe := .unknown} = .yes := by decide

/-- Art. 54(1) concerns road-maintenance and engineering work vehicles.
The exemption covers only the indicated route/direction restrictions. -/
@[legal_auxiliary "道交法第54条第1款工程作业车豁免限制类别标签"] inductive WorkRestriction where
  | routeBySign | directionBySign | routeByMarking | directionByMarking | other
  deriving DecidableEq, Repr

@[legal_model] def workExemption (working affectsPassingTraffic : Fact) : WorkRestriction → Fact
  | .other => .no
  | _ => working.both affectsPassingTraffic.negate

@[legal_model] def passingUsersTakeCareAndYield (working : Fact) : Fact := working

/-- Sprinklers, sweepers and like motor vehicles working under Art. 54(2). -/
@[legal_auxiliary "道交法第54条第2款洒水清扫作业车规则分派标签"] inductive CleaningRule where
  | followSafetyStandards | mayDepartFromLaneAllocation | noWrongWay

@[legal_model] def cleaningRule (working affectsOthers : Fact) : CleaningRule → Fact
  | .followSafetyStandards | .noWrongWay => working
  | .mayDepartFromLaneAllocation => working.both affectsOthers.negate

theorem lane_exception_preserves_direction (working affects : Fact)
    (h : cleaningRule working affects .mayDepartFromLaneAllocation = .yes) :
    cleaningRule working affects .noWrongWay = .yes ∧
    cleaningRule working affects .followSafetyStandards = .yes := by
  have hw := ((both_yes _ _).mp h).1
  exact ⟨hw, hw⟩

example : workExemption .yes .no .routeBySign = .yes ∧
    workExemption .yes .no .directionByMarking = .yes ∧
    workExemption .yes .yes .routeByMarking = .no ∧
    workExemption .yes .unknown .directionBySign = .unknown ∧
    workExemption .yes .no .other = .no ∧ passingUsersTakeCareAndYield .yes = .yes ∧
    cleaningRule .yes .no .mayDepartFromLaneAllocation = .yes ∧
    cleaningRule .yes .yes .mayDepartFromLaneAllocation = .no ∧
    cleaningRule .yes .unknown .noWrongWay = .yes := by decide

/-- Art. 55. Core denotes the central urban district of a large or medium
city. A local prohibition must be established independently. -/
@[legal_model] def nationalTractorBan (road : Road) (core : Fact) : Fact :=
  road.expresswayScope.either core

@[legal_model] def provincialDesignation (road : Road) (core provincialGovernment localBasis : Fact) : Fact :=
  (nationalTractorBan road core).negate.both (provincialGovernment.both localBasis)

@[legal_model] def tractorBan (road : Road) (core provincialBan : Fact) : Fact :=
  (nationalTractorBan road core).either provincialBan

/-- Art. 55(2) additionally assumes an allowed road. -/
@[legal_model] def tractorFreightPermission (road : Road) (core provincialBan allowed : Fact) : Fact :=
  (tractorBan road core provincialBan).negate.both allowed

@[legal_model] def tractorPassengerBan (allowed : Fact) : Fact := allowed

theorem tractor_expressway_consistency (core localBan allowed : Fact) :
    tractorBan .expressway core localBan = .yes ∧
    entryForbidden .expressway .tractor = .yes ∧
    tractorFreightPermission .expressway core localBan allowed = .no := by
  exact ⟨rfl, rfl, rfl⟩

example : nationalTractorBan .other .yes = .yes ∧
    provincialDesignation .other .no .yes .yes = .yes ∧
    provincialDesignation .other .yes .yes .yes = .no ∧
    tractorBan .other .no .unknown = .unknown ∧
    tractorFreightPermission .other .no .no .yes = .yes ∧
    tractorFreightPermission .other .no .yes .yes = .no ∧
    tractorPassengerBan .yes = .yes := by decide

/-- Regulation 67. No numeric speed is assigned to the low-speed duty.
A posted limit creates an additional duty, not a replacement for yielding. -/
@[legal_auxiliary "实施条例第67条单位院内与居住区通行义务分派标签"] inductive LocalDuty where
  | lowSpeed | yieldPedestrians | followPostedSpeed

@[legal_model] def localDuty (compound residential posted : Fact) : LocalDuty → Fact
  | .lowSpeed | .yieldPedestrians => compound.either residential
  | .followPostedSpeed => (compound.either residential).both posted

theorem local_posted_iff (compound residential posted : Fact) :
    localDuty compound residential posted .followPostedSpeed = .yes ↔
      (compound = .yes ∨ residential = .yes) ∧ posted = .yes := by
  simp only [localDuty, both_yes, either_yes]

example : localDuty .yes .no .no .lowSpeed = .yes ∧
    localDuty .no .yes .yes .yieldPedestrians = .yes ∧
    localDuty .no .yes .unknown .followPostedSpeed = .unknown ∧
    localDuty .no .no .yes .followPostedSpeed = .no := by decide

@[legal_auxiliary "道交法第53条第2款前款跨款引用解析辅助函数"] def priorityReference : Option TextPosition := do
  let ref ← Generated.resolvedRefs.find? fun r =>
    r.site.sec.lawId == "road_traffic_safety_law" &&
    r.site.sec.articleId == ArticleId.ordinary 53 && r.site.path == "2" &&
    r.target.sec.lawId == "road_traffic_safety_law" &&
    r.target.sec.articleId == ArticleId.ordinary 53 && r.target.path == "1" && r.words == "前款"
  guard ref.ok
  TextPosition.ofPath? Generated.corpusDigest? ref.target.sec [1]

open Generated
@[legal_auxiliary "验证特种车辆与作业车条文定位及前款引用可解析"] theorem special_citations_resolve :
    priorityReference = TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_53 [1] ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_53 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_53 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_54 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_54 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_55 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_55 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_66 [1,1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_66 [1,2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_66 [1,3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_67 [1]).isSome = true := by
  decide +kernel

@[legal_source] def sourceLaw53 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 53, "1-2"⟩
  quotation := "警车、消防车、救护车、工程救险车执行紧急任务时，可以使用警报器、标志灯具；在确保安全的前提下，不受行驶路线、行驶方向、行驶速度和信号灯的限制，其他车辆和行人应当让行。警车、消防车、救护车、工程救险车非执行紧急任务时，不得使用警报器、标志灯具，不享有前款规定的道路优先通行权。"

@[legal_source] def sourceLaw54 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 54, "1-2"⟩
  quotation := "道路养护车辆、工程作业车进行作业时，在不影响过往车辆通行的前提下，其行驶路线和方向不受交通标志、标线限制，过往车辆和人员应当注意避让。洒水车、清扫车等机动车应当按照安全作业标准作业；在不影响其他车辆通行的情况下，可以不受车辆分道行驶的限制，但是不得逆向行驶。"

@[legal_source] def sourceLaw55 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 55, "1-2"⟩
  quotation := "高速公路、大中城市中心城区内的道路，禁止拖拉机通行。其他禁止拖拉机通行的道路，由省、自治区、直辖市人民政府根据当地实际情况规定。在允许拖拉机通行的道路上，拖拉机可以从事货运，但是不得用于载人。"

@[legal_source] def sourceReg66 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 66, "1"⟩
  quotation := "警车、消防车、救护车、工程救险车在执行紧急任务遇交通受阻时，可以断续使用警报器，并遵守下列规定：(一)不得在禁止使用警报器的区域或者路段使用警报器；(二)夜间在市区不得使用警报器；(三)列队行驶时，前车已经使用警报器的，后车不再使用警报器。"

@[legal_source] def sourceReg67 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 67, "1"⟩
  quotation := "在单位院内、居民居住区内，机动车应当低速行驶，避让行人；有限速标志的，按照限速标志行驶。"

@[legal_model] def law53ModelBinding :
    LegalModel ((EmergencyVehicle → Fact) × (EmergencyRun → Fact) × (EmergencyRun → Fact) ×
      (EmergencyRun → NonUrgentRestriction → Fact) × (EmergencyRun → ConstraintKind → Fact) ×
      (EmergencyRun → Fact)) :=
  ⟨{ source := sourceLaw53
     methods := [.literal]
     conclusion := "道交法第53条规定四类特种车辆执行紧急任务时警报器/标志灯具使用、确保安全下四项通行豁免及他车行人让行，非紧急任务均不得享有。"
     scopeNote := "确保安全限定于四项豁免，不豁免他车行人让行义务。"
     externalFacts := ["特种车型、是否执行紧急任务及是否确保安全。"] },
   (EmergencyVehicle.listed, lawSirenPermission, lawBeaconPermission, nonUrgentRestriction,
    emergencyExemption, othersMustYield)⟩

@[legal_model] def emergencyVehicleScope : LegalModel (List EmergencyVehicle) :=
  ⟨law53ModelBinding.reading, [.police, .fire, .ambulance, .engineeringRescue]⟩

@[legal_model] def emergencyVehicleMapping : LegalModel.EnumerationMapping emergencyVehicleScope :=
  { entries :=
      [("警车", [.police]),
       ("消防车", [.fire]),
       ("救护车", [.ambulance]),
       ("工程救险车", [.engineeringRescue])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law5455ModelBinding :
    LegalModel ((Fact → Fact → WorkRestriction → Fact) × (Fact → Fact) ×
      (Fact → Fact → CleaningRule → Fact) × (Road → Fact → Fact) ×
      (Road → Fact → Fact → Fact → Fact) × (Road → Fact → Fact → Fact) ×
      (Road → Fact → Fact → Fact → Fact) × (Fact → Fact)) :=
  ⟨{ source := sourceLaw54
     supporting := [⟨sourceLaw55, .relatedProvision, "拖拉机禁行范围、省级指定及货运禁载人"⟩]
     methods := [.literal]
     conclusion := "道交法第54、55条规定养护工程车与洒水清扫车作业豁免（不得逆向行驶），以及拖拉机禁行、货运许可与禁载人规则。"
     scopeNote := "洒水清扫车不受分道限制不免除禁止逆向行驶与安全作业标准。"
     externalFacts := ["作业状态、影响他车、道路类型、大中城市中心城区、省级禁行规定及允许通行道路。"] },
   (workExemption, passingUsersTakeCareAndYield, cleaningRule, nationalTractorBan,
    provincialDesignation, tractorBan, tractorFreightPermission, tractorPassengerBan)⟩

@[legal_model] def reg6667ModelBinding :
    LegalModel ((EmergencyRun → Fact) × (EmergencyRun → Fact) × (EmergencyRun → Fact) ×
      (EmergencyRun → Fact) × (Fact → Fact → Fact → LocalDuty → Fact)) :=
  ⟨{ source := sourceReg66
     supporting := [⟨sourceReg67, .relatedProvision, "单位院内与居民居住区低速避让及限速标志"⟩]
     methods := [.literal]
     conclusion := "实施条例第66、67条规定受阻时断续使用警报器与三项禁鸣例外，以及单位院内与居住区低速避让行人规则。"
     scopeNote := "第66条三项例外在受阻前提下与道交法第53条警报器许可并行刻画。"
     externalFacts := ["交通受阻、禁鸣区、夜间市区、列队前车鸣笛、单位院内/居住区及限速标志。"] },
   (sirenScope, sirenException, regSirenBan, intermittentPermission, localDuty)⟩

end CnLaw.Semantics.RoadTrafficSpecial
