import CnLaw.Semantics.Administrative.RoadTraffic.Lanes
import CnLaw.Kernel.LegalModel.Attributes

/-! Works on roads: Law 31–32 and Regulations 35. All facts concern one
site and one project, with separate checks before, during and after works.
Approval for construction and acceptance for reopening are distinct. -/
namespace CnLaw.Semantics.RoadTrafficWorks

open RoadTrafficBorrowing (Fact)
open RoadTrafficLanes (advancePublicNotice)

@[legal_model] def occupationBan (occupiesRoad nonTrafficActivity permitted : Fact) : Fact :=
  occupiesRoad.both (nonTrafficActivity.both permitted.negate)

@[legal_model] structure Project where
  occupies : Fact
  excavates : Fact
  installsOrAddsPipelinesAcrossOrThroughRoad : Fact
  affectsTrafficSafety : Fact

@[legal_model] def roadConsentRequired (p : Project) : Fact :=
  p.occupies.either (p.excavates.either p.installsOrAddsPipelinesAcrossOrThroughRoad)

@[legal_model] def trafficConsentRequired (p : Project) : Fact :=
  (roadConsentRequired p).both p.affectsTrafficSafety

@[legal_model] def missingPriorConsent (p : Project) (roadApprovedBefore trafficApprovedBefore : Fact) : Fact :=
  ((roadConsentRequired p).both roadApprovedBefore.negate).either
    ((trafficConsentRequired p).both trafficApprovedBefore.negate)

/-- Contractor duties during works, including the direction from which traffic approaches. -/
@[legal_model] def siteCompliant (approvedSection approvedTime conspicuousWarning onApproachSide
    safeDistance protection : Fact) : Fact :=
  approvedSection.both (approvedTime.both (conspicuousWarning.both
    (onApproachSide.both (safeDistance.both protection))))

@[legal_model] def cleanupCompliant (obstaclesClearedPromptly hazardsRemoved : Fact) : Fact :=
  obstaclesClearedPromptly.both hazardsRemoved

/-- Necessary reopening conditions after completion. Cleanup is checked separately. -/
@[legal_model] def reopeningConditions (roadAccepted policeTrafficAccepted fitForPassage : Fact) : Fact :=
  roadAccepted.both (policeTrafficAccepted.both fitForPassage)

@[legal_auxiliary "跨道交法第32条与实施条例第35条的道路施工养护义务分派标签"] inductive WorksDuty where
  | standardWarningSigns | safetyBarriersOrProtectiveFacilities
  | installBeacon | conspicuousPaintedMarkings | activateBeacon | activateHazardFlashers
  | reinforceSupervision | maintainTrafficOrder | timelyDiversionAndGuidance
  | markDetour | buildTemporaryPassage | ensureVehicleAndPedestrianAccess
  deriving DecidableEq, Repr

@[legal_model] structure Site where
  roadMaintenanceOrRepair : Fact
  maintenanceVehicleOrMachine : Fact
  operating : Fact
  trafficUninterrupted : Fact
  congestion : Fact
  detourNeeded : Fact
  detourPossible : Fact

/-- First two duties: maintenance contractor. Equipment duties: maintenance
vehicles and machinery. Supervision and flow: traffic police department.
Detour and temporary passage: construction contractor. -/
@[legal_model] def trigger (s : Site) : WorksDuty → Fact
  | .standardWarningSigns | .safetyBarriersOrProtectiveFacilities => s.roadMaintenanceOrRepair
  | .installBeacon | .conspicuousPaintedMarkings => s.maintenanceVehicleOrMachine
  | .activateBeacon | .activateHazardFlashers => s.maintenanceVehicleOrMachine.both s.operating
  | .reinforceSupervision | .maintainTrafficOrder => s.trafficUninterrupted
  | .timelyDiversionAndGuidance => s.trafficUninterrupted.both s.congestion
  | .markDetour => s.detourNeeded.both s.detourPossible
  | .buildTemporaryPassage | .ensureVehicleAndPedestrianAccess =>
      s.detourNeeded.both s.detourPossible.negate

/-- A closure interrupting traffic is needed. Emergency status affects
only the five-day rule here. Lead time is measured in whole days. -/
@[legal_model] def fiveDayDuty (closureNeeded emergency : Fact) : Fact :=
  closureNeeded.both emergency.negate

@[legal_model] def shortNotice (closureNeeded emergency : Fact) (leadDays : Option Nat) : Fact :=
  (fiveDayDuty closureNeeded emergency).both <|
    match leadDays with
    | none => .unknown
    | some days => if days < 5 then .yes else .no

/-- For a traffic department decision under Law 39. This compares timing
on the same intervention, without assigning both notices to the same actor. -/
@[legal_model] def generalNoticeMissing (largeWorks restrictionNeeded directDecision announcedBefore : Fact) : Fact :=
  (advancePublicNotice largeWorks restrictionNeeded directDecision).both announcedBefore.negate

theorem reopening_iff (road police fit : Fact) :
    reopeningConditions road police fit = .yes ↔
      road = .yes ∧ police = .yes ∧ fit = .yes := by
  cases road <;> cases police <;> cases fit <;> decide

theorem additional_consent (p : Project) (h : roadConsentRequired p = .yes) :
    missingPriorConsent p .yes .no = p.affectsTrafficSafety := by
  simp [missingPriorConsent, trafficConsentRequired, h]
  cases p.affectsTrafficSafety <;> decide

theorem detour_alternatives (s : Site) (needed : s.detourNeeded = .yes) :
    trigger s .markDetour = (trigger s .buildTemporaryPassage).negate ∧
    trigger s .buildTemporaryPassage = trigger s .ensureVehicleAndPedestrianAccess := by
  cases hp : s.detourPossible <;> simp [trigger, needed, hp, Fact.both, Fact.negate]

theorem notice_boundary (days : Nat) :
    shortNotice .yes .no (some days) = .yes ↔ days < 5 := by
  by_cases h : days < 5 <;> simp [shortNotice, fiveDayDuty, Fact.both, Fact.negate, h]

theorem emergency_does_not_cancel_general_trigger (large restriction : Fact) (days : Option Nat) :
    shortNotice .yes .yes days = .no ∧
    generalNoticeMissing large restriction .yes .no = .yes := by
  cases large <;> cases restriction <;> exact ⟨rfl, rfl⟩

example : occupationBan .yes .yes .no = .yes ∧ occupationBan .yes .no .no = .no ∧
    occupationBan .yes .yes .unknown = .unknown ∧
    missingPriorConsent ⟨.no,.yes,.no,.yes⟩ .yes .no = .yes ∧
    missingPriorConsent ⟨.no,.no,.yes,.no⟩ .yes .no = .no ∧
    missingPriorConsent ⟨.yes,.no,.no,.no⟩ .no .yes = .yes ∧
    siteCompliant .yes .yes .yes .yes .yes .yes = .yes ∧
    siteCompliant .yes .yes .yes .no .yes .yes = .no ∧
    cleanupCompliant .yes .no = .no ∧ reopeningConditions .yes .no .yes = .no ∧
    reopeningConditions .yes .yes .yes = .yes := by decide

@[legal_auxiliary "施工作业示例现场常量"] private def active : Site :=
  ⟨.yes,.yes,.yes,.yes,.yes,.yes,.no⟩

example : trigger active .standardWarningSigns = .yes ∧
    trigger active .safetyBarriersOrProtectiveFacilities = .yes ∧
    trigger active .installBeacon = .yes ∧ trigger active .conspicuousPaintedMarkings = .yes ∧
    trigger active .activateBeacon = .yes ∧ trigger active .activateHazardFlashers = .yes ∧
    trigger {active with operating := .no} .activateBeacon = .no ∧
    trigger active .reinforceSupervision = .yes ∧ trigger active .maintainTrafficOrder = .yes ∧
    trigger active .timelyDiversionAndGuidance = .yes ∧
    trigger active .ensureVehicleAndPedestrianAccess = .yes ∧
    trigger {active with detourPossible := .yes} .markDetour = .yes ∧
    trigger {active with detourPossible := .unknown} .buildTemporaryPassage = .unknown := by decide

example : shortNotice .yes .no (some 4) = .yes ∧ shortNotice .yes .no (some 5) = .no ∧
    shortNotice .yes .no (some 6) = .no ∧ shortNotice .yes .no none = .unknown ∧
    shortNotice .yes .unknown (some 4) = .unknown ∧ shortNotice .no .no none = .no ∧
    generalNoticeMissing .yes .yes .no .yes = .no := by decide

open Generated
@[legal_auxiliary "验证施工与封路条文定位路径可解析"] theorem works_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_31 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_32 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_32 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_32 [3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_39 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_35 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_35 [2]).isSome = true := by decide

@[legal_source] def sourceLaw31 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 31, "1"⟩
  quotation := "未经许可，任何单位和个人不得占用道路从事非交通活动。"

@[legal_source] def sourceLaw32 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 32, "1-3"⟩
  quotation := "因工程建设需要占用、挖掘道路，或者跨越、穿越道路架设、增设管线设施，应当事先征得道路主管部门的同意；影响交通安全的，还应当征得公安机关交通管理部门的同意。施工作业单位应当在经批准的路段和时间内施工作业，并在距离施工作业地点来车方向安全距离处设置明显的安全警示标志，采取防护措施；施工作业完毕，应当迅速清除道路上的障碍物，消除安全隐患，经道路主管部门和公安机关交通管理部门验收合格，符合通行要求后，方可恢复通行。对未中断交通的施工作业道路，公安机关交通管理部门应当加强交通安全监督检查，维护道路交通秩序。"

@[legal_source] def sourceLaw39 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 39, "1"⟩
  quotation := "公安机关交通管理部门根据道路和交通流量的具体情况，可以对机动车、非机动车、行人采取疏导、限制通行、禁止通行等措施。遇有大型群众性活动、大范围施工等情况，需要采取限制交通的措施，或者作出与公众的道路交通活动直接有关的决定，应当提前向社会公告。"

@[legal_source] def sourceReg35 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 35, "1-2"⟩
  quotation := "道路养护施工单位在道路上进行养护、维修时，应当按照规定设置规范的安全警示标志和安全防护设施。道路养护施工作业车辆、机械应当安装示警灯，喷涂明显的标志图案，作业时应当开启示警灯和危险报警闪光灯。对未中断交通的施工作业道路，公安机关交通管理部门应当加强交通安全监督检查。发生交通阻塞时，及时做好分流、疏导，维护交通秩序。道路施工需要车辆绕行的，施工单位应当在绕行处设置标志；不能绕行的，应当修建临时通道，保证车辆和行人通行。需要封闭道路中断交通的，除紧急情况外，应当提前5日向社会公告。"

@[legal_model] def lawWorksModelBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (Project → Fact) × (Project → Fact) ×
      (Project → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact) × (Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw32
     supporting :=
       [⟨sourceLaw31, .relatedProvision, "未经许可不得占用道路从事非交通活动"⟩,
        ⟨sourceLaw39, .relatedProvision, "大范围施工限制措施及直接决定提前公告"⟩]
     methods := [.literal]
     conclusion := "道交法第31、32、39条规定非交通占用禁令、工程施工双前置同意、施工期间防护与完工验收恢复通行及一般提前公告。"
     scopeNote := "施工许可与完工验收恢复通行分阶段独立判定；紧急封路豁免不自动取消第39条直接决定公告触发。"
     externalFacts := ["占用性质与许可、工程类型、影响交通安全事实、两部门事先同意与完工验收、现场防护及公告事实。"] },
   (occupationBan, roadConsentRequired, trafficConsentRequired, missingPriorConsent,
    siteCompliant, cleanupCompliant, reopeningConditions, generalNoticeMissing)⟩

@[legal_model] def reg35WorksModelBinding :
    LegalModel ((Site → WorksDuty → Fact) × (Fact → Fact → Fact) × (Fact → Fact → Option Nat → Fact)) :=
  ⟨{ source := sourceReg35
     methods := [.literal]
     conclusion := "实施条例第35条规定养护施工设施与作业车辆义务、未中断交通疏导、绕行/临时通道二选一及非紧急封闭道路提前5日公告。"
     scopeNote := "提前公告天数按整日计算，满5日不触发不足5日违背。"
     externalFacts := ["养护维修事实、作业车辆运行状态、交通中断与阻塞、绕行可行性、封路需要、紧急情况及提前公告天数。"] },
   (trigger, fiveDayDuty, shortNotice)⟩

end CnLaw.Semantics.RoadTrafficWorks
