import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayIncident
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 52, Regulations 57–60. The raw distance tests are kept separate
from the expressway priority interpretation. One sign, same reference point,
rear aligned with approaching traffic in the distance comparison. -/
namespace CnLaw.Semantics.RoadTrafficWarnings

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpresswayIncident (Facts dutyTrigger warningPositionValid)
open RoadTrafficExpressway (visibilityTier weatherDutyTrigger rampDutyTrigger)

@[legal_auxiliary "道交法第52条故障处置义务分派标签"] inductive BreakdownDuty where
  | immediateHazards | moveClear | continuousHazards | warnApproachingTraffic | promptReport
  deriving DecidableEq, Repr

@[legal_model] def breakdownDuty (f : Facts) (reportNecessary : Fact) (d : BreakdownDuty) : Fact :=
  (f.breakdown.both f.needsStopForRepair).both <|
    match d with
    | .immediateHazards => .yes
    | .moveClear => f.difficultToMove.negate
    | .continuousHazards | .warnApproachingTraffic => f.difficultToMove
    | .promptReport => f.difficultToMove.both reportNecessary

theorem breakdown_duty_iff (f : Facts) (necessary : Fact) (d : BreakdownDuty) :
    breakdownDuty f necessary d = .yes ↔
      (f.breakdown = .yes ∧ f.needsStopForRepair = .yes) ∧
      match d with
      | .immediateHazards => True
      | .moveClear => f.difficultToMove = .no
      | .continuousHazards | .warnApproachingTraffic => f.difficultToMove = .yes
      | .promptReport => f.difficultToMove = .yes ∧ necessary = .yes := by
  have both (a b : Fact) : a.both b = .yes ↔ a = .yes ∧ b = .yes := by
    cases a <;> cases b <;> decide
  have neg (a : Fact) : a.negate = .yes ↔ a = .no := by cases a <;> decide
  cases d <;> simp [breakdownDuty, both, neg]

@[legal_auxiliary "实施条例第60条故障或事故警示与灯光义务分派标签"] inductive IncidentDuty where
  | hazards | rearSign | outline | rearPosition
  deriving DecidableEq, Repr

@[legal_model] def incidentDuty (f : Facts) (obstructs night : Fact) (d : IncidentDuty) : Fact :=
  ((f.breakdown.either f.trafficCrash).both (obstructs.both f.difficultToMove)).both <|
    match d with
    | .hazards | .rearSign => .yes
    | .outline | .rearPosition => night

@[legal_model] def rearPositionValid (behind : Fact) (mm : Option Nat) : Fact :=
  behind.both <| match mm with
  | none => .unknown
  | some n => if 50000 ≤ n ∧ n ≤ 100000 then .yes else .no

@[legal_auxiliary "警示标志距离适用规则判定结果枚举"] inductive DistanceRule where
  | general | expressway | neither | unresolved
  deriving DecidableEq, Repr

/-- The crash-only extension is an explicit interpretive input based on
Beijing traffic police guidance. Unknown extension does not silently
select the shorter interval. The choice affects sign distance only. -/
@[legal_model] def distanceRule (f : Facts) (obstructs extendToCrash : Fact) : DistanceRule :=
  let general := incidentDuty f obstructs .unknown .rearSign
  let crashExtension := f.road.expresswayScope.both
    (f.trafficCrash.both (general.both extendToCrash))
  match (dutyTrigger f .placeWarningSign).either crashExtension with
  | .yes => .expressway
  | .unknown => .unresolved
  | .no => match general with
    | .yes => .general
    | .no => .neither
    | .unknown => .unresolved

theorem general_distance_iff (mm : Nat) :
    rearPositionValid .yes (some mm) = .yes ↔ 50000 ≤ mm ∧ mm ≤ 100000 := by
  by_cases h : 50000 ≤ mm ∧ mm ≤ 100000 <;> simp [rearPositionValid, Fact.both, h]

theorem no_single_sign (mm : Nat) :
    ¬ (rearPositionValid .yes (some mm) = .yes ∧
       warningPositionValid .yes (some mm) = .yes) := by
  rw [general_distance_iff, RoadTrafficExpresswayIncident.warning_distance_iff]
  omega

theorem expressway_distance_priority (f : Facts) (obstructs extension : Fact)
    (h : dutyTrigger f .placeWarningSign = .yes) :
    distanceRule f obstructs extension = .expressway := by
  unfold distanceRule
  rw [h]
  rfl

theorem incident_trigger_iff (f : Facts) (obstructs night : Fact) :
    incidentDuty f obstructs night .rearSign = .yes ↔
      (f.breakdown = .yes ∨ f.trafficCrash = .yes) ∧ obstructs = .yes ∧
        f.difficultToMove = .yes := by
  cases hb : f.breakdown <;> cases hc : f.trafficCrash <;> cases obstructs <;>
    cases hd : f.difficultToMove <;>
    simp [incidentDuty, hb, hc, hd, Fact.both, Fact.either, Fact.negate]

@[legal_auxiliary "高速公路故障停车示例场景常量"] def stopped : Facts :=
  ⟨.expressway,.yes,.no,.yes,.yes,.yes⟩

example : breakdownDuty stopped .no .immediateHazards = .yes ∧
    breakdownDuty stopped .no .continuousHazards = .yes ∧
    breakdownDuty stopped .no .warnApproachingTraffic = .yes ∧
    breakdownDuty stopped .no .moveClear = .no ∧
    breakdownDuty stopped .no .promptReport = .no ∧ dutyTrigger stopped .reportPromptly = .yes ∧
    breakdownDuty stopped .yes .promptReport = .yes ∧
    breakdownDuty {stopped with difficultToMove := .no} .no .moveClear = .yes ∧
    breakdownDuty {stopped with needsStopForRepair := .no} .yes .immediateHazards = .no ∧
    incidentDuty stopped .yes .yes .hazards = .yes ∧
    incidentDuty stopped .yes .yes .outline = .yes ∧
    incidentDuty stopped .yes .yes .rearPosition = .yes ∧
    incidentDuty stopped .yes .no .rearPosition = .no ∧
    incidentDuty stopped .no .yes .rearSign = .no ∧
    incidentDuty stopped .unknown .yes .rearSign = .unknown := by decide

example : let crash := {stopped with breakdown := .no, trafficCrash := .yes, needsStopForRepair := .no}
    distanceRule crash .yes .no = .general ∧ distanceRule crash .yes .yes = .expressway ∧
    distanceRule crash .yes .unknown = .unresolved ∧
    distanceRule {stopped with road := .other} .yes .yes = .general ∧
    distanceRule {stopped with road := .other} .no .yes = .neither ∧
    rearPositionValid .yes (some 49999) = .no ∧ rearPositionValid .yes (some 50000) = .yes ∧
    rearPositionValid .yes (some 100000) = .yes ∧ rearPositionValid .yes (some 100001) = .no ∧
    rearPositionValid .no (some 70000) = .no ∧ rearPositionValid .yes none = .unknown := by decide

@[legal_model, legal_non_action] inductive Manoeuvre where
  | turnLeft | changeLeft | prepareOvertake | leaveParking | uTurn
  | turnRight | changeRight | returnAfterOvertake | roadsideStop
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Indicator where
  | left | right
  deriving DecidableEq, Repr

@[legal_model] def advanceIndicator : Manoeuvre → Indicator
  | .turnLeft | .changeLeft | .prepareOvertake | .leaveParking | .uTurn => .left
  | .turnRight | .changeRight | .returnAfterOvertake | .roadsideStop => .right

@[legal_model] structure Conditions where
  night : Fact
  unlitOrPoorLighting : Fact
  lowVisibilityWeather : Fact
  fog : Fact
  followingCloselySameDirection : Fact

@[legal_auxiliary "实施条例第58条夜间与低能见度灯光使用义务分派标签"] inductive LightDuty where
  | headlamps | outline | rearPosition | noHighBeam | fogLamps | hazardLights
  deriving DecidableEq, Repr

@[legal_model] def lightDuty (c : Conditions) : LightDuty → Fact
  | .headlamps | .outline | .rearPosition =>
      (c.night.both c.unlitOrPoorLighting).either c.lowVisibilityWeather
  | .noHighBeam => c.followingCloselySameDirection
  | .fogLamps | .hazardLights => c.fog

@[legal_model, legal_non_action] inductive NightSite where
  | sharpCurve | slope | archedBridge | crosswalk | junctionWithoutSignalLights | other | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非实施条例第59条第1款列举夜间路段"] NightSite.other
attribute [legal_auxiliary "夜间路段类别未知时的三值认识边界"] NightSite.unknown

@[legal_model] def alternateBeams (night : Fact) (site : NightSite) : Fact :=
  night.both <| match site with
    | .other => .no
    | .unknown => .unknown
    | _ => .yes

/-- Includes approaching curves and hill crests that impede sight. -/
@[legal_model] def slowAndSoundHorn (approachingSightHazard overtaking emergency : Fact) : Fact :=
  approachingSightHazard.either (overtaking.either emergency)

theorem fog_hazards_retained (c : Conditions) (h : c.fog = .yes) (mm : Option Nat) :
    (lightDuty c .hazardLights).either
      (weatherDutyTrigger (visibilityTier c.lowVisibilityWeather mm) .hazardLights) = .yes := by
  unfold lightDuty
  rw [h]
  rfl

theorem beam_overlap (c : Conditions) :
    (lightDuty c .noHighBeam = .yes ∧ alternateBeams c.night .sharpCurve = .yes) ↔
      c.followingCloselySameDirection = .yes ∧ c.night = .yes := by
  cases hn : c.night <;> simp [alternateBeams, lightDuty, Fact.both]

example : advanceIndicator .changeLeft = .left ∧ rampDutyTrigger .enterFromRamp .leftIndicator = .yes ∧
    advanceIndicator .changeRight = .right ∧ rampDutyTrigger .exitExpressway .rightIndicator = .yes ∧
    advanceIndicator .prepareOvertake = .left ∧ advanceIndicator .returnAfterOvertake = .right ∧
    advanceIndicator .leaveParking = .left ∧ advanceIndicator .roadsideStop = .right ∧
    advanceIndicator .turnLeft = .left ∧ advanceIndicator .uTurn = .left ∧
    advanceIndicator .turnRight = .right := by decide

example : let c : Conditions := ⟨.no,.no,.yes,.yes,.no⟩
    lightDuty c .headlamps = .yes ∧ lightDuty c .outline = .yes ∧
    lightDuty c .rearPosition = .yes ∧ lightDuty c .fogLamps = .yes ∧
    lightDuty c .hazardLights = .yes ∧ weatherDutyTrigger (visibilityTier .yes (some 100000)) .hazardLights = .no ∧
    lightDuty {c with night := .yes, unlitOrPoorLighting := .yes, lowVisibilityWeather := .no, fog := .no} .headlamps = .yes ∧
    lightDuty {c with lowVisibilityWeather := .unknown} .headlamps = .unknown ∧
    alternateBeams .no .crosswalk = .no ∧ alternateBeams .yes .other = .no ∧
    alternateBeams .yes .archedBridge = .yes ∧ alternateBeams .yes .unknown = .unknown ∧
    slowAndSoundHorn .yes .no .no = .yes ∧ slowAndSoundHorn .no .yes .no = .yes ∧
    slowAndSoundHorn .no .no .yes = .yes ∧ slowAndSoundHorn .no .no .no = .no := by decide

/-- Two successive phases of the same required alternation (one low,
one high). Test both orders, without assuming the gap can be changed. -/
@[legal_model] def beamPairPossible (firstClose secondClose : Bool) : Prop :=
  ∃ a b : Bool, a ≠ b ∧ (firstClose = true → a = false) ∧ (secondClose = true → b = false)

theorem beam_pair_iff (first second : Bool) :
    beamPairPossible first second ↔ first = false ∨ second = false := by
  unfold beamPairPossible
  cases first <;> cases second <;> decide

open Generated
@[legal_auxiliary "验证故障警示与灯光喇叭条文定位路径可解析"] theorem warning_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_52 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_57 [1,1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_57 [1,2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_58 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_59 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_59 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_60 [1]).isSome = true := by decide

@[legal_source] def sourceLaw52 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 52, "1"⟩
  quotation := "机动车在道路上发生故障，需要停车排除故障时，驾驶人应当立即开启危险报警闪光灯，将机动车移至不妨碍交通的地方停放；难以移动的，应当持续开启危险报警闪光灯，并在来车方向设置警告标志等措施扩大示警距离，必要时迅速报警。"

@[legal_source] def sourceReg57 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 57, "1"⟩
  quotation := "机动车应当按照下列规定使用转向灯：(一)向左转弯、向左变更车道、准备超车、驶离停车地点或者掉头时，应当提前开启左转向灯；(二)向右转弯、向右变更车道、超车完毕驶回原车道、靠路边停车时，应当提前开启右转向灯。"

@[legal_source] def sourceReg58 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 58, "1"⟩
  quotation := "机动车在夜间没有路灯、照明不良或者遇有雾、雨、雪、沙尘、冰雹等低能见度情况下行驶时，应当开启前照灯、示廓灯和后位灯，但同方向行驶的后车与前车近距离行驶时，不得使用远光灯。机动车雾天行驶应当开启雾灯和危险报警闪光灯。"

@[legal_source] def sourceReg59 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 59, "1-2"⟩
  quotation := "机动车在夜间通过急弯、坡路、拱桥、人行横道或者没有交通信号灯控制的路口时，应当交替使用远近光灯示意。机动车驶近急弯、坡道顶端等影响安全视距的路段以及超车或者遇有紧急情况时，应当减速慢行，并鸣喇叭示意。"

@[legal_source] def sourceReg60 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 60, "1"⟩
  quotation := "机动车在道路上发生故障或者发生交通事故，妨碍交通又难以移动的，应当按照规定开启危险报警闪光灯并在车后50米至100米处设置警告标志，夜间还应当同时开启示廓灯和后位灯。"

@[legal_model] def law52ModelBinding : LegalModel (Facts → Fact → BreakdownDuty → Fact) :=
  ⟨{ source := sourceLaw52
     methods := [.literal]
     conclusion := "道交法第52条规定故障停车立即开启双闪、移车、难以移动时持续双闪/扩大示警及必要时迅速报警。"
     scopeNote := "仅针对故障且需要停车排除故障情形触发。"
     externalFacts := ["故障状态、停车排除需求、难以移动及报警必要性。"] },
   breakdownDuty⟩

@[legal_model] def reg57ModelBinding : LegalModel (Manoeuvre → Indicator) :=
  ⟨{ source := sourceReg57
     methods := [.literal]
     conclusion := "实施条例第57条规定九类行驶动作对应的提前开启左/右转向灯规则。"
     scopeNote := "仅刻画动作与转向灯方向映射。"
     externalFacts := ["拟实施的九类机动车行驶动作。"] },
   advanceIndicator⟩

@[legal_model] def manoeuvreScope : LegalModel (List Manoeuvre) :=
  ⟨reg57ModelBinding.reading,
    [.turnLeft, .changeLeft, .prepareOvertake, .leaveParking, .uTurn,
     .turnRight, .changeRight, .returnAfterOvertake, .roadsideStop]⟩

@[legal_model] def manoeuvreMapping : LegalModel.EnumerationMapping manoeuvreScope :=
  { entries :=
      [("向左转弯", [.turnLeft]),
       ("向左变更车道", [.changeLeft]),
       ("准备超车", [.prepareOvertake]),
       ("驶离停车地点", [.leaveParking]),
       ("掉头", [.uTurn]),
       ("向右转弯", [.turnRight]),
       ("向右变更车道", [.changeRight]),
       ("超车完毕驶回原车道", [.returnAfterOvertake]),
       ("靠路边停车", [.roadsideStop])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def indicatorScope : LegalModel (List Indicator) :=
  ⟨reg57ModelBinding.reading, [.left, .right]⟩

@[legal_model] def indicatorMapping : LegalModel.EnumerationMapping indicatorScope :=
  { entries :=
      [("左转向灯", [.left]),
       ("右转向灯", [.right])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg5859ModelBinding :
    LegalModel ((Conditions → LightDuty → Fact) × (Fact → NightSite → Fact) ×
      (Fact → Fact → Fact → Fact) × (Bool → Bool → Prop)) :=
  ⟨{ source := sourceReg59
     supporting := [⟨sourceReg58, .relatedProvision, "夜间低能见度灯光、近距禁远光及雾天双闪"⟩]
     methods := [.literal]
     conclusion := "实施条例第58、59条规定夜间与低能见度灯光、近距离跟车禁远光与夜间急弯坡路交替远近光灯的并行边界及减速鸣喇叭示意。"
     scopeNote := "远近光交替与近距禁远光的字面冲突通过两相可行性精确刻画。"
     externalFacts := ["夜间、照明、低能见度、雾天、近距跟车、五类夜间路段及视距受阻/超车/紧急情况。"] },
   (lightDuty, alternateBeams, slowAndSoundHorn, beamPairPossible)⟩

@[legal_model] def nightSiteScope : LegalModel (List NightSite) :=
  ⟨reg5859ModelBinding.reading, [.sharpCurve, .slope, .archedBridge, .crosswalk, .junctionWithoutSignalLights]⟩

@[legal_model] def nightSiteMapping : LegalModel.EnumerationMapping nightSiteScope :=
  { entries :=
      [("急弯", [.sharpCurve]),
       ("坡路", [.slope]),
       ("拱桥", [.archedBridge]),
       ("人行横道", [.crosswalk]),
       ("没有交通信号灯控制的路口", [.junctionWithoutSignalLights])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg60ModelBinding :
    LegalModel ((Facts → Fact → Fact → IncidentDuty → Fact) × (Fact → Option Nat → Fact) ×
      (Facts → Fact → Fact → DistanceRule)) :=
  ⟨{ source := sourceReg60
     methods := [.literal]
     conclusion := "实施条例第60条规定妨碍交通又难以移动时车后50至100米设警告标志及夜间示廓灯/后位灯，并与高速150米以外规则对照。"
     scopeNote := "高速公路单纯事故延展至150米作为显式解释开关输入。"
     externalFacts := ["故障/事故、妨碍交通、难以移动、夜间、标志距离及是否适用高速事故延展。"] },
   (incidentDuty, rearPositionValid, distanceRule)⟩

end CnLaw.Semantics.RoadTrafficWarnings
