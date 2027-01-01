import CnLaw.Semantics.Administrative.RoadTraffic.Facilities
import CnLaw.Semantics.Administrative.RoadTraffic.Warnings
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 46 and 56, Regulations 62–65. Conditions at a single place
and time are simultaneous unless the rule explicitly orders phases. -/
namespace CnLaw.Semantics.RoadTrafficStops

open RoadTrafficBorrowing (Fact)
open RoadTrafficWarnings (slowAndSoundHorn)
open RoadTrafficFacilities (Agency ParkingSite lawMarking)
open RoadTrafficIndications (RailDisplay railPassage)

/-- A known signal or a manager supplies control. "没有交通信号或者管理人员"
is read as neither being present. An extinguished red signal is still present. -/
@[legal_model] def railFallback (signal manager : Fact) : Fact := signal.negate.both manager.negate

@[legal_model] def railCompliance (signal manager obeyed slowed stoppedBefore safeBefore : Fact) : Fact :=
  let control := signal.either manager
  (control.both obeyed).either
    ((railFallback signal manager).both ((slowed.either stoppedBefore).both safeBefore))

theorem rail_fallback_iff (s m : Fact) :
    railFallback s m = .yes ↔ s = .no ∧ m = .no := by cases s <;> cases m <;> decide

/-- Regulation 65(1) is additional to Law 46. -/
@[legal_model] def oversizeRailBreach (oversized assignedCrossing assignedTime : Fact) : Fact :=
  oversized.both (assignedCrossing.both assignedTime).negate

@[legal_model] def ferryCompliance (obeyStaff atAssignedPlace queued boardingOrLeaving lowSpeed : Fact) : Fact :=
  (obeyStaff.both (atAssignedPlace.both queued)).both (boardingOrLeaving.negate.either lowSpeed)

@[legal_model] def floodedPassage (stoppedToInspect safetyConfirmedThen proceededSlowly : Fact) : Fact :=
  stoppedToInspect.both (safetyConfirmedThen.both proceededSlowly)

theorem flooded_passage_yes_iff (inspect safe slow : Fact) :
    floodedPassage inspect safe slow = .yes ↔
      inspect = .yes ∧ safe = .yes ∧ slow = .yes := by
  cases inspect <;> cases safe <;> cases slow <;> decide

theorem flooded_passage_no_iff (inspect safe slow : Fact) :
    floodedPassage inspect safe slow = .no ↔
      inspect = .no ∨ safe = .no ∨ slow = .no := by
  cases inspect <;> cases safe <;> cases slow <;> decide

theorem flooded_passage_unknown_iff (inspect safe slow : Fact) :
    floodedPassage inspect safe slow = .unknown ↔
      inspect ≠ .no ∧ safe ≠ .no ∧ slow ≠ .no ∧
        (inspect = .unknown ∨ safe = .unknown ∨ slow = .unknown) := by
  cases inspect <;> cases safe <;> cases slow <;> decide

theorem ferry_compliance_yes_iff (obey assigned queued boarding lowSpeed : Fact) :
    ferryCompliance obey assigned queued boarding lowSpeed = .yes ↔
      obey = .yes ∧ assigned = .yes ∧ queued = .yes ∧ (boarding = .no ∨ lowSpeed = .yes) := by
  cases obey <;> cases assigned <;> cases queued <;> cases boarding <;> cases lowSpeed <;> decide

theorem ferry_compliance_no_iff (obey assigned queued boarding lowSpeed : Fact) :
    ferryCompliance obey assigned queued boarding lowSpeed = .no ↔
      obey = .no ∨ assigned = .no ∨ queued = .no ∨ (boarding = .yes ∧ lowSpeed = .no) := by
  cases obey <;> cases assigned <;> cases queued <;> cases boarding <;> cases lowSpeed <;> decide

theorem ferry_compliance_unknown_iff (obey assigned queued boarding lowSpeed : Fact) :
    ferryCompliance obey assigned queued boarding lowSpeed = .unknown ↔
      obey ≠ .no ∧ assigned ≠ .no ∧ queued ≠ .no ∧ ¬(boarding = .yes ∧ lowSpeed = .no) ∧
        (obey = .unknown ∨ assigned = .unknown ∨ queued = .unknown ∨
          (boarding ≠ .no ∧ lowSpeed ≠ .yes)) := by
  cases obey <;> cases assigned <;> cases queued <;> cases boarding <;> cases lowSpeed <;> decide

example : railCompliance .yes .no (railPassage .singleRed) .yes .yes .yes = .no ∧
    railCompliance .yes .no (railPassage .redExtinguished) .no .no .unknown = .yes ∧
    railCompliance .no .yes .yes .no .no .no = .yes ∧
    railCompliance .no .no .unknown .yes .no .yes = .yes ∧
    railCompliance .no .no .unknown .no .yes .no = .no ∧
    railCompliance .unknown .no .yes .no .no .unknown = .unknown ∧
    oversizeRailBreach .yes .yes .no = .yes ∧ oversizeRailBreach .yes .yes .yes = .no ∧
    ferryCompliance .yes .yes .yes .yes .no = .no ∧ ferryCompliance .yes .yes .yes .no .no = .yes ∧
    ferryCompliance .yes .yes .no .no .no = .no ∧
    floodedPassage .no .yes .yes = .no ∧ floodedPassage .yes .yes .yes = .yes ∧
    floodedPassage .yes .yes .no = .no ∧ floodedPassage .yes .unknown .yes = .unknown := by decide

/-- Permission to mark does not prove a bay exists. -/
@[legal_model] def sidewalkBan (sidewalk markedAsBay : Fact) (agency : Agency) (site : ParkingSite) : Fact :=
  sidewalk.both (markedAsBay.both (lawMarking agency site)).negate

@[legal_model] def parkingBreach (designated sidewalk markedAsBay : Fact) (agency : Agency) (site : ParkingSite) :
    Fact := designated.negate.either (sidewalkBan sidewalk markedAsBay agency site)

/-- Regulation 63(1). A qualifying divider separates the motor lane
from non-motor or pedestrian space. -/
@[legal_model] def directStopBan (prohibitorySignOrMarking divider crosswalk construction : Fact) : Fact :=
  (prohibitorySignOrMarking.either divider).either (crosswalk.either construction)

@[legal_auxiliary "实施条例第63条第2项50米禁停地点（含窄路宽度参数）"] inductive Landmark where
  | intersection | railCrossing | sharpBend | narrowRoad (widthMm : Option Nat)
  | bridge | steepSlope | tunnel
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Facility where
  | busStop | firstAid | fillingStation | hydrant | fireStation
  deriving DecidableEq, Repr

@[legal_model] def atMostKnown (limit : Nat) : Option Nat → Fact
  | none => .unknown
  | some d => if d ≤ limit then .yes else .no

/-- Zero denotes the site itself. Distances are from the named site,
not from an unrelated facility on the same road. -/
@[legal_model] def landmarkBan (place : Landmark) (distanceMm : Option Nat) : Fact :=
  let qualifies : Fact := match place with
    | .narrowRoad none => .unknown
    | .narrowRoad (some w) => if w < 4000 then .yes else .no
    | _ => .yes
  qualifies.both (atMostKnown 50000 distanceMm)

@[legal_model] def facilityBan (_ : Facility) (distanceMm : Option Nat) (usingThatFacility : Fact) : Fact :=
  (atMostKnown 30000 distanceMm).both usingThatFacility.negate

/-- A use exception only removes the corresponding facility trigger. -/
@[legal_model] def combinedStopBan (direct landmark facility impedesVehicles impedesPedestrians : Fact) : Fact :=
  (direct.either (landmark.either facility)).either (impedesVehicles.either impedesPedestrians)

theorem combined_stop_ban_iff (direct landmark facility vehicles pedestrians : Fact) :
    (combinedStopBan direct landmark facility vehicles pedestrians = .yes ↔
      direct = .yes ∨ landmark = .yes ∨ facility = .yes ∨ vehicles = .yes ∨ pedestrians = .yes) ∧
    (combinedStopBan direct landmark facility vehicles pedestrians = .no ↔
      direct = .no ∧ landmark = .no ∧ facility = .no ∧ vehicles = .no ∧ pedestrians = .no) := by
  have yes (a b : Fact) : a.either b = .yes ↔ a = .yes ∨ b = .yes := by
    cases a <;> cases b <;> decide
  have no (a b : Fact) : a.either b = .no ↔ a = .no ∧ b = .no := by
    cases a <;> cases b <;> decide
  simp [combinedStopBan, yes, no, or_assoc, and_assoc]

theorem narrow_ban_iff (width distance : Nat) :
    landmarkBan (.narrowRoad (some width)) (some distance) = .yes ↔
      width < 4000 ∧ distance ≤ 50000 := by
  by_cases w : width < 4000 <;> by_cases d : distance ≤ 50000 <;>
    simp [landmarkBan, atMostKnown, w, d, Fact.both]

theorem facility_ban_iff (f : Facility) (d : Nat) (used : Fact) :
    facilityBan f (some d) used = .yes ↔ d ≤ 30000 ∧ used = .no := by
  cases used <;> by_cases h : d ≤ 30000 <;>
    simp [facilityBan, atMostKnown, Fact.negate, Fact.both, h]

theorem facility_exception_preserves_landmark (f : Facility) (d : Option Nat) (other v p : Fact) :
    combinedStopBan other .yes (facilityBan f d .yes) v p = .yes := by
  cases other <;> rfl

@[legal_model] structure TemporaryStop where
  fullyStopped : Fact
  openingOrBoardingOrAlighting : Fact
  doorOperationImpedesOthers : Fact
  roadside : Fact
  closeToRight : Fact
  driverLeaves : Fact
  loadingOrPassengerExchangeFinished : Fact
  departsImmediately : Fact
  cityBus : Fact
  passengerExchange : Fact
  atStation : Fact

@[legal_model] def stopConductBreach (s : TemporaryStop) : Fact :=
  let doors := (s.fullyStopped.negate.both s.openingOrBoardingOrAlighting).either
    s.doorOperationImpedesOthers
  let delay := s.loadingOrPassengerExchangeFinished.both s.departsImmediately.negate
  let roadside := s.roadside.both (s.closeToRight.negate.either (s.driverLeaves.either delay))
  let bus := s.cityBus.both (s.passengerExchange.both s.atStation.negate)
  doors.either (roadside.either bus)

@[legal_auxiliary "合规临时停车示例场景常量"] private def atStop : TemporaryStop :=
  ⟨.yes,.yes,.no,.yes,.yes,.no,.yes,.yes,.yes,.yes,.yes⟩

example : parkingBreach .yes .yes .yes .cityDepartment ⟨.yes,.no,.no⟩ = .no ∧
    parkingBreach .yes .yes .no .cityDepartment ⟨.yes,.no,.no⟩ = .yes ∧
    parkingBreach .no .no .no .unknown ⟨.unknown,.unknown,.unknown⟩ = .yes ∧
    directStopBan .no .no .yes .no = .yes ∧
    combinedStopBan .no .no .no .no .yes = .yes ∧
    stopConductBreach atStop = .no ∧ stopConductBreach {atStop with fullyStopped := .no} = .yes ∧
    stopConductBreach {atStop with driverLeaves := .yes} = .yes ∧
    stopConductBreach {atStop with departsImmediately := .no} = .yes ∧
    stopConductBreach {atStop with atStation := .no} = .yes := by decide

example : landmarkBan (.narrowRoad (some 3999)) (some 49999) = .yes ∧
    landmarkBan (.narrowRoad (some 4000)) (some 50000) = .no ∧
    landmarkBan (.narrowRoad (some 4001)) (some 50000) = .no ∧
    landmarkBan .bridge (some 50000) = .yes ∧ landmarkBan .bridge (some 50001) = .no ∧
    landmarkBan .bridge none = .unknown ∧ facilityBan .hydrant (some 29999) .no = .yes ∧
    facilityBan .busStop (some 30000) .no = .yes ∧ facilityBan .busStop (some 30001) .no = .no ∧
    facilityBan .busStop (some 0) .yes = .no := by decide

@[legal_auxiliary "实施条例第62条禁止驾驶行为分派标签"] inductive DrivingAction where
  | openDoorOrCompartment | windowObjectsObscuringView
  | handheldPhone | television | otherDistraction | engineOff | neutralCoast
  | throwOntoRoad | handsOffBars | hangOnBars
  deriving DecidableEq, Repr

@[legal_model] def drivingBan (steepDescent motorcycle : Fact) : DrivingAction → Fact
  | .engineOff | .neutralCoast => steepDescent
  | .handsOffBars | .hangOnBars => motorcycle
  | _ => .yes

/-- Snapshot of the current uninterrupted spell. A later stop cannot
retroactively clear a breach observed during this spell. -/
@[legal_model] def drivingOverLimit (seconds : Option Nat) : Fact := (atMostKnown 14400 seconds).negate

/-- A separate check of insufficient rest before resumption following
a spell exceeding four hours. Zero means no stop, none is unknown. -/
@[legal_model] def restBreach (drivingSeconds restSeconds : Option Nat) : Fact :=
  (drivingOverLimit drivingSeconds).both (atMostKnown 1199 restSeconds)

theorem rest_breach_iff (drive rest : Nat) :
    restBreach (some drive) (some rest) = .yes ↔ 14400 < drive ∧ rest < 1200 := by
  by_cases h : drive ≤ 14400 <;> by_cases r : rest ≤ 1199 <;>
    simp [restBreach, drivingOverLimit, atMostKnown, h, r, Fact.both, Fact.negate] <;> omega

theorem driving_limit_iff (s : Nat) :
    drivingOverLimit (some s) = .yes ↔ 14400 < s := by
  by_cases h : s ≤ 14400 <;> simp [drivingOverLimit, atMostKnown, h, Fact.negate] <;> omega

example : drivingBan .no .no .handheldPhone = .yes ∧ drivingBan .no .no .neutralCoast = .no ∧
    drivingBan .yes .no .engineOff = .yes ∧ drivingBan .unknown .no .handsOffBars = .no ∧
    drivingBan .no .yes .hangOnBars = .yes ∧ restBreach (some 14399) (some 0) = .no ∧
    restBreach (some 14400) (some 0) = .no ∧ restBreach (some 14401) (some 0) = .yes ∧
    restBreach (some 14401) (some 1199) = .yes ∧ restBreach (some 14401) (some 1200) = .no ∧
    restBreach (some 14401) (some 1201) = .no ∧ restBreach (some 14401) none = .unknown := by decide

/-- Art. 62(8) with a separate scope input for an express local carve-out
matching Art. 59(2), as in Shenzhen notice 深环规〔2026〕5号, clause 1. -/
@[legal_model] def hornBan (zone explicitException duty : Fact) : Fact :=
  zone.both (explicitException.both duty).negate

theorem horn_overlap_iff (sight pass urgent zone exceptionGranted : Fact) :
    let duty := slowAndSoundHorn sight pass urgent
    (duty = .yes ∧ hornBan zone exceptionGranted duty = .yes) ↔
      duty = .yes ∧ zone = .yes ∧ exceptionGranted = .no := by
  dsimp only
  cases slowAndSoundHorn sight pass urgent <;> cases zone <;> cases exceptionGranted <;> decide

example : hornBan .yes .yes .yes = .no ∧ hornBan .yes .yes .no = .yes ∧
    hornBan .yes .unknown .yes = .unknown ∧ hornBan .no .no .yes = .no := by decide

@[legal_auxiliary "道交法第56条第1款准用第33条跨条引用解析辅助函数"] def parkingReference : Option TextPosition := do
  let ref ← Generated.resolvedRefs.find? fun r =>
    r.site.sec.lawId == "road_traffic_safety_law" &&
    r.site.sec.articleId == ArticleId.ordinary 56 && r.site.path == "1" &&
    r.target.sec.lawId == "road_traffic_safety_law" &&
    r.target.sec.articleId == ArticleId.ordinary 33 && r.target.path == "" && r.words == "本法第三十三条"
  guard ref.ok
  TextPosition.ofPath? Generated.corpusDigest? ref.target.sec [2]

open Generated
@[legal_auxiliary "验证停放临停与特殊路段通行条文定位及第33条引用可解析"] theorem stop_citations_resolve :
    parkingReference = TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_33 [2] ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_46 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_56 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_56 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 5]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 6]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 7]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1, 8]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 5]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1, 6]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_64 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_65 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_65 [2]).isSome = true := by
  decide +kernel

@[legal_source] def sourceLaw46 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 46, "1"⟩
  quotation := "机动车通过铁路道口时，应当按照交通信号或者管理人员的指挥通行；没有交通信号或者管理人员的，应当减速或者停车，在确认安全后通过。"

@[legal_source] def sourceLaw56 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 56, "0"⟩
  quotation := "机动车应当在规定地点停放。禁止在人行道上停放机动车；但是，依照本法第三十三条规定施划的停车泊位除外。\n在道路上临时停车的，不得妨碍其他车辆和行人通行。"

@[legal_source] def sourceReg62 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 62, "1"⟩
  quotation := "驾驶机动车不得有下列行为：(一)在车门、车厢没有关好时行车；(二)在机动车驾驶室的前后窗范围内悬挂、放置妨碍驾驶人视线的物品；(三)拨打接听手持电话、观看电视等妨碍安全驾驶的行为；(四)下陡坡时熄火或者空挡滑行；(五)向道路上抛撒物品；(六)驾驶摩托车手离车把或者在车把上悬挂物品；(七)连续驾驶机动车超过4小时未停车休息或者停车休息时间少于20分钟；(八)在禁止鸣喇叭的区域或者路段鸣喇叭。"

@[legal_source] def sourceReg63 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 63, "1"⟩
  quotation := "机动车在道路上临时停车，应当遵守下列规定：(一)在设有禁停标志、标线的路段，在机动车道与非机动车道、人行道之间设有隔离设施的路段以及人行横道、施工地段，不得停车；(二)交叉路口、铁路道口、急弯路、宽度不足4米的窄路、桥梁、陡坡、隧道以及距离上述地点50米以内的路段，不得停车；(三)公共汽车站、急救站、加油站、消防栓或者消防队(站)门前以及距离上述地点30米以内的路段，除使用上述设施的以外，不得停车；(四)车辆停稳前不得开车门和上下人员，开关车门不得妨碍其他车辆和行人通行；(五)路边停车应当紧靠道路右侧，机动车驾驶人不得离车，上下人员或者装卸物品后，立即驶离；(六)城市公共汽车不得在站点以外的路段停车上下乘客。"

@[legal_source] def sourceReg64 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 64, "1"⟩
  quotation := "机动车行经漫水路或者漫水桥时，应当停车察明水情，确认安全后，低速通过。"

@[legal_source] def sourceReg65 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 65, "1-2"⟩
  quotation := "机动车载运超限物品行经铁路道口的，应当按照当地铁路部门指定的铁路道口、时间通过。机动车行经渡口，应当服从渡口管理人员指挥，按照指定地点依次待渡。机动车上下渡船时，应当低速慢行。"

@[legal_model] def law4656ModelBinding :
    LegalModel ((Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Agency → ParkingSite → Fact) ×
      (Fact → Fact → Fact → Agency → ParkingSite → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw56
     supporting := [⟨sourceReg63, .relatedProvision, "道路临时停车的独立地点限制"⟩,
       ⟨sourceLaw46, .relatedProvision, "机动车通过铁路道口信号/人员指挥及无控兜底"⟩]
     methods := [.literal]
     conclusion := "道交法第46、56条规定机动车通过铁路道口及规定地点停放、人行道禁停（第33条泊位除外）与临停不妨碍通行规则。"
     scopeNote := "施划权限不等于泊位已实际施划；红灯熄灭仍属存在交通信号。"
     externalFacts := ["铁路信号与管理人员、停放地点、人行道与泊位施划事实、临停地点限制及对车辆和行人的妨碍。"] },
   (railFallback, railCompliance, sidewalkBan, parkingBreach, combinedStopBan)⟩

@[legal_model] def reg626465ModelBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact) × (Fact → Fact → DrivingAction → Fact) ×
      (Option Nat → Fact) × (Option Nat → Option Nat → Fact) × (Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg62
     supporting :=
       [⟨sourceReg64, .relatedProvision, "漫水路漫水桥停车察明水情低速通过"⟩,
        ⟨sourceReg65, .relatedProvision, "超限物品过铁路道口与渡口待渡低速上下船"⟩]
     methods := [.literal]
     conclusion := "实施条例第62、64、65条规定八项驾驶禁令（含连续驾驶超4小时且休息不足20分钟、禁鸣区鸣喇叭）、漫水路桥与铁路超限/渡口规则。"
     scopeNote := "驾驶时长与休息时长按精确秒数（14400秒/1200秒）判定；禁鸣区例外作为外部地方规定开关输入。"
     externalFacts := ["连续驾驶秒数、休息秒数、禁鸣区与地方例外、漫水/渡口/超限事实。"] },
   (oversizeRailBreach, ferryCompliance, floodedPassage, drivingBan, drivingOverLimit,
    restBreach, hornBan)⟩

@[legal_model] def reg63ModelBinding :
    LegalModel ((Fact → Fact → Fact → Fact → Fact) × (Nat → Option Nat → Fact) ×
      (Landmark → Option Nat → Fact) × (Facility → Option Nat → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact) × (TemporaryStop → Fact)) :=
  ⟨{ source := sourceReg63
     methods := [.literal]
     conclusion := "实施条例第63条规定六项临时停车禁令：禁停路段/隔离/斑马线/施工、七类地标50米内（含不足4米窄路）、五类设施30米内（使用除外）及车门/靠右/公交站点义务。"
     scopeNote := "设施使用例外仅解除第3项设施触发，不覆盖第2项50米地标禁停。"
     externalFacts := ["路段标志标线、地标与设施距离毫米数、窄路宽度、使用设施状态及临时停车动作。"] },
   (directStopBan, atMostKnown, landmarkBan, facilityBan, combinedStopBan, stopConductBreach)⟩

@[legal_model] def facilityScope : LegalModel (List Facility) :=
  ⟨reg63ModelBinding.reading, [.busStop, .firstAid, .fillingStation, .hydrant, .fireStation]⟩

@[legal_model] def facilityMapping : LegalModel.EnumerationMapping facilityScope :=
  { entries :=
      [("公共汽车站", [.busStop]),
       ("急救站", [.firstAid]),
       ("加油站", [.fillingStation]),
       ("消防栓", [.hydrant]),
       ("消防队(站)", [.fireStation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficStops
