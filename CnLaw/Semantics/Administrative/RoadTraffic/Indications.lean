import CnLaw.Semantics.Administrative.RoadTraffic.Pedestrian
import CnLaw.Kernel.LegalModel.Attributes

/-! National signal types and facility duties (Law 25–27, Regulations 29–32).
An indication below is the effect of the specified display alone (39–43). -/
namespace CnLaw.Semantics.RoadTrafficIndications

open RoadTrafficBorrowing (Fact)

@[legal_model, legal_non_action] inductive Light where
  | motor | nonMotor | crosswalk | lane | direction | flashingWarning | levelCrossing
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Sign where
  | instruction | warning | prohibition | guide | tourism | constructionSafety | supplementary
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Marking where
  | instruction | warning | prohibition
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive PoliceSignal where
  | gesture | equipment
  deriving DecidableEq, Repr

@[legal_auxiliary "道交法第25条第2款四类交通信号组合封装类型"] inductive Signal where
  | light (kind : Light)
  | sign (kind : Sign)
  | marking (kind : Marking)
  | officer (kind : PoliceSignal)
  deriving DecidableEq, Repr

/-- Art. 25(3) covers installations, not live police commands. -/
@[legal_model] def installationRulesApply : Signal → Bool
  | .officer _ => false
  | _ => true

@[legal_model] def installationCompliant (safeFlow nationalStandard clear conspicuous accurate intact : Fact) : Fact :=
  safeFlow.both (nationalStandard.both (clear.both (conspicuous.both (accurate.both intact))))

@[legal_model, legal_non_action] inductive Change where
  | add | replace | update
  deriving DecidableEq, Repr

/-- Given a planned change, report timely implementation, advance public
notice and broad publicity triggers separately. -/
@[legal_model] def changeDuties (_ : Change) (needed restrictive : Fact) : Fact × Fact × Fact :=
  (needed, restrictive, restrictive)

@[legal_model, legal_non_action] inductive Colour where
  | red | green | yellow
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Meaning where
  | prohibit | permit | warn
  deriving DecidableEq, Repr

@[legal_model] def basicMeaning : Colour → Meaning
  | .red => .prohibit
  | .green => .permit
  | .yellow => .warn

/-- At a road/rail crossing. An advance warning sign is an additional
requirement at an unattended crossing. No distance in metres is assumed. -/
@[legal_model] def railProtection (lamp sign barrier unattended advanceSign : Fact) : Fact :=
  (lamp.either (sign.either barrier)).both (unattended.negate.either advanceSign)

@[legal_model] def crossingFacilityRequired (intersection concentratedCrossings : Fact) : Fact :=
  intersection.either concentratedCrossings

@[legal_model] def crossingFacilityProvided (zebra footbridge underpass : Fact) : Fact :=
  zebra.either (footbridge.either underpass)

@[legal_model] def audibleDeviceRequired (concentratedBlindTraffic crosswalkLightPresent : Fact) : Fact :=
  concentratedBlindTraffic.both crosswalkLightPresent

@[legal_model, legal_non_action] inductive PedestrianLight where
  | red | green | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "人行横道信号灯显示未知时的三值认识边界"] PedestrianLight.unknown

@[legal_model] structure CrossingResponse where
  entryForbidden : Fact
  greenPassage : Fact
  mayContinueOnRed : Fact
  mayWaitAtCentreOnRed : Fact
  deriving DecidableEq, Repr

@[legal_model] def pedestrianResponse (lamp : PedestrianLight) (alreadyEntered : Fact) : CrossingResponse :=
  match lamp with
  | .red => ⟨alreadyEntered.negate, .no, alreadyEntered, alreadyEntered⟩
  | .green => ⟨.no, .yes, .no, .no⟩
  | .unknown => ⟨if alreadyEntered = .yes then .no else .unknown, .unknown,
      alreadyEntered.both .unknown, alreadyEntered.both .unknown⟩

@[legal_model, legal_non_action] inductive Arrow where
  | left | up | right
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Movement where
  | leftTurn | straight | rightTurn
  deriving DecidableEq, Repr

@[legal_model] def indicated : Arrow → Movement
  | .left => .leftTurn
  | .up => .straight
  | .right => .rightTurn

@[legal_model, legal_non_action] inductive LaneDisplay where
  | greenArrow | redCross | redArrow | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "车道信号灯显示未知时的三值认识边界"] LaneDisplay.unknown

/-- For vehicles of this lane. Absence of a matching green permission
does not by itself amount to a red-lamp prohibition. -/
@[legal_model] def laneResponse (lamp : LaneDisplay) (matchesDirection : Fact) : Fact × Fact :=
  match lamp with
  | .greenArrow => (matchesDirection, .no)
  | .redCross | .redArrow => (.no, .yes)
  | .unknown => (matchesDirection.both .unknown, .unknown)

/-- Vehicles and pedestrians facing continuously flashing yellow. -/
@[legal_model] def flashingYellowPrecautions (lookedOut safetyConfirmedBeforePassing : Fact) : Fact :=
  lookedOut.both safetyConfirmedBeforePassing

@[legal_model, legal_non_action] inductive RailDisplay where
  | alternatingRed | singleRed | redExtinguished | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "铁路道口信号灯显示未知时的三值认识边界"] RailDisplay.unknown

/-- Both pedestrians and vehicles. Extinguished red is a known signal
state, not an uninstalled signal. -/
@[legal_model] def railPassage : RailDisplay → Fact
  | .alternatingRed | .singleRed => .no
  | .redExtinguished => .yes
  | .unknown => .unknown

theorem signal_change_duties_iff (c : Change) (needed restrictive timely notice publicity : Fact) :
    changeDuties c needed restrictive = (timely, notice, publicity) ↔
      timely = needed ∧ notice = restrictive ∧ publicity = restrictive := by
  simp [changeDuties, eq_comm]

theorem restrictive_change_notice (c : Change) (needed : Fact) :
    (changeDuties c needed .yes).2 = (.yes, .yes) := by rfl

theorem unattended_requires_advance (l s b : Fact) :
    railProtection l s b .yes .no = .no := by
  cases l <;> cases s <;> cases b <;> decide

theorem red_options_iff (entered : Fact) :
    ((pedestrianResponse .red entered).mayContinueOnRed = .yes ∧
     (pedestrianResponse .red entered).mayWaitAtCentreOnRed = .yes) ↔ entered = .yes := by
  cases entered <;> decide

theorem lane_no_simultaneous_permission_and_ban (l : LaneDisplay) (d : Fact) :
    ¬ ((laneResponse l d).1 = .yes ∧ (laneResponse l d).2 = .yes) := by
  cases l <;> cases d <;> decide

theorem rail_permission_iff (lamp : RailDisplay) :
    railPassage lamp = .yes ↔ lamp = .redExtinguished := by cases lamp <;> decide

example : installationRulesApply (.officer .gesture) = false ∧
    installationRulesApply (.officer .equipment) = false ∧
    installationRulesApply (.marking .warning) = true ∧
    installationRulesApply (.sign .tourism) = true ∧
    installationRulesApply (.light .lane) = true ∧
    installationCompliant .yes .yes .yes .yes .yes .yes = .yes ∧
    installationCompliant .yes .yes .yes .yes .yes .no = .no ∧
    changeDuties .update .yes .no = (.yes, .no, .no) ∧
    changeDuties .replace .yes .unknown = (.yes, .unknown, .unknown) := by decide

example : basicMeaning .red = .prohibit ∧ basicMeaning .green = .permit ∧
    basicMeaning .yellow = .warn ∧ railProtection .yes .no .no .no .no = .yes ∧
    railProtection .no .no .yes .yes .yes = .yes ∧
    crossingFacilityRequired .yes .no = .yes ∧ crossingFacilityRequired .no .yes = .yes ∧
    crossingFacilityProvided .no .yes .no = .yes ∧ crossingFacilityProvided .no .no .no = .no ∧
    audibleDeviceRequired .yes .yes = .yes ∧ audibleDeviceRequired .yes .unknown = .unknown := by decide

example : pedestrianResponse .red .no = ⟨.yes, .no, .no, .no⟩ ∧
    pedestrianResponse .red .yes = ⟨.no, .no, .yes, .yes⟩ ∧
    (pedestrianResponse .green .no).greenPassage = .yes ∧
    (pedestrianResponse .red .unknown).entryForbidden = .unknown ∧
    laneResponse .greenArrow .no = (.no, .no) ∧ laneResponse .greenArrow .yes = (.yes, .no) ∧
    laneResponse .redArrow .yes = (.no, .yes) ∧ laneResponse .redCross .no = (.no, .yes) ∧
    indicated .left = .leftTurn ∧ indicated .up = .straight ∧ indicated .right = .rightTurn ∧
    flashingYellowPrecautions .yes .no = .no ∧ flashingYellowPrecautions .yes .yes = .yes ∧
    railPassage .unknown = .unknown := by decide

open RoadTrafficPedestrian (railDuty Crossing crossingDuty)

/-- A red display is still binding when the pedestrian is already on
the crosswalk. The stage determines the options under Art. 39. -/
theorem red_crosswalk_pair (entered : Fact) :
    crossingDuty (⟨.yes, .yes, .no, .yes, .yes, .yes, .unknown⟩ : Crossing)
      .followCrosswalkLight = .yes ∧
    (pedestrianResponse .red entered).entryForbidden = entered.negate ∧
    (pedestrianResponse .red entered).mayContinueOnRed = entered := by
  cases entered <;> decide

/-- A signal installation is known to exist even if its display is unclear.
Here no staff member is present. None denotes a site with no traffic signal. -/
@[legal_model] def pedestrianRailDecision (display : Option RailDisplay) (confirmedNoTrain : Fact) :
    Fact × Fact :=
  match display with
  | some d => ((railDuty .yes .no .followSignalsOrStaff).both (railPassage d), .no)
  | none =>
      let fallback := railDuty .no .no .confirmNoTrainThenCrossPromptly
      (fallback.both confirmedNoTrain, fallback.both confirmedNoTrain)

theorem red_rail_blocks_fallback (confirmed : Fact) :
    pedestrianRailDecision (some .singleRed) confirmed = (.no, .no) ∧
    pedestrianRailDecision (some .alternatingRed) confirmed = (.no, .no) ∧
    pedestrianRailDecision none confirmed = (confirmed, confirmed) := by
  cases confirmed <;> decide

/-- A known extinguished red display is distinct from the absence of signals.
No staff instructions are present in this comparison. -/
example : pedestrianRailDecision (some .redExtinguished) .unknown = (.yes, .no) ∧
    pedestrianRailDecision (some .unknown) .yes = (.unknown, .no) ∧
    pedestrianRailDecision none .yes = (.yes, .yes) ∧
    railDuty .yes .no .followSignalsOrStaff = .yes ∧
    railDuty .yes .no .confirmNoTrainThenCrossPromptly = .no ∧
    railPassage .redExtinguished = .yes ∧ railPassage .alternatingRed = .no ∧
    railDuty .no .no .confirmNoTrainThenCrossPromptly = .yes := by decide

open Generated
@[legal_auxiliary "验证信号与指示条文定位路径可解析"] theorem indication_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_25 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_25 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_25 [3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_25 [4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_26 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_27 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_29 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_30 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_30 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_31 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_32 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_32 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_39 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_39 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_40 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_40 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_41 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_42 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_43 [1]).isSome = true := by decide

@[legal_source] def sourceLaw25 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 25, "0"⟩
  quotation := "全国实行统一的道路交通信号。\n交通信号包括交通信号灯、交通标志、交通标线和交通警察的指挥。\n交通信号灯、交通标志、交通标线的设置应当符合道路交通安全、畅通的要求和国家标准，并保持清晰、醒目、准确、完好。\n根据通行需要，应当及时增设、调换、更新道路交通信号。增设、调换、更新限制性的道路交通信号，应当提前向社会公告，广泛进行宣传。"

@[legal_source] def sourceLaw26 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 26, "1"⟩
  quotation := "交通信号灯由红灯、绿灯、黄灯组成。红灯表示禁止通行，绿灯表示准许通行，黄灯表示警示。"

@[legal_source] def sourceLaw27 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 27, "1"⟩
  quotation := "铁路与道路平面交叉的道口，应当设置警示灯、警示标志或者安全防护设施。无人看守的铁路道口，应当在距道口一定距离处设置警示标志。"

@[legal_source] def sourceReg29 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 29, "1"⟩
  quotation := "交通信号灯分为：机动车信号灯、非机动车信号灯、人行横道信号灯、车道信号灯、方向指示信号灯、闪光警告信号灯、道路与铁路平面交叉道口信号灯。"

@[legal_source] def sourceReg30 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 30, "1-2"⟩
  quotation := "交通标志分为：指示标志、警告标志、禁令标志、指路标志、旅游区标志、道路施工安全标志和辅助标志。道路交通标线分为：指示标线、警告标线、禁止标线。"

@[legal_source] def sourceReg31 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 31, "1"⟩
  quotation := "交通警察的指挥分为：手势信号和使用器具的交通指挥信号。"

@[legal_source] def sourceReg32 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 32, "1-2"⟩
  quotation := "道路交叉路口和行人横过道路较为集中的路段应当设置人行横道、过街天桥或者过街地下通道。在盲人通行较为集中的路段，人行横道信号灯应当设置声响提示装置。"

@[legal_source] def sourceReg39 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 39, "1"⟩
  quotation := "人行横道信号灯表示：(一)绿灯亮时，准许行人通过人行横道；(二)红灯亮时，禁止行人进入人行横道，但是已经进入人行横道的，可以继续通过或者在道路中心线处停留等候。"

@[legal_source] def sourceReg40 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 40, "1"⟩
  quotation := "车道信号灯表示：(一)绿色箭头灯亮时，准许本车道车辆按指示方向通行；(二)红色叉形灯或者箭头灯亮时，禁止本车道车辆通行。"

@[legal_source] def sourceReg41 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 41, "1"⟩
  quotation := "方向指示信号灯的箭头方向向左、向上、向右分别表示左转、直行、右转。"

@[legal_source] def sourceReg42 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 42, "1"⟩
  quotation := "闪光警告信号灯为持续闪烁的黄灯，提示车辆、行人通行时注意瞭望，确认安全后通过。"

@[legal_source] def sourceReg43 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 43, "1"⟩
  quotation := "道路与铁路平面交叉道口有两个红灯交替闪烁或者一个红灯亮时，表示禁止车辆、行人通行；红灯熄灭时，表示允许车辆、行人通行。"

@[legal_model] def law25ModelBinding :
    LegalModel ((Signal → Bool) × (Fact → Fact → Fact → Fact → Fact → Fact → Fact) ×
      (Change → Fact → Fact → Fact × Fact × Fact)) :=
  ⟨{ source := sourceLaw25
     methods := [.literal]
     conclusion := "道交法第25条规定交通信号组成、设置标准以及限制性信号变更前的公告与宣传义务。"
     scopeNote := "第25条第3款适用于信号灯、标志、标线等设施设置，不适用于交警现场指挥。"
     externalFacts := ["信号类型、设置合规事实、通行需要及是否属限制性交通信号。"] },
   (installationRulesApply, installationCompliant, changeDuties)⟩

@[legal_model] def changeScope : LegalModel (List Change) :=
  ⟨law25ModelBinding.reading, [.add, .replace, .update]⟩

@[legal_model] def changeMapping : LegalModel.EnumerationMapping changeScope :=
  { entries :=
      [("增设", [.add]),
       ("调换", [.replace]),
       ("更新", [.update])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law26ModelBinding : LegalModel (Colour → Meaning) :=
  ⟨{ source := sourceLaw26
     methods := [.literal]
     conclusion := "道交法第26条规定红、绿、黄灯的基本含义。"
     scopeNote := "仅表达三色基础含义，不替代具体信号灯种类的细则。"
     externalFacts := ["信号灯颜色。"] },
   basicMeaning⟩

@[legal_model] def colourScope : LegalModel (List Colour) :=
  ⟨law26ModelBinding.reading, [.red, .green, .yellow]⟩

@[legal_model] def colourMapping : LegalModel.EnumerationMapping colourScope :=
  { entries :=
      [("红灯", [.red]),
       ("绿灯", [.green]),
       ("黄灯", [.yellow])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def meaningScope : LegalModel (List Meaning) :=
  ⟨law26ModelBinding.reading, [.prohibit, .permit, .warn]⟩

@[legal_model] def meaningMapping : LegalModel.EnumerationMapping meaningScope :=
  { entries :=
      [("禁止通行", [.prohibit]),
       ("准许通行", [.permit]),
       ("警示", [.warn])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law27ModelBinding : LegalModel (Fact → Fact → Fact → Fact → Fact → Fact) :=
  ⟨{ source := sourceLaw27
     methods := [.literal]
     conclusion := "道交法第27条规定铁路平面交叉道口的防护设置与无人看守道口提前警示标志。"
     scopeNote := "未对“一定距离”引入具体米数假设。"
     externalFacts := ["道口警示灯、警示标志、安全防护设施、是否无人看守及提前警示标志。"] },
   railProtection⟩

@[legal_model] def reg29LightScope : LegalModel (List Light) :=
  ⟨{ source := sourceReg29
     methods := [.literal]
     conclusion := "实施条例第29条列举七类交通信号灯。"
     scopeNote := "严格按条文枚举。"
     externalFacts := ["交通信号灯种类。"] },
   [.motor, .nonMotor, .crosswalk, .lane, .direction, .flashingWarning, .levelCrossing]⟩

@[legal_model] def lightMapping : LegalModel.EnumerationMapping reg29LightScope :=
  { entries :=
      [("机动车信号灯", [.motor]),
       ("非机动车信号灯", [.nonMotor]),
       ("人行横道信号灯", [.crosswalk]),
       ("车道信号灯", [.lane]),
       ("方向指示信号灯", [.direction]),
       ("闪光警告信号灯", [.flashingWarning]),
       ("道路与铁路平面交叉道口信号灯", [.levelCrossing])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg30SignScope : LegalModel (List Sign) :=
  ⟨{ source := sourceReg30
     methods := [.literal]
     conclusion := "实施条例第30条第1款列举七类交通标志。"
     scopeNote := "严格按条文枚举。"
     externalFacts := ["交通标志种类。"] },
   [.instruction, .warning, .prohibition, .guide, .tourism, .constructionSafety, .supplementary]⟩

@[legal_model] def signMapping : LegalModel.EnumerationMapping reg30SignScope :=
  { entries :=
      [("指示标志", [.instruction]),
       ("警告标志", [.warning]),
       ("禁令标志", [.prohibition]),
       ("指路标志", [.guide]),
       ("旅游区标志", [.tourism]),
       ("道路施工安全标志", [.constructionSafety]),
       ("辅助标志", [.supplementary])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg30MarkingScope : LegalModel (List Marking) :=
  ⟨reg30SignScope.reading, [.instruction, .warning, .prohibition]⟩

@[legal_model] def markingMapping : LegalModel.EnumerationMapping reg30MarkingScope :=
  { entries :=
      [("指示标线", [.instruction]),
       ("警告标线", [.warning]),
       ("禁止标线", [.prohibition])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg31PoliceSignalScope : LegalModel (List PoliceSignal) :=
  ⟨{ source := sourceReg31
     methods := [.literal]
     conclusion := "实施条例第31条列举交通警察指挥的两类信号。"
     scopeNote := "严格按条文枚举。"
     externalFacts := ["交警指挥信号种类。"] },
   [.gesture, .equipment]⟩

@[legal_model] def policeSignalMapping : LegalModel.EnumerationMapping reg31PoliceSignalScope :=
  { entries :=
      [("手势信号", [.gesture]),
       ("使用器具的交通指挥信号", [.equipment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg32ModelBinding :
    LegalModel ((Fact → Fact → Fact) × (Fact → Fact → Fact → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg32
     methods := [.literal]
     conclusion := "实施条例第32条规定过街设施配置要求与盲人通行集中路段的声响提示装置。"
     scopeNote := "分别判定应设条件、已设形态及声响提示触发。"
     externalFacts := ["是否交叉路口或行人过街集中路段、设施形态及盲人通行与信号灯现状。"] },
   (crossingFacilityRequired, crossingFacilityProvided, audibleDeviceRequired)⟩

@[legal_model] def reg39ModelBinding : LegalModel (PedestrianLight → Fact → CrossingResponse) :=
  ⟨{ source := sourceReg39
     methods := [.literal]
     conclusion := "实施条例第39条规定人行横道信号灯绿灯通行、红灯禁入及已进入行人的继续通过或中心线等候选项。"
     scopeNote := "未知灯态保留三值边界。"
     externalFacts := ["人行横道信号灯状态及行人是否已进入人行横道。"] },
   pedestrianResponse⟩

@[legal_model] def pedestrianLightScope : LegalModel (List PedestrianLight) :=
  ⟨reg39ModelBinding.reading, [.red, .green]⟩

@[legal_model] def pedestrianLightMapping : LegalModel.EnumerationMapping pedestrianLightScope :=
  { entries :=
      [("红灯", [.red]),
       ("绿灯", [.green])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg40ModelBinding : LegalModel (LaneDisplay → Fact → Fact × Fact) :=
  ⟨{ source := sourceReg40
     methods := [.literal]
     conclusion := "实施条例第40条规定车道信号灯绿色箭头灯与红色叉形灯/箭头灯的通行效力。"
     scopeNote := "绿色箭头灯方向不匹配本身不构成红灯禁行。"
     externalFacts := ["车道信号灯显示及车辆方向是否匹配指示方向。"] },
   laneResponse⟩

@[legal_model] def laneDisplayScope : LegalModel (List LaneDisplay) :=
  ⟨reg40ModelBinding.reading, [.greenArrow, .redCross, .redArrow]⟩

@[legal_model] def laneDisplayMapping : LegalModel.EnumerationMapping laneDisplayScope :=
  { entries :=
      [("绿色箭头灯", [.greenArrow]),
       ("红色叉形灯", [.redCross]),
       ("箭头灯", [.redArrow])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg41ModelBinding : LegalModel (Arrow → Movement) :=
  ⟨{ source := sourceReg41
     methods := [.literal]
     conclusion := "实施条例第41条规定方向指示信号灯箭头方向与转向/直行的对应关系。"
     scopeNote := "仅表达箭头几何指向。"
     externalFacts := ["方向指示信号灯箭头方向。"] },
   indicated⟩

@[legal_model] def arrowScope : LegalModel (List Arrow) :=
  ⟨reg41ModelBinding.reading, [.left, .up, .right]⟩

@[legal_model] def arrowMapping : LegalModel.EnumerationMapping arrowScope :=
  { entries :=
      [("向左", [.left]),
       ("向上", [.up]),
       ("向右", [.right])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def movementScope : LegalModel (List Movement) :=
  ⟨reg41ModelBinding.reading, [.leftTurn, .straight, .rightTurn]⟩

@[legal_model] def movementMapping : LegalModel.EnumerationMapping movementScope :=
  { entries :=
      [("左转", [.leftTurn]),
       ("直行", [.straight]),
       ("右转", [.rightTurn])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg42ModelBinding : LegalModel (Fact → Fact → Fact) :=
  ⟨{ source := sourceReg42
     methods := [.literal]
     conclusion := "实施条例第42条规定闪光警告信号灯下注意瞭望并确认安全后通过的要求。"
     scopeNote := "适用于车辆与行人。"
     externalFacts := ["是否注意瞭望及是否在通过前确认安全。"] },
   flashingYellowPrecautions⟩

@[legal_model] def reg43ModelBinding :
    LegalModel ((RailDisplay → Fact) × (Option RailDisplay → Fact → Fact × Fact)) :=
  ⟨{ source := sourceReg43
     methods := [.literal]
     conclusion := "实施条例第43条规定道路与铁路平面交叉道口红灯闪烁/常亮禁行与红灯熄灭允许通行，并与道交法第65条联动判定行人通行。"
     scopeNote := "已知红灯熄灭不同于无信号设施。"
     externalFacts := ["铁路道口信号灯状态及无信号时是否确认无火车驶临。"] },
   (railPassage, pedestrianRailDecision)⟩

@[legal_model] def railDisplayScope : LegalModel (List RailDisplay) :=
  ⟨reg43ModelBinding.reading, [.alternatingRed, .singleRed, .redExtinguished]⟩

@[legal_model] def railDisplayMapping : LegalModel.EnumerationMapping railDisplayScope :=
  { entries :=
      [("两个红灯交替闪烁", [.alternatingRed]),
       ("一个红灯亮", [.singleRed]),
       ("红灯熄灭", [.redExtinguished])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficIndications
