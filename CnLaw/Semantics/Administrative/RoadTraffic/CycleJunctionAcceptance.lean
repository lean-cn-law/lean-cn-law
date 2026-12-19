import CnLaw.Semantics.Administrative.RoadTraffic.JunctionPairs
import CnLaw.Semantics.Administrative.RoadTraffic.JunctionReview
import CnLaw.Kernel.LegalModel.Attributes

/-! Regulations 68 and 69, non-motor vehicle observed on one approach.
Distinguish simultaneous textual triggers from permission to enter. -/
namespace CnLaw.Semantics.RoadTrafficCycleJunctionAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction (Movement ControlFacts Assessment assessWithOfficer noLightOrOfficerGate)
open RoadTrafficNonMotorJunction
open RoadTrafficJunctionPairs (Scene)

@[legal_auxiliary "三值逻辑合取引理"] private theorem yes (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "交警指挥优先门控引理"] private theorem applies (a b : Fact) :
    assessWithOfficer a b = .applies ↔ a = .yes ∧ b = .no := by
  cases a <;> cases b <;> decide

@[legal_model] def sharedCondition (f : JunctionFacts) : SharedDuty → Fact
  | .yieldToStraightVehicle => f.movement.isTurn.both f.straightVehicleEncountered
  | .yieldToPedestrian => f.movement.isTurn.both f.pedestrianEncountered
  | .doNotEnterCongestedJunction => f.junctionAheadCongested
  | .turnRightOfCentreWhenTurningLeft => f.movement.isLeft

theorem shared_scope (c : ControlFacts) (f : JunctionFacts) (d : SharedDuty) :
    (assess c f (.under68 d) = .applies ↔
      (c.lightsControl = .yes ∧ sharedCondition f d = .yes) ∧ c.officerDirectsHere = .no) ∧
    (assess c f (.inheritedBy69 d) = .applies ↔
      (noLightOrOfficerGate c = .yes ∧ sharedCondition f d = .yes) ∧ c.officerDirectsHere = .no) := by
  have h (a : Fact) : assessWithOfficer (a.both (sharedCondition f d)) c.officerDirectsHere = .applies ↔
      (a = .yes ∧ sharedCondition f d = .yes) ∧ c.officerDirectsHere = .no := by rw [applies, yes]
  cases d <;> exact ⟨h _, h _⟩

@[legal_auxiliary "有信号灯控制无交警指挥路口配置常量"] def lit : ControlFacts := ⟨.controls,.no,.absent,.no⟩
@[legal_auxiliary "无信号灯无交警无标志标线路口配置常量"] def plain : ControlFacts := ⟨.absent,.no,.absent,.no⟩

theorem stop_positions (f : JunctionFacts) :
    (assess lit f .stopInOrderOutsideStopLine = .applies ↔
      f.stopSignalForMovement = .yes ∧ f.position = .beforeStopLine) ∧
    (assess lit f .stopInOrderOutsideJunction = .applies ↔
      f.stopSignalForMovement = .yes ∧ f.position = .outsideJunctionWithoutStopLine) := by
  have h (a b : Fact) : assessWithOfficer (Fact.yes.both (a.both b)) .no = .applies ↔
      a = .yes ∧ b = .yes := by cases a <;> cases b <;> decide
  have p : f.position.needsStopOutsideLine = .yes ↔ f.position = .beforeStopLine := by
    cases f.position <;> decide
  have q : f.position.needsStopOutsideJunction = .yes ↔ f.position = .outsideJunctionWithoutStopLine := by
    cases f.position <;> decide
  rw [← p, ← q]
  exact ⟨h _ _, h _ _⟩

theorem right_branches (f : JunctionFacts) :
    (assess lit f .mayTurnRightWithinOwnLane = .applies ↔
      f.movement = .right ∧ f.sameDirectionLeadWaiting = .yes ∧ f.canTurnWithinOwnLane = .yes) ∧
    (assess lit f .waitInOrderWhenRightTurnCannotStayInLane = .applies ↔
      f.movement = .right ∧ f.sameDirectionLeadWaiting = .yes ∧ f.canTurnWithinOwnLane = .no) := by
  have h (m : Movement) (a b : Fact) :
      assessWithOfficer (Fact.yes.both ((m.isRight.both a).both b)) .no = .applies ↔
        m = .right ∧ a = .yes ∧ b = .yes := by cases m <;> cases a <;> cases b <;> decide
  have n : f.canTurnWithinOwnLane.negate = .yes ↔ f.canTurnWithinOwnLane = .no := by
    cases f.canTurnWithinOwnLane <;> decide
  rw [← n]
  exact ⟨h _ _ _, h _ _ _⟩

theorem uncontrolled69 (c : ControlFacts) (f : JunctionFacts)
    (gate : noLightOrOfficerGate c = .yes) (off : c.officerDirectsHere = .no) :
    (assess c f .yieldToPriorityPartyUnderSignControl = .applies ↔
      c.signsOrMarkingsControl = .yes ∧ f.priorityPartyUnderSignControl = .yes) ∧
    (assess c f .slowOrStopAndLookOutsideJunction = .applies ↔ c.signsOrMarkingsControl = .no) ∧
    (assess c f .yieldToVehicleFromRightRoad = .applies ↔
      c.signsOrMarkingsControl = .no ∧ f.vehicleApproachesFromRightRoad = .yes) ∧
    (assess c f .rightTurnYieldToOpposingLeft = .applies ↔
      f.movement = .right ∧ f.opposingVehicleTurnsLeft = .yes) := by
  have h (t : Fact) : assessWithOfficer ((noLightOrOfficerGate c).both t)
      c.officerDirectsHere = .applies ↔ t = .yes := by rw [applies, yes, gate, off]; simp
  have n : c.signsOrMarkingsControl.negate = .yes ↔ c.signsOrMarkingsControl = .no := by
    cases c.signsOrMarkingsControl <;> decide
  have m : f.movement.isRight = .yes ↔ f.movement = .right := by cases f.movement <;> decide
  rw [← n, ← m]
  exact ⟨(h _).trans (yes _ _), h _, (h _).trans (yes _ _), (h _).trans (yes _ _)⟩

/-- Compare "slow or (stop and look)" with "(slow or stop) and look"
outside the junction. Neither test resolves the independent right-side yield. -/
@[legal_model] def lookout69 (slow stop look : Fact) :=
  (slow.either (stop.both look), (slow.either stop).both look)

theorem lookout_difference (s t l : Fact) :
    lookout69 s t l = (.yes,.no) ↔ s = .yes ∧ l = .no := by
  cases s <;> cases t <;> cases l <;> decide

@[legal_auxiliary "非机动车右转测试场景构造函数"] def rightScene (stop ahead fits jam : Fact) : JunctionFacts :=
  ⟨.right,.no,.no,jam,stop,.beforeStopLine,ahead,fits,.no,.no,.no⟩

theorem same_rider (stop ahead fits jam : Fact) :
    let f := rightScene stop ahead fits jam
    (assessStopAndWithinLaneTurn lit f = .reviewConcurrentStopAndPermission ↔
      stop = .yes ∧ ahead = .yes ∧ fits = .yes) ∧
    (assess lit f (.under68 .doNotEnterCongestedJunction) = .applies ↔ jam = .yes) := by
  cases stop <;> cases ahead <;> cases fits <;> cases jam <;> decide

/-- Straight motor vehicle and a vehicle to its right. Set controls on
the motor, non-motor and remaining approaches independently. -/
@[legal_model] def pair (m n other : ControlFacts) (turn : Movement) : Scene :=
  { approach := .nonMotorOnMotorRight
    approachControls := .separate n other
    motor := {
      junction := ⟨m,.straight,.no,.no,.no,.no,.no,.no,.unknown,.no,.no,.no,.no,.unknown⟩
      guideLanePresent := .no
      position := .outsideJunctionWithoutStopLine
      positionAtYellowOnset := .unknown
      leadVehicleWaitingInSameLane := .no
      rightTurnDoesNotObstructReleasedTraffic := .unknown }
    nonMotor := { rightScene .no .no .unknown .no with movement := turn, position := .outsideJunctionWithoutStopLine }
    pedestrian := ⟨.no,.no,.no,.no,.no,.unknown⟩ }

@[legal_model] def unmarkedOrder (turn : Movement) :=
  (pair plain plain plain turn).assessReciprocalPassingOrder

theorem unresolved_iff (turn : Movement) :
    unmarkedOrder turn .unconfirmed = .orderUnresolved ↔ turn = .left ∨ turn = .right := by
  cases turn <;> decide

theorem strict_order_impossible (turn : Movement) (h : turn = .left ∨ turn = .right) :
    ¬ ∃ x y, (pair plain plain plain turn).satisfiesLiteralPassingOrder x y := by
  rcases h with rfl | rfl <;>
    exact RoadTrafficJunctionPairs.reciprocal_yield_excludes_literal_strict_order _ (by decide) (by decide)

theorem approach_controls :
    let f := rightScene .yes .yes .yes .no
    assessStopAndWithinLaneTurn { lit with officerDirectsHere := .yes } f = .reviewOfficerDirection ∧
    assessStopAndWithinLaneTurn lit { f with canTurnWithinOwnLane := .unknown } = .unknownFacts ∧
    assessStopAndWithinLaneTurn lit { f with position := .outsideJunctionWithoutStopLine } =
      .reviewConcurrentStopAndPermission ∧
    (pair lit plain plain .left).assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) = .triggerAbsent ∧
    (pair lit plain plain .left).assessNonMotor (.under68 .yieldToStraightVehicle) = .unknownFacts ∧
    (pair plain lit plain .left).assessNonMotor (.under68 .yieldToStraightVehicle) = .applies ∧
    (pair plain plain {plain with officerDirectsHere := .yes} .left).assessNonMotor
      (.inheritedBy69 .yieldToStraightVehicle) = .triggerAbsent ∧
    unmarkedOrder .straight .unconfirmed = .noReciprocalYield ∧
    unmarkedOrder .left .confirmedApplicable = .motorFirstUnderReply := by decide

@[legal_source] def sourceReg68 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 68, "1"⟩
  quotation := "非机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：(一)转弯的非机动车让直行的车辆、行人优先通行；(二)遇有前方路口交通阻塞时，不得进入路口；(三)向左转弯时，靠路口中心点的右侧转弯；(四)遇有停止信号时，应当依次停在路口停止线以外。没有停止线的，停在路口以外；(五)向右转弯遇有同方向前车正在等候放行信号时，在本车道内能够转弯的，可以通行；不能转弯的，依次等候。"

@[legal_source] def sourceReg69 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 69, "1"⟩
  quotation := "非机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第六十八条第(一)项、第(二)项和第(三)项的规定外，还应当遵守下列规定：(一)有交通标志、标线控制的，让优先通行的一方先行；(二)没有交通标志、标线控制的，在路口外慢行或者停车瞭望，让右方道路的来车先行；(三)相对方向行驶的右转弯的非机动车让左转弯的车辆先行。"

@[legal_model] def cycleJunctionAcceptanceBinding :
    LegalModel ((JunctionFacts → SharedDuty → Fact) × (Fact → Fact → Fact → Fact × Fact) ×
      (ControlFacts → ControlFacts → ControlFacts → Movement → Scene) ×
      (Movement → RoadTrafficJunctionPairs.ReplyApplicability → RoadTrafficJunctionPairs.ReciprocalPassingOrder)) :=
  ⟨{ source := sourceReg69
     supporting := [⟨sourceReg68, .relatedProvision, "有灯控路口非机动车五项通行规则"⟩]
     methods := [.literal]
     conclusion := "验收实施条例第68、69条非机动车交叉路口共享规则、慢行/停车瞭望句法歧义对照及无控路口右方来车与转弯让直行互让边界。"
     scopeNote := "同时触发停车信号与本车道右转许可时交由解释复核，不推定放行。"
     externalFacts := ["各进口控制设施状态、非机动车转向与位置、瞭望事实及互让答复适用状态。"] },
   (sharedCondition, lookout69, pair, unmarkedOrder)⟩

end CnLaw.Semantics.RoadTrafficCycleJunctionAcceptance
