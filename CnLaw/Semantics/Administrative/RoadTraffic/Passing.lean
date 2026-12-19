import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Law 45 and Regulations 47–50, 53. The actor is a motor vehicle.
Each rule reports its own trigger. Where first-mover rules overlap the
model does not select an order by the numbering of the provisions. -/
namespace CnLaw.Semantics.RoadTrafficPassing

open RoadTrafficBorrowing (Fact)

/-- A queued or slow vehicle ahead may itself be non-motorised.
Uncontrolled means no lights, signs, markings or police direction. -/
@[legal_model] structure Queue where
  stoppedInQueue : Fact
  slow : Fact
  aheadIsMotor : Fact
  lanesDecrease : Fact
  uncontrolledJunction : Fact
  junctionBlockedAhead : Fact

@[legal_auxiliary "跨道交法第45条与实施条例第53条的排队缓行通行义务分派标签"] inductive QueueDuty where
  | noBorrowToOvertake | noOppositeLane | noWeavingThroughWaiting | alternate
  | waitInOrderOutside | noEntry
  | queueInOrder | noWeavingOrPassingEitherSide | noWaitingOnCrosswalk | noWaitingOnGrid
  | oneFromEachLane

@[legal_model] def queueDuty (q : Queue) (d : QueueDuty) : Fact :=
  let congested := q.stoppedInQueue.either q.slow
  let motor := congested.both q.aheadIsMotor
  match d with
  | .noBorrowToOvertake | .noOppositeLane | .noWeavingThroughWaiting => congested
  | .alternate => congested.both (q.lanesDecrease.either q.uncontrolledJunction)
  | .waitInOrderOutside | .noEntry => q.junctionBlockedAhead
  | .queueInOrder | .noWeavingOrPassingEitherSide | .noWaitingOnCrosswalk | .noWaitingOnGrid =>
      motor
  | .oneFromEachLane => motor.both q.lanesDecrease

theorem zipper_implies_alternation (q : Queue)
    (h : queueDuty q .oneFromEachLane = .yes) : queueDuty q .alternate = .yes := by
  have both (x y : Fact) : x.both y = .yes ↔ x = .yes ∧ y = .yes := by
    cases x <;> cases y <;> decide
  simp only [queueDuty, both] at h ⊢
  exact ⟨h.1.1, by rw [h.2]; rfl⟩

@[legal_auxiliary "排队缓行示例场景常量"] private def waiting : Queue :=
  ⟨.yes,.no,.yes,.yes,.no,.yes⟩

example : queueDuty waiting .noBorrowToOvertake = .yes ∧
    queueDuty waiting .noOppositeLane = .yes ∧ queueDuty waiting .noWeavingThroughWaiting = .yes ∧
    queueDuty waiting .oneFromEachLane = .yes ∧ queueDuty waiting .alternate = .yes ∧
    queueDuty waiting .waitInOrderOutside = .yes ∧ queueDuty waiting .noEntry = .yes ∧
    queueDuty waiting .queueInOrder = .yes ∧ queueDuty waiting .noWeavingOrPassingEitherSide = .yes ∧
    queueDuty waiting .noWaitingOnCrosswalk = .yes ∧ queueDuty waiting .noWaitingOnGrid = .yes ∧
    queueDuty {waiting with aheadIsMotor := .no} .queueInOrder = .no ∧
    queueDuty {waiting with stoppedInQueue := .no} .alternate = .no ∧
    queueDuty {waiting with aheadIsMotor := .unknown} .oneFromEachLane = .unknown := by decide

example : let q := {waiting with stoppedInQueue := .no, slow := .yes, lanesDecrease := .no, uncontrolledJunction := .yes}
    queueDuty q .alternate = .yes ∧ queueDuty q .oneFromEachLane = .no := by decide

/-- Regulations 47, read with 57(1). The advance left indicator is
separate from alternating beams or sounding the horn. -/
@[legal_model] def overtakeSignalOK (leftIndicator changedBeams horn : Fact) : Fact :=
  leftIndicator.both (changedBeams.either horn)

@[legal_model] def leadMustSlowAndYieldRight (noCentreLine : Fact) (sameDirectionMotorLanes : Option Nat)
    (overtakeSignalReceived conditionsAllow : Fact) : Fact :=
  let one := match sameDirectionMotorLanes with
    | none => Fact.unknown
    | some n => if n = 1 then Fact.yes else .no
  (noCentreLine.either one).both (overtakeSignalReceived.both conditionsAllow)

/-- Assessed on a completed pass. Each timing fact describes its indicated stage. -/
@[legal_model] def passSequenceOK (adequateDistanceConfirmedBefore passedOnLeft necessaryGapBeforeReturn
    rightIndicatorBeforeReturn returnedToOriginal : Fact) : Fact :=
  adequateDistanceConfirmedBefore.both (passedOnLeft.both
    (necessaryGapBeforeReturn.both (rightIndicatorBeforeReturn.both returnedToOriginal)))

theorem no_horn_signal_iff (left beams : Fact) :
    overtakeSignalOK left beams .no = .yes ↔ left = .yes ∧ beams = .yes := by
  cases left <;> cases beams <;> decide

theorem one_lane_trigger (n : Nat) :
    leadMustSlowAndYieldRight .no (some n) .yes .yes = .yes ↔ n = 1 := by
  by_cases h : n = 1 <;> simp [leadMustSlowAndYieldRight, Fact.both, Fact.either, Fact.negate, h]

example : overtakeSignalOK .yes .no .yes = .yes ∧ overtakeSignalOK .no .yes .yes = .no ∧
    leadMustSlowAndYieldRight .no (some 1) .yes .yes = .yes ∧
    leadMustSlowAndYieldRight .no (some 2) .yes .yes = .no ∧
    leadMustSlowAndYieldRight .yes (some 2) .yes .yes = .yes ∧
    leadMustSlowAndYieldRight .no none .yes .yes = .unknown ∧
    leadMustSlowAndYieldRight .yes none .yes .no = .no ∧
    passSequenceOK .yes .yes .yes .yes .yes = .yes ∧
    passSequenceOK .yes .no .yes .yes .yes = .no ∧
    passSequenceOK .yes .yes .no .yes .yes = .no := by decide

/-- Regulations 48. A missing median OR a missing centre line suffices. -/
@[legal_model] def meetingScope (opposing noMedian noCentreLine : Fact) : Fact :=
  opposing.both (noMedian.either noCentreLine)

@[legal_model] def meetingPrecautions (slowed keptRight safeVehicleGap safePedestrianGap : Fact) : Fact :=
  slowed.both (keptRight.both (safeVehicleGap.both safePedestrianGap))

/-- Within scope on an obstructed section, yes means the obstructed side
goes first and no means the clear side goes first. -/
@[legal_model] def obstacleFirst (blockedEntered clearEntered : Fact) : Fact :=
  blockedEntered.both clearEntered.negate

/-- Within scope on a narrow slope, no gives priority to the descending side. -/
@[legal_model] def uphillFirst (downhillMidway uphillStarted : Fact) : Fact :=
  (downhillMidway.both uphillStarted.negate).negate

@[legal_model] structure Meeting where
  scope : Fact
  obstruction : Fact
  narrowSlope : Fact
  narrowMountainRoad : Fact
  blockedEntered : Fact
  clearEntered : Fact
  downhillMidway : Fact
  uphillStarted : Fact
  uphillAwayFromMountain : Fact

/-- For the specific orientation where the ascending side has the obstacle.
A pair of yes answers gives opposing priority claims for the same encounter. -/
@[legal_model] def ascendingBlockedClaims (m : Meeting) : Fact × Fact :=
  let claims := fun (blocked up away : Fact) =>
    m.scope.both ((m.obstruction.both blocked).either
      ((m.narrowSlope.both up).either (m.narrowMountainRoad.both away)))
  let b := obstacleFirst m.blockedEntered m.clearEntered
  let u := uphillFirst m.downhillMidway m.uphillStarted
  (claims b u m.uphillAwayFromMountain, claims b.negate u.negate m.uphillAwayFromMountain.negate)

theorem conflicting_priorities_before_entry (mountain away : Fact) :
    ascendingBlockedClaims ⟨.yes,.yes,.yes,mountain,.no,.no,.no,.no,away⟩ =
      (.yes, .yes) := by cases mountain <;> cases away <;> decide

/-- On the same narrow slope with the uphill side obstructed and no
mountainside preference, a tie of opposing claims is exactly a disagreement
between the two priority tests. Unknown evidence is not counted as a clash. -/
theorem slope_overlap_iff (blocked clear midway started : Fact) :
    ascendingBlockedClaims ⟨.yes,.yes,.yes,.no,blocked,clear,midway,started,.unknown⟩ =
      (.yes,.yes) ↔
      (obstacleFirst blocked clear = .yes ∧ uphillFirst midway started = .no) ∨
      (obstacleFirst blocked clear = .no ∧ uphillFirst midway started = .yes) := by
  unfold ascendingBlockedClaims
  dsimp only
  cases obstacleFirst blocked clear <;> cases uphillFirst midway started <;> decide

/-- Evaluate distance when switching to dipped beam. Strict reading of
150 米以外. Separate narrow road/bridge rule has no explicit night qualifier. -/
@[legal_model] def switchedInTime : Option Nat → Fact
  | none => .unknown
  | some mm => if 150000 < mm then .yes else .no

@[legal_model] def beamDuties (scope night narrowRoadOrBridge nonMotorOpponent : Fact) : Fact × Fact :=
  (scope.both night, scope.both (narrowRoadOrBridge.both nonMotorOpponent))

theorem switch_threshold_iff (mm : Nat) :
    switchedInTime (some mm) = .yes ↔ 150000 < mm := by
  by_cases h : 150000 < mm <;> simp [switchedInTime, h]

example : meetingScope .yes .no .yes = .yes ∧ meetingScope .yes .yes .no = .yes ∧
    meetingScope .yes .no .no = .no ∧ meetingScope .unknown .yes .yes = .unknown ∧
    meetingPrecautions .yes .yes .yes .yes = .yes ∧ meetingPrecautions .yes .yes .no .yes = .no ∧
    obstacleFirst .yes .no = .yes ∧ obstacleFirst .yes .yes = .no ∧
    uphillFirst .yes .no = .no ∧ uphillFirst .yes .yes = .yes ∧
    obstacleFirst .unknown .no = .unknown ∧ uphillFirst .unknown .no = .unknown ∧
    ascendingBlockedClaims ⟨.yes,.yes,.yes,.no,.yes,.no,.no,.yes,.unknown⟩ = (.yes,.no) ∧
    ascendingBlockedClaims ⟨.yes,.no,.no,.yes,.no,.no,.no,.no,.no⟩ = (.no,.yes) ∧
    ascendingBlockedClaims ⟨.no,.yes,.yes,.yes,.no,.no,.no,.no,.no⟩ = (.no,.no) ∧
    switchedInTime (some 149999) = .no ∧ switchedInTime (some 150000) = .no ∧
    switchedInTime (some 150001) = .yes ∧ switchedInTime none = .unknown ∧
    beamDuties .yes .yes .no .no = (.yes,.no) ∧ beamDuties .yes .no .yes .yes = (.no,.yes) := by decide

/-- One site feature at a time. Combine overlapping exclusions disjunctively. -/
@[legal_auxiliary "跨实施条例第49条掉头与第50条倒车禁止地点分类"] inductive Site where
  | railCrossing | crosswalk | bridge | sharpCurve | steepSlope | tunnel
  | otherDanger | junction | oneWay | ordinary | unknown
  deriving DecidableEq, Repr

@[legal_model] def uTurnExcluded : Site → Fact
  | .junction | .oneWay | .ordinary => .no
  | .unknown => .unknown
  | _ => .yes

@[legal_model] def reverseExcluded : Site → Fact
  | .crosswalk | .otherDanger | .ordinary => .no
  | .unknown => .unknown
  | _ => .yes

/-- Each sign fact includes markings and is positive when a prohibition exists.
Contrast an isolated disjunction in paragraph 2 with a reading that preserves
all paragraph 1 exclusions. Neither reading removes the non-interference duty. -/
@[legal_model] def uTurnBan (noUTurnSign noLeftSign dangerous : Fact) : Fact :=
  (noUTurnSign.either noLeftSign).either dangerous

@[legal_model] def literalUTurnPermission (noUTurnSign noLeftSign : Fact) : Fact :=
  noUTurnSign.negate.either noLeftSign.negate

@[legal_model] def harmonizedUTurnPermission (noUTurnSign noLeftSign dangerous : Fact) : Fact :=
  (uTurnBan noUTurnSign noLeftSign dangerous).negate

@[legal_model] def uTurnNoninterference (impedesOtherTraffic impedesPedestrians : Fact) : Fact :=
  (impedesOtherTraffic.either impedesPedestrians).negate

@[legal_model] def reversePrecautions (rearChecked safetyConfirmedFirst : Fact) : Fact :=
  rearChecked.both safetyConfirmedFirst

theorem isolated_or_overlap (u l : Fact) :
    (uTurnBan u l .no = .yes ∧ literalUTurnPermission u l = .yes) ↔
      (u = .yes ∧ l = .no) ∨ (u = .no ∧ l = .yes) := by
  cases u <;> cases l <;> decide

theorem reconciled_excludes_ban (u l d : Fact) :
    ¬ (uTurnBan u l d = .yes ∧ harmonizedUTurnPermission u l d = .yes) := by
  cases u <;> cases l <;> cases d <;> decide

example : uTurnBan .no .no (uTurnExcluded .bridge) = .yes ∧
    uTurnBan .no .yes .no = .yes ∧ harmonizedUTurnPermission .no .yes .no = .no ∧
    harmonizedUTurnPermission .no .no .no = .yes ∧
    harmonizedUTurnPermission .unknown .no .no = .unknown ∧
    uTurnNoninterference .no .yes = .no ∧ uTurnNoninterference .no .no = .yes ∧
    reverseExcluded .junction = .yes ∧ reverseExcluded .oneWay = .yes ∧
    reverseExcluded .crosswalk = .no ∧ uTurnExcluded .crosswalk = .yes ∧
    reverseExcluded .railCrossing = .yes ∧ reverseExcluded .unknown = .unknown ∧
    reversePrecautions .yes .yes = .yes ∧ reversePrecautions .yes .no = .no := by decide

open Generated
@[legal_auxiliary "验证排队超车会车掉头倒车条文定位路径可解析"] theorem passing_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_45 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_45 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_47 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1, 5]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_49 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_49 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_50 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_53 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_53 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_53 [3]).isSome = true := by decide

@[legal_source] def sourceLaw45 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 45, "1-2"⟩
  quotation := "机动车遇有前方车辆停车排队等候或者缓慢行驶时，不得借道超车或者占用对面车道，不得穿插等候的车辆。在车道减少的路段、路口，或者在没有交通信号灯、交通标志、交通标线或者交通警察指挥的交叉路口遇到停车排队等候或者缓慢行驶时，机动车应当依次交替通行。"

@[legal_source] def sourceReg47 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 47, "1"⟩
  quotation := "机动车超车时，应当提前开启左转向灯、变换使用远、近光灯或者鸣喇叭。在没有道路中心线或者同方向只有1条机动车道的道路上，前车遇后车发出超车信号时，在条件许可的情况下，应当降低速度、靠右让路。后车应当在确认有充足的安全距离后，从前车的左侧超越，在与被超车辆拉开必要的安全距离后，开启右转向灯，驶回原车道。"

@[legal_source] def sourceReg48 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 48, "1"⟩
  quotation := "在没有中心隔离设施或者没有中心线的道路上，机动车遇相对方向来车时应当遵守下列规定：(一)减速靠右行驶，并与其他车辆、行人保持必要的安全距离；(二)在有障碍的路段，无障碍的一方先行；但有障碍的一方已驶入障碍路段而无障碍的一方未驶入时，有障碍的一方先行；(三)在狭窄的坡路，上坡的一方先行；但下坡的一方已行至中途而上坡的一方未上坡时，下坡的一方先行；(四)在狭窄的山路，不靠山体的一方先行；(五)夜间会车应当在距相对方向来车150米以外改用近光灯，在窄路、窄桥与非机动车会车时应当使用近光灯。"

@[legal_source] def sourceReg49 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 49, "1-2"⟩
  quotation := "机动车在有禁止掉头或者禁止左转弯标志、标线的地点以及在铁路道口、人行横道、桥梁、急弯、陡坡、隧道或者容易发生危险的路段，不得掉头。机动车在没有禁止掉头或者没有禁止左转弯标志、标线的地点可以掉头，但不得妨碍正常行驶的其他车辆和行人的通行。"

@[legal_source] def sourceReg50 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 50, "1"⟩
  quotation := "机动车倒车时，应当察明车后情况，确认安全后倒车。不得在铁路道口、交叉路口、单行路、桥梁、急弯、陡坡或者隧道中倒车。"

@[legal_source] def sourceReg53 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 53, "1-3"⟩
  quotation := "机动车遇有前方交叉路口交通阻塞时，应当依次停在路口以外等候，不得进入路口。机动车在遇有前方机动车停车排队等候或者缓慢行驶时，应当依次排队，不得从前方车辆两侧穿插或者超越行驶，不得在人行横道、网状线区域内停车等候。机动车在车道减少的路口、路段，遇有前方机动车停车排队等候或者缓慢行驶的，应当每车道一辆依次交替驶入车道减少后的路口、路段。"

@[legal_model] def queuePassingBinding : LegalModel (Queue → QueueDuty → Fact) :=
  ⟨{ source := sourceLaw45
     methods := [.literal]
     conclusion := "道交法第45条与实施条例第53条规定停车排队缓行时禁借道超车穿插、路口阻塞禁入及车道减少每车道一辆交替通行。"
     scopeNote := "条例第53条第3款“每车道一辆”强于道交法第45条第2款一般交替通行，已证蕴含关系。"
     externalFacts := ["排队或缓行状态、前车是否机动车、车道减少、无控路口及前方路口阻塞。"] },
   queueDuty⟩

@[legal_model] def reg4748ModelBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (Fact → Option Nat → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Fact) × (Fact → Fact → Fact) × (Fact → Fact → Fact) ×
      (Meeting → Fact × Fact) × (Option Nat → Fact) × (Fact → Fact → Fact → Fact → Fact × Fact)) :=
  ⟨{ source := sourceReg48
     supporting :=
       [⟨sourceReg47, .relatedProvision, "超车信号、前车让路及左侧超越驶回顺序"⟩,
        ⟨sourceReg53, .relatedProvision, "排队缓行与车道减少细则"⟩]
     methods := [.literal]
     conclusion := "实施条例第47、48条规定超车信号与让路、会车五项规则（含障碍与窄坡先行权冲突对照及150米以外改近光灯）。"
     scopeNote := "上坡有障碍时障碍与窄坡两项先行权同时主张的冲突仅刻画触发，不按项号预设优先。"
     externalFacts := ["超车信号、车道数、会车前提、障碍与坡道进入状态、山体位置及会车距离毫米数。"] },
   (overtakeSignalOK, leadMustSlowAndYieldRight, passSequenceOK, meetingScope,
    meetingPrecautions, obstacleFirst, uphillFirst, ascendingBlockedClaims,
    switchedInTime, beamDuties)⟩

@[legal_model] def reg4950ModelBinding :
    LegalModel ((Site → Fact) × (Site → Fact) × (Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact) × (Fact → Fact → Fact → Fact) × (Fact → Fact → Fact) ×
      (Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg49
     supporting := [⟨sourceReg50, .relatedProvision, "倒车察明安全及七类禁止倒车地点"⟩]
     methods := [.literal]
     conclusion := "实施条例第49、50条规定禁止掉头与禁止倒车地点清单、第49条第2款字面析取与体系协调读法对照及倒车察明安全要求。"
     scopeNote := "仅对照字面析取与体系协调差异，两读法均保留不得妨碍他人通行义务。"
     externalFacts := ["地点特征、禁掉头与禁左转标志标线、妨碍通行及倒车察明安全事实。"] },
   (uTurnExcluded, reverseExcluded, uTurnBan, literalUTurnPermission,
    harmonizedUTurnPermission, uTurnNoninterference, reversePrecautions)⟩

end CnLaw.Semantics.RoadTrafficPassing
