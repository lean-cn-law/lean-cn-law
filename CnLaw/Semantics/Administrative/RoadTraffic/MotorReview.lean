import CnLaw.Semantics.Administrative.RoadTraffic.Passing
import CnLaw.Semantics.Administrative.RoadTraffic.Loads
import CnLaw.Semantics.Administrative.RoadTraffic.Towing
import CnLaw.Semantics.Administrative.RoadTraffic.Stops
import CnLaw.Semantics.Administrative.RoadTraffic.Special
import CnLaw.Kernel.LegalModel.Attributes

/-! Regulations 48, 55–57, 61–63 and 66. Compare individual grounds
without deriving a general permission from a successful check. -/
namespace CnLaw.Semantics.RoadTrafficMotorReview

open RoadTrafficBorrowing (Fact)
open RoadTrafficPassing RoadTrafficLoads RoadTrafficTowing
open RoadTrafficWarnings RoadTrafficStops RoadTrafficSpecial

@[legal_auxiliary "三值逻辑合取引理"] private theorem andYes (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem orYes (a b : Fact) :
    a.either b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

/-- Item 48(2) identifies the blocked side, independently of the slope.
The output is always (uphill first, downhill first), including when the
obstacle is on the descending side. The two entry facts are relative to
the obstruction, not necessarily the start of the slope. -/
@[legal_model] def slopeClaims (m : Meeting) (upBlocked : Fact) : Fact × Fact :=
  let b := obstacleFirst m.blockedEntered m.clearEntered
  let up := match upBlocked with
    | .yes => b
    | .no => b.negate
    | .unknown => .unknown
  let u := uphillFirst m.downhillMidway m.uphillStarted
  let claim := fun (o s a : Fact) => m.scope.both ((m.obstruction.both o).either
      ((m.narrowSlope.both s).either (m.narrowMountainRoad.both a)))
  (claim up u m.uphillAwayFromMountain, claim up.negate u.negate m.uphillAwayFromMountain.negate)

theorem ascending_preserved (m : Meeting) :
    slopeClaims m .yes = ascendingBlockedClaims m := rfl

theorem descending_overlap_iff (blocked clear midway started : Fact) :
    slopeClaims ⟨.yes,.yes,.yes,.no,blocked,clear,midway,started,.unknown⟩ .no =
      (.yes,.yes) ↔
      (obstacleFirst blocked clear = .yes ∧ uphillFirst midway started = .yes) ∨
      (obstacleFirst blocked clear = .no ∧ uphillFirst midway started = .no) := by
  unfold slopeClaims
  dsimp only
  cases obstacleFirst blocked clear <;> cases uphillFirst midway started <;> decide

theorem slope_controls :
    let m : Meeting := ⟨meetingScope .yes .no .yes,.yes,.yes,.no,.no,.no,.no,.no,.unknown⟩
    slopeClaims m .yes = (.yes,.yes) ∧ slopeClaims m .no = (.yes,.no) ∧
    slopeClaims m .unknown = (.yes,.unknown) ∧
    slopeClaims { m with blockedEntered := .yes } .no = (.yes,.yes) ∧
    slopeClaims { m with blockedEntered := .yes, downhillMidway := .yes } .no = (.no,.yes) ∧
    slopeClaims { m with scope := meetingScope .yes .no .no } .yes = (.no,.no) := by decide

/-- Items 55(2), 56(1,3) and 61(1). A disabled truck on a rigid link,
with equal vehicle widths and both hazard lights on. Only its occupants
and whether it is still pulling a trailer vary. -/
@[legal_model] def disabledTow (others trailer : Fact) : Tow :=
  ⟨others, trailer, some 2200, some 2200, .rigid, none, .no, .yes, .yes⟩

theorem worker_during_recovery (urban safe : Fact) (n : Nat)
    (h : truckWorkerPermission urban safe n = .yes) :
    towConditions (disabledTow (if 0 < n then .yes else .no) .no) = .no := by
  have pos : 0 < n := ((worker_permission_iff urban safe n).mp h).2.2.1
  simp only [pos, ite_true]
  decide

/-- Independent checks: the truck's trailer and the tow of the truck itself.
Both capacities in grams, one trailer with compliant equipment. -/
@[legal_model] def disabledTrailer (capacityG trailerG : Nat) : Fact × Fact :=
  (trailerConditions .truck ⟨some 1,.yes,.no,none,.no,some trailerG,some capacityG⟩,
   towConditions (disabledTow .no .yes))

theorem trailer_during_recovery (c t : Nat) :
    disabledTrailer c t = (.yes,.no) ↔ t ≤ c := by
  change (Fact.yes.both (if t ≤ c then Fact.yes else .no), Fact.no) = (.yes,.no) ↔ t ≤ c
  split <;> simp_all [Fact.both]

theorem recovery_controls :
    truckWorkerPermission .yes .yes 1 = .yes ∧
    towConditions (disabledTow .yes .no) = .no ∧
    disabledTrailer 800000 800000 = (.yes,.no) ∧
    disabledTrailer 800000 800001 = (.no,.no) ∧
    towConditions (disabledTow .no .no) = .yes := by decide

/-- Regulation 57. Each direction input states that the corresponding
indicator was activated in advance, without assuming a minimum interval. -/
@[legal_model] def indicated (action : Manoeuvre) (leftBefore rightBefore : Fact) : Fact :=
  match advanceIndicator action with
  | .left => leftBefore
  | .right => rightBefore

theorem indicator_side (action : Manoeuvre) (l r : Fact) :
    indicated action l r =
      if action ∈ [.turnLeft,.changeLeft,.prepareOvertake,.leaveParking,.uTurn]
      then l else r := by
  cases action <;> rfl

/-- Times are exact ordered observations for this manoeuvre, not rounded
timestamps. An unobserved activation is not evidence of non-use. -/
@[legal_model] def priorActivation (onset action : Option Nat) : Fact :=
  match onset, action with
  | some t, some a => if t < a then .yes else .no
  | _, _ => .unknown

theorem timing_iff (m : Manoeuvre) (l r a : Nat) :
    indicated m (priorActivation (some l) (some a)) (priorActivation (some r) (some a)) =
      .yes ↔ (if advanceIndicator m = .left then l else r) < a := by
  unfold indicated
  cases advanceIndicator m <;> simp [priorActivation] <;> split <;> simp_all

theorem timing_controls :
    priorActivation (some 9) (some 10) = .yes ∧ priorActivation (some 10) (some 10) = .no ∧
    priorActivation (some 11) (some 10) = .no ∧ priorActivation none (some 10) = .unknown ∧
    priorActivation (some 9) none = .unknown := by decide

theorem overtake_and_return (leftBefore beams horn rightBefore : Fact) :
    (overtakeSignalOK (indicated .prepareOvertake leftBefore .no) beams horn = .yes ∧
      passSequenceOK .yes .yes .yes (indicated .returnAfterOvertake .no rightBefore) .yes = .yes)
      ↔ leftBefore = .yes ∧ (beams = .yes ∨ horn = .yes) ∧ rightBefore = .yes := by
  simp [overtakeSignalOK, passSequenceOK, indicated, advanceIndicator, andYes, orYes, and_assoc]

/-- Articles 57, 62 and 63 concern distinct phases. An opening while
moving is tested as both driving with a door open and premature opening
during a roadside stop. No inference from merely being unsteady to driving. -/
@[legal_model] def roadsideDoor (driving fullyStopped opens : Fact) : Fact × Fact :=
  ((driving.both opens).both (drivingBan .no .no .openDoorOrCompartment),
   stopConductBreach ⟨fullyStopped,opens,.no,.yes,.yes,.no,.no,.unknown,.no,.no,.no⟩)

theorem roadside_overlap (driving fullyStopped opens : Fact) :
    roadsideDoor driving fullyStopped opens = (.yes,.yes) ↔
      driving = .yes ∧ fullyStopped = .no ∧ opens = .yes := by
  cases driving <;> cases fullyStopped <;> cases opens <;> decide

theorem roadside_controls :
    indicated .roadsideStop .no .yes = .yes ∧
    roadsideDoor .yes .no .yes = (.yes,.yes) ∧
    roadsideDoor .no .no .yes = (.no,.yes) ∧
    roadsideDoor .no .yes .yes = (.no,.no) ∧
    indicated .leaveParking .unknown .yes = .unknown := by decide

/-- Regulation 62(7). Compare the four-hour limit at the end of the
second drive under a hypothetical short-break aggregation convention.
This is not the first-stop definition of GA/T 2372-2026 §3.1. -/
@[legal_model] def resumedLimit (before rest after : Nat) : Fact :=
  drivingOverLimit (some (if rest < 1200 then before + after else after))

/-- Only the duration test for either single spell. Zero means no stop.
The prior insufficient-rest check remains separate, as do passenger
transport rules and possible evidence of actual fatigue. -/
@[legal_model] def separateSpells (before rest after : Nat) : Fact :=
  if rest = 0 then drivingOverLimit (some (before + after))
  else (drivingOverLimit (some before)).either (drivingOverLimit (some after))

theorem short_break_difference (a r b : Nat) :
    (resumedLimit a r b = .yes ∧ separateSpells a r b = .no) ↔
    0 < r ∧ r < 1200 ∧ a ≤ 14400 ∧ b ≤ 14400 ∧ 14400 < a + b := by
  have notOver (n : Nat) : drivingOverLimit (some n) = .no ↔ n ≤ 14400 := by
    by_cases h : n ≤ 14400 <;> simp [drivingOverLimit, atMostKnown, h, Fact.negate]
  have neither (x y : Fact) : x.either y = .no ↔ x = .no ∧ y = .no := by
    cases x <;> cases y <;> decide
  unfold resumedLimit separateSpells
  split <;> split <;> simp only [driving_limit_iff, notOver, neither] <;> omega

theorem break_controls :
    separateSpells 14400 0 1 = .yes ∧ separateSpells 14400 1199 1 = .no ∧
    resumedLimit 14400 1199 1 = .yes ∧ resumedLimit 14400 1200 1 = .no ∧
    resumedLimit 14400 1201 1 = .no ∧ separateSpells 14401 1200 1 = .yes ∧
    restBreach (some 14401) (some 1200) = .no := by decide

/-- A siren restriction under 66 neither removes Law 53 yielding nor
decides the ordinary horn ban in 62(8). -/
theorem siren_yield (s : EmergencyRun) (h : regSirenBan s = .yes) :
    othersMustYield s = .yes ∧ intermittentPermission s = .no := by
  exact ⟨((andYes _ _).mp ((andYes _ _).mp h).1).1, intermittent_excludes_ban s h⟩

theorem device_controls :
    let s : EmergencyRun := ⟨.ambulance,.yes,.yes,.yes,.no,.yes,.yes,.no,.no⟩
    regSirenBan s = .yes ∧ hornBan .no .no .yes = .no ∧
    intermittentPermission { s with night := .no } = .yes ∧ hornBan .yes .no .yes = .yes ∧
    regSirenBan { s with night := .no, convoy := .yes, aheadUsedSiren := .yes } = .yes := by decide

open Generated
@[legal_auxiliary "验证机动车复核章节父款定位路径可解析"] theorem paragraph_citations :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_48 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_55 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_56 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_57 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_62 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_63 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_66 [1]).isSome = true := by decide

@[legal_source] def sourceReg48 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 48, "1"⟩
  quotation := "在没有中心隔离设施或者没有中心线的道路上，机动车遇相对方向来车时应当遵守下列规定：(一)减速靠右行驶，并与其他车辆、行人保持必要的安全距离；(二)在有障碍的路段，无障碍的一方先行；但有障碍的一方已驶入障碍路段而无障碍的一方未驶入时，有障碍的一方先行；(三)在狭窄的坡路，上坡的一方先行；但下坡的一方已行至中途而上坡的一方未上坡时，下坡的一方先行；(四)在狭窄的山路，不靠山体的一方先行；(五)夜间会车应当在距相对方向来车150米以外改用近光灯，在窄路、窄桥与非机动车会车时应当使用近光灯。"

@[legal_source] def sourceReg56 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 56, "1-2"⟩
  quotation := "机动车牵引挂车应当符合下列规定：(一)载货汽车、半挂牵引车、拖拉机只允许牵引1辆挂车。挂车的灯光信号、制动、连接、安全防护等装置应当符合国家标准；(二)小型载客汽车只允许牵引旅居挂车或者总质量700千克以下的挂车。挂车不得载人；(三)载货汽车所牵引挂车的载质量不得超过载货汽车本身的载质量。大型、中型载客汽车，低速载货汽车，三轮汽车以及其他机动车不得牵引挂车。"

@[legal_source] def sourceReg57 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 57, "1"⟩
  quotation := "机动车应当按照下列规定使用转向灯：(一)向左转弯、向左变更车道、准备超车、驶离停车地点或者掉头时，应当提前开启左转向灯；(二)向右转弯、向右变更车道、超车完毕驶回原车道、靠路边停车时，应当提前开启右转向灯。"

@[legal_source] def sourceReg61 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 61, "1-3"⟩
  quotation := "牵引故障机动车应当遵守下列规定：(一)被牵引的机动车除驾驶人外不得载人，不得拖带挂车；(二)被牵引的机动车宽度不得大于牵引机动车的宽度；(三)使用软连接牵引装置时，牵引车与被牵引车之间的距离应当大于4米小于10米；(四)对制动失效的被牵引车，应当使用硬连接牵引装置牵引；(五)牵引车和被牵引车均应当开启危险报警闪光灯。汽车吊车和轮式专用机械车不得牵引车辆。摩托车不得牵引车辆或者被其他车辆牵引。转向或者照明、信号装置失效的故障机动车，应当使用专用清障车拖曳。"

@[legal_source] def sourceReg62 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 62, "1"⟩
  quotation := "驾驶机动车不得有下列行为：(一)在车门、车厢没有关好时行车；(二)在机动车驾驶室的前后窗范围内悬挂、放置妨碍驾驶人视线的物品；(三)拨打接听手持电话、观看电视等妨碍安全驾驶的行为；(四)下陡坡时熄火或者空挡滑行；(五)向道路上抛撒物品；(六)驾驶摩托车手离车把或者在车把上悬挂物品；(七)连续驾驶机动车超过4小时未停车休息或者停车休息时间少于20分钟；(八)在禁止鸣喇叭的区域或者路段鸣喇叭。"

@[legal_source] def sourceReg63 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 63, "1"⟩
  quotation := "机动车在道路上临时停车，应当遵守下列规定：(一)在设有禁停标志、标线的路段，在机动车道与非机动车道、人行道之间设有隔离设施的路段以及人行横道、施工地段，不得停车；(二)交叉路口、铁路道口、急弯路、宽度不足4米的窄路、桥梁、陡坡、隧道以及距离上述地点50米以内的路段，不得停车；(三)公共汽车站、急救站、加油站、消防栓或者消防队(站)门前以及距离上述地点30米以内的路段，除使用上述设施的以外，不得停车；(四)车辆停稳前不得开车门和上下人员，开关车门不得妨碍其他车辆和行人通行；(五)路边停车应当紧靠道路右侧，机动车驾驶人不得离车，上下人员或者装卸物品后，立即驶离；(六)城市公共汽车不得在站点以外的路段停车上下乘客。"

@[legal_model] def motorReviewBinding :
    LegalModel ((Meeting → Fact → Fact × Fact) × (Fact → Fact → Tow) ×
      (Nat → Nat → Fact × Fact) × (Manoeuvre → Fact → Fact → Fact) ×
      (Option Nat → Option Nat → Fact) × (Fact → Fact → Fact → Fact × Fact) ×
      (Nat → Nat → Nat → Fact) × (Nat → Nat → Nat → Fact)) :=
  ⟨{ source := sourceReg62
     supporting :=
       [⟨sourceReg48, .relatedProvision, "狭窄坡路上下坡障碍侧会车先行权对照"⟩,
        ⟨sourceReg56, .relatedProvision, "牵引挂车条件与被牵引故障车禁拖挂车对照"⟩,
        ⟨sourceReg57, .relatedProvision, "转向灯提前开启时序"⟩,
        ⟨sourceReg61, .relatedProvision, "被牵引故障车不得载人及不得拖挂车"⟩,
        ⟨sourceReg63, .relatedProvision, "未停稳开车门与车门未关好行车并行"⟩]
     methods := [.literal]
     conclusion := "复核窄坡障碍会车、故障拖曳与临时作业人员/挂车冲突、转向灯提前开启时序、未停稳开车门并行及4小时连续驾驶短休累加对照。"
     scopeNote := "短休累加模型仅作对照边界，不替代 GA/T 2372-2026 §3.1 首次停车口径。"
     externalFacts := ["会车障碍侧、故障拖曳人员与挂车、开启转向灯时点、行车开门及两段驾驶/休息秒数。"] },
   (slopeClaims, disabledTow, disabledTrailer, indicated, priorActivation, roadsideDoor,
    resumedLimit, separateSpells)⟩

end CnLaw.Semantics.RoadTrafficMotorReview
