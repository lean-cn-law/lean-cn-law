import CnLaw.Semantics.Administrative.RoadTraffic.Lanes
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 35–37, 39–41 and Regulation 44. Rule-specific triggers are
evaluated for the same road, direction and instant. -/
namespace CnLaw.Semantics.RoadTrafficLaneAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficLanes

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothY (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- Right-hand traffic is a direction convention. The spatial allocation
depends on the actual division taking account of road conditions and traffic
needs. Partial separation remains unresolved under the two-branch reading. -/
theorem role_space (u : User) :
    (keepRight u = .yes ↔ u = .motor ∨ u = .nonMotor) ∧
    (requiredSpace .yes u = match u with
      | .motor => .motorLane
      | .nonMotor => .nonMotorLane
      | .pedestrian => .sidewalk) ∧
    requiredSpace .no u = (if u = .motor then .middle else .sides) ∧
    requiredSpace .unknown u = .unresolved := by
  cases u <;> decide

/-- Entering the dedicated lane for travel, with current eligibility for
this particular vehicle and lane supplied externally. -/
@[legal_model] def entryBreach (dedicated eligible enters : Fact) :=
  (dedicatedEntryBan dedicated eligible).both enters

theorem dedicated_iff (d e a : Fact) :
    (dedicatedPermission d e = .yes ↔ d = .yes ∧ e = .yes) ∧
    (dedicatedEntryBan d e = .yes ↔ d = .yes ∧ e = .no) ∧
    (entryBreach d e a = .yes ↔ d = .yes ∧ e = .no ∧ a = .yes) := by
  cases d <;> cases e <;> cases a <;> decide

/-- The open-ended part requires a separate classification. Merely
proposing a different measure does not establish that it is comparable. -/
@[legal_auxiliary "道交法第39条列举与兜底管理措施封装输入类型"] inductive Management where
  | listed (measure : Measure)
  | comparable (established : Fact)

@[legal_model] def management39 (u : User) (measure : Management) (authority road flow : Fact) :=
  match measure with
  | .listed m => mayManage authority (road.both flow) u m
  | .comparable f => (authority.both (road.both flow)).both f

theorem management_iff (u : User) (m : Measure) (a r f x : Fact) :
    (management39 u (.listed m) a r f = .yes ↔ a = .yes ∧ r = .yes ∧ f = .yes) ∧
    (management39 u (.comparable x) a r f = .yes ↔
      a = .yes ∧ r = .yes ∧ f = .yes ∧ x = .yes) := by
  simp only [management39, mayManage, bothY, and_assoc, and_self]

/-- Advance publication to society for the department's proposed action.
Compare exact instants on one clock. Missing times mean missing evidence.
An established omission is supplied directly to noticeFailure. -/
@[legal_model] def noticeFailure (authority event need direct publicBefore : Fact) :=
  (authority.both (advancePublicNotice event need direct)).both publicBefore.negate

@[legal_model] def noticeBreach (authority event need direct : Fact) (notice action : Option Nat) :=
  noticeFailure authority event need direct (match notice, action with
    | some n, some a => if n < a then .yes else .no
    | _, _ => .unknown)

theorem notice_failure_iff (a e n d p : Fact) :
    noticeFailure a e n d p = .yes ↔
      a = .yes ∧ ((e = .yes ∧ n = .yes) ∨ d = .yes) ∧ p = .no := by
  have neg (x : Fact) : x.negate = .yes ↔ x = .no := by cases x <;> decide
  simp only [noticeFailure, bothY, notice_iff, neg, and_assoc]

theorem notice_order (a e n d : Fact) (t u : Nat) :
    noticeBreach a e n d (some t) (some u) = .yes ↔
      a = .yes ∧ ((e = .yes ∧ n = .yes) ∨ d = .yes) ∧ u ≤ t := by
  unfold noticeBreach
  rw [notice_failure_iff]
  split <;> simp_all <;> omega

/-- Law 40. Serious safety impact is required even for an enumerated event.
Comparable events must independently fall within the open-ended class. -/
@[legal_auxiliary "道交法第40条交通管制列举与兜底事由封装输入类型"] inductive Cause where
  | naturalDisaster | badWeather | majorTrafficAccident | other (comparable : Fact)

@[legal_model] def control40 (cause : Cause) (authority serious otherMeasuresInadequate : Fact) :=
  let covered := match cause with | .other c => c | _ => Fact.yes
  mayControl authority (covered.both serious) otherMeasuresInadequate

theorem control_iff (c : Cause) (a s i : Fact) :
    control40 c a s i = .yes ↔
      a = .yes ∧ (match c with | .other x => x = .yes | _ => True) ∧
      s = .yes ∧ i = .yes := by
  cases c <;> simp [control40, control_power_iff, bothY, and_assoc]

theorem assignment_iff (c r : Fact) :
    assignedOtherPassageRules c r = .yes ↔ c = .yes ∧ r = .yes := bothY c r

theorem authority_controls :
    management39 .pedestrian (.listed .directFlow) .yes .yes .yes = .yes ∧
    management39 .motor (.comparable .unknown) .yes .yes .yes = .unknown ∧
    management39 .nonMotor (.listed .restrict) .yes .no .yes = .no ∧
    noticeBreach .yes .yes .yes .no (some 1) (some 2) = .no ∧
    noticeBreach .yes .no .no .yes (some 2) (some 2) = .yes ∧
    noticeBreach .yes .yes .yes .no (some 3) (some 2) = .yes ∧
    noticeBreach .yes .no .no .yes none (some 2) = .unknown ∧
    noticeFailure .yes .yes .yes .no .no = .yes ∧
    control40 .naturalDisaster .yes .yes .yes = .yes ∧
    control40 .badWeather .yes .no .yes = .no ∧
    control40 .majorTrafficAccident .yes .yes .unknown = .unknown ∧
    assignedOtherPassageRules .unknown .yes = .unknown := by decide

/-- Regulation 44. All first-paragraph rules are read within the opening
multi-lane condition. Speed standards and sign applicability are inputs. -/
theorem lane_triggers (f : Driving) (r : LaneRule) :
    applies f r = .yes ↔
      (∃ n, f.sameDirectionMotorLanes = some n ∧ 2 ≤ n) ∧
      match r with
      | .fastOnLeft | .slowOnRight => True
      | .followFastSpeed => f.inFast = .yes
      | .useSlowLane => f.belowRequiredFastSpeed = .yes
      | .motorcycleRightmost => f.motorcycle = .yes
      | .followPostedSpeed => f.postedSpeed = .yes
      | .mayBorrowFast => f.inSlow = .yes ∧ f.overtakingPreceding = .yes
      | .mustNotDisrupt => f.changingLane = .yes := by
  have gate (x : Option Nat) : multipleLanes x = .yes ↔ ∃ n, x = some n ∧ 2 ≤ n := by
    cases x <;> simp [multipleLanes]
  cases r <;> simp [applies, bothY, gate]

theorem disturbance_iff (f : Driving) (affected : Fact) :
    disruptsInViolation f affected = .yes ↔
      (∃ n, f.sameDirectionMotorLanes = some n ∧ 2 ≤ n) ∧
      f.changingLane = .yes ∧ affected = .yes := by
  simp [disruptsInViolation, bothY, lane_triggers, and_assoc]

/-- Slow-lane motor vehicle overtaking the preceding vehicle. The target
fast lane is also tested under Law 37. A shared designation is hypothetical.
This is a pair of triggers, not a priority decision or proof of entry. -/
@[legal_model] def borrowConflict (count : Option Nat) (dedicated eligible : Fact) : Fact :=
  let f : Driving := ⟨count,.no,.no,.no,.no,.yes,.yes,.yes⟩
  (applies f .mayBorrowFast).both (dedicatedEntryBan dedicated eligible)

theorem borrowing_overlap_iff (n : Nat) (d e : Fact) :
    borrowConflict (some n) d e = .yes ↔ 2 ≤ n ∧ d = .yes ∧ e = .no := by
  simp [borrowConflict, bothY, lane_triggers, (dedicated_iff d e .yes).2.1]

theorem lane_controls :
    borrowConflict (some 1) .yes .no = .no ∧ borrowConflict (some 2) .yes .no = .yes ∧
    borrowConflict (some 3) .yes .no = .yes ∧ borrowConflict none .yes .no = .unknown ∧
    borrowConflict (some 2) .yes .unknown = .unknown ∧
    borrowConflict (some 2) .yes .yes = .no ∧ entryBreach .yes .no .no = .no ∧
    entryBreach .yes .unknown .yes = .unknown := by decide

@[legal_source] def sourceLaw37 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 37, "1"⟩
  quotation := "道路划设专用车道的，在专用车道内，只准许规定的车辆通行，其他车辆不得进入专用车道内行驶。"

@[legal_source] def sourceLaw39 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 39, "1"⟩
  quotation := "公安机关交通管理部门根据道路和交通流量的具体情况，可以对机动车、非机动车、行人采取疏导、限制通行、禁止通行等措施。遇有大型群众性活动、大范围施工等情况，需要采取限制交通的措施，或者作出与公众的道路交通活动直接有关的决定，应当提前向社会公告。"

@[legal_source] def sourceLaw40 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 40, "1"⟩
  quotation := "遇有自然灾害、恶劣气象条件或者重大交通事故等严重影响交通安全的情形，采取其他措施难以保证交通安全时，公安机关交通管理部门可以实行交通管制。"

@[legal_source] def sourceReg44 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 44, "1-2"⟩
  quotation := "在道路同方向划有2条以上机动车道的，左侧为快速车道，右侧为慢速车道。在快速车道行驶的机动车应当按照快速车道规定的速度行驶，未达到快速车道规定的行驶速度的，应当在慢速车道行驶。摩托车应当在最右侧车道行驶。有交通标志标明行驶速度的，按照标明的行驶速度行驶。慢速车道内的机动车超越前车时，可以借用快速车道行驶。在道路同方向划有2条以上机动车道的，变更车道的机动车不得影响相关车道内行驶的机动车的正常行驶。"

@[legal_model] def laneAcceptanceLawBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (User → Management → Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact → Option Nat → Option Nat → Fact) ×
      (Cause → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw39
     supporting :=
       [⟨sourceLaw37, .relatedProvision, "专用车道违规驶入判定"⟩,
        ⟨sourceLaw40, .relatedProvision, "交通管制法定事由与严重影响前提"⟩]
     methods := [.literal]
     conclusion := "复核道交法第37、39、40条的专用车道违背、列举及兜底管理措施、提前公告时序与交通管制事由。"
     scopeNote := "兜底管理措施与其他管制事由均要求单独成立可比性事实。"
     externalFacts := ["专用车道资格与驶入、管理措施类别、公告与实施时点、管制事由及严重影响事实。"] },
   (entryBreach, management39, noticeFailure, noticeBreach, control40)⟩

@[legal_model] def borrowConflictBinding : LegalModel (Option Nat → Fact → Fact → Fact) :=
  ⟨{ source := sourceReg44
     methods := [.literal]
     conclusion := "复核实施条例第44条借用快速车道超车与道交法第37条专用车道禁入的假设性规则重叠触发。"
     scopeNote := "仅报告两项触发是否同时为真，不作优先级裁决。"
     externalFacts := ["同方向机动车道数、目标快速车道是否划设专用车道及当前车辆准入资格。"] },
   borrowConflict⟩

end CnLaw.Semantics.RoadTrafficLaneAcceptance
