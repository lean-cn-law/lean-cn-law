import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-
# 《中华人民共和国海上交通安全法》遇险人员拒绝救助与强制措施对象（第66、72、74、75、76、77条）

2021年4月29日修订，2021年9月1日起施行；全国骨架 law_id `cn_04_005`，
`CnLawNational.S.Administrative.S005`。公开官方来源：国家法律法规数据库
https://flk.npc.gov.cn/ ，核对日期 2026-12-15。

本模块依次核验：
- 第66条：海上遇险人员依法享有获得生命救助的权利，生命救助优先于环境和财产救助；
- 第72条：海上遇险立即报告、不得瞒报谎报，误发遇险报警信号应报告并消除影响，其他单位、个人发现或获悉险情应立即报告；
- 第74条第2款：船舶遇险时乘客服从船长指挥、配合应急措施；
- 第75条：船舶、海上设施、航空器在不严重危及自身安全时尽力救助遇险人员；
- 第76条第1款第二句、第2款第二句：参加搜救者服从现场指挥、报告搜救动态，未经同意不得退出；
- 第77条第1款：遇险船舶、海上设施、航空器或者遇险人员服从指令、及时接受救助；
- 第77条第2款：原文为遇险船舶、海上设施、航空器不配合救助时现场指挥根据险情危急情况可以采取相应救助措施；本模型将「相应救助措施」暂记为救助措施授权并将「险情危急情况」按三值外部事实处理，均属待法学复核的解释假设。

共用口径：遇险、主体类别、服从/配合、危急程度等作为三值 `FactStatus` 外部事实，
不以船籍或某一身份替代具体事实；未知状态保留待定。`personOnlyRemedyGap` 只是对象不匹配的
衔接状态标记，不是缺陷定性。

未建模边界：不判断救助措施的具体种类与强度、不判断“险情危急情况”与“相应”的外部裁量，
不处理其他条款的处罚、赔偿或搜救费用，不判断国际条约适用。既有 `PortPassage` 模块继续保留。
待法学复核：第77条第二款未明确遇险人员拒绝救助时的强制救助授权线索（e66aad885630）。
-/
namespace CnLaw.Semantics.MaritimeTraffic.RescueRefusal
open CnLaw CnLaw.Organization

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值否定成立等价于原状态为否定。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem not_eq_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值析取成立等价于任一析取项成立。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

private theorem and_est_iff (a b : FactStatus) :
    FactStatus.and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and] <;> decide

private theorem and_neg_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and] <;> decide

private theorem and_undet_iff (a b : FactStatus) :
    FactStatus.and a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> simp [FactStatus.and] <;> decide

private theorem or_est_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or] <;> decide

private theorem or_neg_iff (a b : FactStatus) :
    FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or] <;> decide

private theorem or_undet_iff (a b : FactStatus) :
    FactStatus.or a b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> simp [FactStatus.or] <;> decide

private theorem not_est_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not] <;> decide

private theorem not_neg_iff (a : FactStatus) :
    FactStatus.not a = .negated ↔ a = .established := by
  cases a <;> simp [FactStatus.not] <;> decide

private theorem not_undet_iff (a : FactStatus) :
    FactStatus.not a = .undetermined ↔ a = .undetermined := by
  cases a <;> simp [FactStatus.not] <;> decide

private theorem not_ne_neg_iff (a : FactStatus) :
    FactStatus.not a ≠ .negated ↔ a ≠ .established := by
  cases a <;> simp [FactStatus.not] <;> decide

private theorem and_three (a b : FactStatus) :
    ((FactStatus.and a b = .established ↔
      a = .established ∧ b = .established) ∧
     (FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated) ∧
     (FactStatus.and a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined))) := by
  cases a <;> cases b <;> simp [FactStatus.and] <;> decide

private theorem and3_three (a b c : FactStatus) :
    ((FactStatus.and (FactStatus.and a b) c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
     (FactStatus.and (FactStatus.and a b) c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) ∧
     (FactStatus.and (FactStatus.and a b) c = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined))) := by
  cases a <;> cases b <;> cases c <;> simp [FactStatus.and] <;> decide

private theorem and4_three (a b c d : FactStatus) :
    ((FactStatus.and a (FactStatus.and b (FactStatus.and c d)) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧
     (FactStatus.and a (FactStatus.and b (FactStatus.and c d)) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) ∧
     (FactStatus.and a (FactStatus.and b (FactStatus.and c d)) = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined))) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [FactStatus.and] <;> decide

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 66, "1"⟩
  quotation := "海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。"

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "1"⟩
  quotation := "船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。"

@[legal_source] def art72p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "2"⟩
  quotation := "船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。"

@[legal_source] def art72p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "3"⟩
  quotation := "其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。"

@[legal_source] def art74p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 74, "2"⟩
  quotation := "船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。"

@[legal_source] def art75 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 75, "1"⟩
  quotation := "船舶、海上设施、航空器收到求救信号或者发现有人遭遇生命危险的，在不严重危及自身安全的情况下，应当尽力救助遇险人员。"

/-- 第76条第1款第二句。 -/
@[legal_source] def art76p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 76, "1"⟩
  quotation := "参加搜救的船舶、海上设施、航空器及人员应当服从现场指挥，及时报告搜救动态和搜救结果。"

/-- 第76条第2款第二句。 -/
@[legal_source] def art76p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 76, "2"⟩
  quotation := "未经海上搜救中心同意，参加搜救的船舶、海上设施、航空器及人员不得擅自退出搜救行动。"

@[legal_source] def art77p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 77, "1"⟩
  quotation := "遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。"

@[legal_source] def art77p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 77, "2"⟩
  quotation := "遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。"

/-- 统一事实输入。船舶、海上设施、航空器、人员四类主体分别记录，允许重叠但由外部核定。 -/
@[legal_model] structure RescueCase where
  distress : FactStatus
  subjectShip : FactStatus
  subjectOffshoreFacility : FactStatus
  subjectAircraft : FactStatus
  subjectPerson : FactStatus
  obeysOrders : FactStatus
  acceptsRescue : FactStatus
  nonCooperative : FactStatus
  situationCritical : FactStatus
  signalOrObserved : FactStatus
  ownSafetyOk : FactStatus
  rescueEffortMade : FactStatus
  reportMade : FactStatus
  concealedOrFalseReport : FactStatus
  passenger : FactStatus
  followsMaster : FactStatus
  participant : FactStatus
  obeysOnSceneCommand : FactStatus
  reportsProgress : FactStatus
  withdrawsWithoutConsent : FactStatus
  searchCenterConsent : FactStatus

/-! ## 第66条：遇险人员的生命救助权 -/

@[legal_model] def rescueRight (c : RescueCase) : FactStatus :=
  FactStatus.and c.subjectPerson c.distress

@[legal_model] def rescueRightBinding : LegalModel (RescueCase → FactStatus) :=
  ⟨{ source := art66, methods := [.literal]
     conclusion := "海上遇险人员依法享有获得生命救助的权利；主体为人员且处于海上遇险状态。生命救助优先于环境和财产救助的原则另由 rescuePriority 建模。"
     scopeNote := "仅判断生命救助权利成立状态，不判断实际救助效果或请求权行使程序；同条生命救助优先原则由独立函数建模。"
     externalFacts := ["是否属于海上遇险人员并处于遇险状态。"] },
   rescueRight⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem rescueRight_iff (c : RescueCase) :
    rescueRight c = .established ↔
      c.subjectPerson = .established ∧ c.distress = .established := by
  unfold rescueRight
  exact FactStatus.and_eq_established_iff _ _

/-- 第66条第二句生命救助优先原则核验输入。`lifeRescueDeferred` 表示发生冲突时
未优先实施生命救助而让位于环境或财产救助。 -/
@[legal_model] structure RescuePriorityCase where
  lifeRescueNeed : FactStatus
  environmentOrPropertyRescueNeed : FactStatus
  lifeRescueDeferred : FactStatus

@[legal_model] structure RescuePriorityOutcome where
  lifeRescueDuty : FactStatus
  environmentOrPropertyDuty : FactStatus
  priorityConflict : FactStatus
  priorityBreach : FactStatus

@[legal_model] def rescuePriority (c : RescuePriorityCase) : RescuePriorityOutcome :=
  let conflict :=
    FactStatus.and c.lifeRescueNeed c.environmentOrPropertyRescueNeed
  { lifeRescueDuty := c.lifeRescueNeed
    environmentOrPropertyDuty := c.environmentOrPropertyRescueNeed
    priorityConflict := conflict
    priorityBreach := FactStatus.and conflict c.lifeRescueDeferred }

@[legal_model] def rescuePriorityBinding : LegalModel (RescuePriorityCase → RescuePriorityOutcome) :=
  ⟨{ source := art66, methods := [.literal]
     conclusion := "生命救助优先于环境和财产救助；当生命救助与环境、财产救助需要并存时，将生命救助置于后位构成优先原则违反状态。"
     scopeNote := "仅判断两项救助需要并存时的优先冲突及生命救助被后置状态，不判断具体救助资源配置、措施强度或实际效果。"
     externalFacts := ["是否存在生命救助需要、是否存在环境或财产救助需要、生命救助是否被让位于环境或财产救助。"] },
   rescuePriority⟩

/-- 防误报；不作为缺陷入库；待法学复核。
生命救助与环境财产救助需要并存时优先冲突成立；冲突中生命救助被后置即优先原则违反状态成立。 -/
theorem art66_priority_iff (c : RescuePriorityCase) :
    ((rescuePriority c).priorityConflict = .established ↔
      c.lifeRescueNeed = .established ∧ c.environmentOrPropertyRescueNeed = .established) ∧
    ((rescuePriority c).priorityBreach = .established ↔
      c.lifeRescueNeed = .established ∧ c.environmentOrPropertyRescueNeed = .established ∧
        c.lifeRescueDeferred = .established) := by
  unfold rescuePriority
  simp [FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第72条：立即报告、禁止瞒报谎报、误发报警消除影响与其他主体报告 -/

@[legal_model] structure Art72Outcome where
  reportDuty : FactStatus
  reportBreach : FactStatus
  falseReportViolation : FactStatus

@[legal_model] def art72Duty (c : RescueCase) : Art72Outcome :=
  { reportDuty := c.distress
    reportBreach := FactStatus.and c.distress (FactStatus.not c.reportMade)
    falseReportViolation := FactStatus.and c.distress c.concealedOrFalseReport }

@[legal_model] def art72Binding : LegalModel (RescueCase → Art72Outcome) :=
  ⟨{ source := art72p1, methods := [.literal]
     conclusion := "海上遇险应立即报告海上搜救中心，并禁止瞒报、谎报险情。"
     scopeNote := "只判断报告义务与瞒报谎报违反状态，不判断误发报警信号后的消除影响义务。"
     externalFacts := ["是否海上遇险、是否立即报告、是否瞒报或谎报。"] },
   art72Duty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72Duty_iff (c : RescueCase) :
    ((art72Duty c).reportDuty = .established ↔ c.distress = .established) ∧
    ((art72Duty c).falseReportViolation = .established ↔
      c.distress = .established ∧ c.concealedOrFalseReport = .established) := by
  unfold art72Duty
  simp [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_reportBreach_iff (c : RescueCase) :
    (art72Duty c).reportBreach = .established ↔
      c.distress = .established ∧ c.reportMade = .negated := by
  unfold art72Duty
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第72条第2款误发遇险报警信号输入。 -/
@[legal_model] structure FalseAlarmCase where
  falseAlarmSignal : FactStatus
  reportedToCenter : FactStatus
  eliminationMeasures : FactStatus

@[legal_model] structure FalseAlarmOutcome where
  reportDuty : FactStatus
  reportBreach : FactStatus
  eliminationDuty : FactStatus
  eliminationBreach : FactStatus

@[legal_model] def falseAlarmDuties (c : FalseAlarmCase) : FalseAlarmOutcome :=
  { reportDuty := c.falseAlarmSignal
    reportBreach := FactStatus.and c.falseAlarmSignal (FactStatus.not c.reportedToCenter)
    eliminationDuty := c.falseAlarmSignal
    eliminationBreach :=
      FactStatus.and c.falseAlarmSignal (FactStatus.not c.eliminationMeasures) }

@[legal_model] def falseAlarmBinding : LegalModel (FalseAlarmCase → FalseAlarmOutcome) :=
  ⟨{ source := art72p2, methods := [.literal]
     conclusion := "误发遇险报警信号者除应立即向海上搜救中心报告外，还应采取必要措施消除影响。"
     scopeNote := "仅判断误发报警后的立即报告与消除影响义务违反状态，不判断误发的过错或责任后果。"
     externalFacts := ["是否误发遇险报警信号、是否立即报告、是否采取必要措施消除影响。"] },
   falseAlarmDuties⟩

/-- 防误报；不作为缺陷入库；待法学复核。
误发遇险报警信号时，立即报告与消除影响两项义务均被触发，任一未履行即对应违反状态。 -/
theorem art72p2_iff (c : FalseAlarmCase) :
    ((falseAlarmDuties c).reportDuty = .established ↔
      c.falseAlarmSignal = .established) ∧
    ((falseAlarmDuties c).reportBreach = .established ↔
      c.falseAlarmSignal = .established ∧ c.reportedToCenter = .negated) ∧
    ((falseAlarmDuties c).eliminationBreach = .established ↔
      c.falseAlarmSignal = .established ∧ c.eliminationMeasures = .negated) := by
  unfold falseAlarmDuties
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
误发遇险报警信号时，消除影响义务本身的三态充要：信号成立则义务成立，信号否定则义务否定，
信号未定则义务未定。 -/
theorem art72p2_eliminationDuty_three_state_iff (c : FalseAlarmCase) :
    ((falseAlarmDuties c).eliminationDuty = .established ↔
      c.falseAlarmSignal = .established) ∧
    ((falseAlarmDuties c).eliminationDuty = .negated ↔
      c.falseAlarmSignal = .negated) ∧
    ((falseAlarmDuties c).eliminationDuty = .undetermined ↔
      c.falseAlarmSignal = .undetermined) := by
  unfold falseAlarmDuties
  simp

/-- 防误报；不作为缺陷入库；待法学复核。
误发遇险报警信号时，消除影响义务违反状态的三态充要：仅信号成立且未采取必要措施时为违反；
信号否定或已采取措施时为否定；其余（信号或措施未明）为未定。 -/
theorem art72p2_eliminationBreach_three_state_iff (c : FalseAlarmCase) :
    ((falseAlarmDuties c).eliminationBreach = .established ↔
      c.falseAlarmSignal = .established ∧ c.eliminationMeasures = .negated) ∧
    ((falseAlarmDuties c).eliminationBreach = .negated ↔
      c.falseAlarmSignal = .negated ∨ c.eliminationMeasures = .established) ∧
    ((falseAlarmDuties c).eliminationBreach = .undetermined ↔
      c.falseAlarmSignal ≠ .negated ∧ c.eliminationMeasures ≠ .established ∧
        (c.falseAlarmSignal = .undetermined ∨ c.eliminationMeasures = .undetermined)) := by
  unfold falseAlarmDuties
  simp [and_est_iff, and_neg_iff, and_undet_iff,
    not_est_iff, not_neg_iff, not_undet_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
误发报警后即使已向海上搜救中心报告，仍须消除影响；已报告但未消除影响时报告违反不成立而
消除影响义务及违反均成立。 -/
theorem falseAlarm_reported_still_elimination :
    let c : FalseAlarmCase :=
      ⟨.established, .established, .negated⟩
    (falseAlarmDuties c).reportDuty = .established ∧
    (falseAlarmDuties c).reportBreach = .negated ∧
    (falseAlarmDuties c).eliminationDuty = .established ∧
    (falseAlarmDuties c).eliminationBreach = .established := by
  decide

/-- 第72条第3款其他单位、个人发现或获悉海上险情的报告输入。 -/
@[legal_model] structure BystanderDangerCase where
  otherUnitOrIndividual : FactStatus
  observedDanger : FactStatus
  reportedToCenter : FactStatus

@[legal_model] structure BystanderDangerOutcome where
  reportDuty : FactStatus
  reportBreach : FactStatus

@[legal_model] def bystanderReportDuty (c : BystanderDangerCase) : BystanderDangerOutcome :=
  let duty := FactStatus.and c.otherUnitOrIndividual c.observedDanger
  { reportDuty := duty
    reportBreach := FactStatus.and duty (FactStatus.not c.reportedToCenter) }

@[legal_model] def bystanderReportBinding :
    LegalModel (BystanderDangerCase → BystanderDangerOutcome) :=
  ⟨{ source := art72p3, methods := [.literal]
     conclusion := "其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。"
     scopeNote := "仅判断遇险主体之外的单位、个人发现或获悉险情时的报告义务，不判断误发报警信号情形。"
     externalFacts := ["主体是否为遇险主体之外的单位或个人、是否发现或获悉海上险情、是否立即报告。"] },
   bystanderReportDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。
其他单位、个人同时发现或获悉海上险情时报告义务成立，未报告即违反状态成立。 -/
theorem art72p3_iff (c : BystanderDangerCase) :
    ((bystanderReportDuty c).reportDuty = .established ↔
      c.otherUnitOrIndividual = .established ∧ c.observedDanger = .established) ∧
    ((bystanderReportDuty c).reportBreach = .established ↔
      c.otherUnitOrIndividual = .established ∧ c.observedDanger = .established ∧
        c.reportedToCenter = .negated) := by
  unfold bystanderReportDuty
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-! ## 第74条第2款：乘客服从船长指挥 -/

@[legal_model] def passengerObedienceBreach (c : RescueCase) : FactStatus :=
  FactStatus.and (FactStatus.and c.distress c.passenger)
    (FactStatus.not c.followsMaster)

@[legal_model] def passengerObedienceBinding : LegalModel (RescueCase → FactStatus) :=
  ⟨{ source := art74p2, methods := [.literal]
     conclusion := "船舶遇险时，乘客应服从船长指挥并配合应急措施。"
     scopeNote := "只判断乘客服从义务违反状态，不判断船长弃船组织及最后离船义务。"
     externalFacts := ["船舶是否遇险、主体是否乘客、是否服从船长指挥。"] },
   passengerObedienceBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem passengerObedience_iff (c : RescueCase) :
    passengerObedienceBreach c = .established ↔
      c.distress = .established ∧ c.passenger = .established ∧
        c.followsMaster = .negated := by
  unfold passengerObedienceBreach
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-! ## 第75条：临近船舶、海上设施、航空器的尽力救助义务 -/

@[legal_model] structure Art75Outcome where
  savingDutyActive : FactStatus
  savingBreach : FactStatus

@[legal_model] def art75Duty (c : RescueCase) : Art75Outcome :=
  let subject := FactStatus.or c.subjectShip
    (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)
  let duty := FactStatus.all [c.signalOrObserved, c.ownSafetyOk, subject]
  { savingDutyActive := duty
    savingBreach := FactStatus.and duty (FactStatus.not c.rescueEffortMade) }

@[legal_model] def art75Binding : LegalModel (RescueCase → Art75Outcome) :=
  ⟨{ source := art75, methods := [.literal]
     conclusion := "船舶、海上设施、航空器收到求救信号或发现有人遭遇生命危险，在不严重危及自身安全时应尽力救助遇险人员。"
     scopeNote := "仅判断尽力救助义务及违反状态，不判断“尽力”与“不严重危及自身安全”的实体程度。"
     externalFacts := ["是否收到求救信号或发现生命危险、是否不严重危及自身安全、是否尽力救助。"] },
   art75Duty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art75Duty_iff (c : RescueCase) :
    (art75Duty c).savingDutyActive = .established ↔
      c.signalOrObserved = .established ∧ c.ownSafetyOk = .established ∧
        (c.subjectShip = .established ∨ c.subjectOffshoreFacility = .established ∨
          c.subjectAircraft = .established) := by
  unfold art75Duty
  simp [FactStatus.all, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art75_breach_iff (c : RescueCase) :
    (art75Duty c).savingBreach = .established ↔
      c.signalOrObserved = .established ∧ c.ownSafetyOk = .established ∧
        (c.subjectShip = .established ∨ c.subjectOffshoreFacility = .established ∨
          c.subjectAircraft = .established) ∧
        c.rescueEffortMade = .negated := by
  unfold art75Duty
  simp [FactStatus.all, FactStatus.and_eq_established_iff, not_eq_established_iff,
    or_eq_established_iff, and_assoc]

/-! ## 第76条第1款第二句、第2款第二句：服从现场指挥与不得擅自退出 -/

@[legal_model] structure Art76Outcome where
  participantDuty : FactStatus
  commandBreach : FactStatus
  unauthorizedWithdrawal : FactStatus

@[legal_model] def art76Duty (c : RescueCase) : Art76Outcome :=
  let failure := FactStatus.or
    (FactStatus.not c.obeysOnSceneCommand) (FactStatus.not c.reportsProgress)
  { participantDuty := c.participant
    commandBreach := FactStatus.and c.participant failure
    unauthorizedWithdrawal := FactStatus.and
      (FactStatus.and c.participant c.withdrawsWithoutConsent)
      (FactStatus.not c.searchCenterConsent) }

@[legal_model] def art76Binding : LegalModel (RescueCase → Art76Outcome) :=
  ⟨{ source := art76p1, methods := [.literal, .systematic]
     supporting := [⟨art76p2, .relatedProvision, "参加搜救者未经海上搜救中心同意不得擅自退出。"⟩]
     conclusion := "参加搜救的船舶、海上设施、航空器及人员应服从现场指挥并及时报告搜救动态；未经同意不得擅自退出。"
     scopeNote := "仅判断参加搜救者两项义务，不判断搜救行动中止、恢复、终止决定权限。"
     externalFacts := ["是否参加搜救、是否服从现场指挥、是否及时报告、是否擅自退出及是否获同意。"] },
   art76Duty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_commandBreach_iff (c : RescueCase) :
    (art76Duty c).commandBreach = .established ↔
      c.participant = .established ∧
        (c.obeysOnSceneCommand = .negated ∨ c.reportsProgress = .negated) := by
  unfold art76Duty
  simp [FactStatus.and_eq_established_iff, or_eq_established_iff, not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_withdrawal_iff (c : RescueCase) :
    (art76Duty c).unauthorizedWithdrawal = .established ↔
      c.participant = .established ∧ c.withdrawsWithoutConsent = .established ∧
        c.searchCenterConsent = .negated := by
  unfold art76Duty
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。
第76条参加搜救者义务本身、服从与报告违反状态、擅自退出状态均按三态分别给出充要条件。 -/
theorem art76_three_state_iff (c : RescueCase) :
    ((art76Duty c).participantDuty = .established ↔ c.participant = .established) ∧
    ((art76Duty c).participantDuty = .negated ↔ c.participant = .negated) ∧
    ((art76Duty c).participantDuty = .undetermined ↔ c.participant = .undetermined) ∧
    ((art76Duty c).commandBreach = .established ↔
      c.participant = .established ∧
        FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
          (FactStatus.not c.reportsProgress) = .established) ∧
    ((art76Duty c).commandBreach = .negated ↔
      c.participant = .negated ∨
        FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
          (FactStatus.not c.reportsProgress) = .negated) ∧
    ((art76Duty c).commandBreach = .undetermined ↔
      c.participant ≠ .negated ∧
      FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
        (FactStatus.not c.reportsProgress) ≠ .negated ∧
      (c.participant = .undetermined ∨
        FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
          (FactStatus.not c.reportsProgress) = .undetermined)) ∧
    ((art76Duty c).unauthorizedWithdrawal = .established ↔
      c.participant = .established ∧ c.withdrawsWithoutConsent = .established ∧
        c.searchCenterConsent = .negated) ∧
    ((art76Duty c).unauthorizedWithdrawal = .negated ↔
      c.participant = .negated ∨ c.withdrawsWithoutConsent = .negated ∨
        c.searchCenterConsent = .established) ∧
    ((art76Duty c).unauthorizedWithdrawal = .undetermined ↔
      c.participant ≠ .negated ∧ c.withdrawsWithoutConsent ≠ .negated ∧
      c.searchCenterConsent ≠ .established ∧
      (c.participant = .undetermined ∨ c.withdrawsWithoutConsent = .undetermined ∨
        c.searchCenterConsent = .undetermined)) := by
  have hParticipant :
      ((art76Duty c).participantDuty = .established ↔ c.participant = .established) ∧
      ((art76Duty c).participantDuty = .negated ↔ c.participant = .negated) ∧
      ((art76Duty c).participantDuty = .undetermined ↔ c.participant = .undetermined) := by
    simp [art76Duty]
  have hCommand :
      ((art76Duty c).commandBreach = .established ↔
        c.participant = .established ∧
          FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
            (FactStatus.not c.reportsProgress) = .established) ∧
      ((art76Duty c).commandBreach = .negated ↔
        c.participant = .negated ∨
          FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
            (FactStatus.not c.reportsProgress) = .negated) ∧
      ((art76Duty c).commandBreach = .undetermined ↔
        c.participant ≠ .negated ∧
        FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
          (FactStatus.not c.reportsProgress) ≠ .negated ∧
        (c.participant = .undetermined ∨
          FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
            (FactStatus.not c.reportsProgress) = .undetermined)) := by
    simpa [art76Duty] using
      and_three c.participant
        (FactStatus.or (FactStatus.not c.obeysOnSceneCommand)
          (FactStatus.not c.reportsProgress))
  have hWithdrawal :
      ((art76Duty c).unauthorizedWithdrawal = .established ↔
        c.participant = .established ∧ c.withdrawsWithoutConsent = .established ∧
          c.searchCenterConsent = .negated) ∧
      ((art76Duty c).unauthorizedWithdrawal = .negated ↔
        c.participant = .negated ∨ c.withdrawsWithoutConsent = .negated ∨
          c.searchCenterConsent = .established) ∧
      ((art76Duty c).unauthorizedWithdrawal = .undetermined ↔
        c.participant ≠ .negated ∧ c.withdrawsWithoutConsent ≠ .negated ∧
        c.searchCenterConsent ≠ .established ∧
        (c.participant = .undetermined ∨ c.withdrawsWithoutConsent = .undetermined ∨
          c.searchCenterConsent = .undetermined)) := by
    simpa [art76Duty, not_est_iff, not_neg_iff, not_undet_iff, not_ne_neg_iff]
      using and3_three c.participant c.withdrawsWithoutConsent
        (FactStatus.not c.searchCenterConsent)
  exact ⟨hParticipant.1, hParticipant.2.1, hParticipant.2.2,
    hCommand.1, hCommand.2.1, hCommand.2.2,
    hWithdrawal.1, hWithdrawal.2.1, hWithdrawal.2.2⟩

/-! ## 第77条：接受救助义务与第二款强制措施对象 -/

@[legal_model] structure Art77Outcome where
  instructionDuty : FactStatus
  instructionBreach : FactStatus
  coerciveMeasureAuthorized : FactStatus
  personOnlyRemedyGap : FactStatus

@[legal_model] def art77Rescue (c : RescueCase) : Art77Outcome :=
  let rescueSubject := FactStatus.or c.subjectShip
    (FactStatus.or c.subjectOffshoreFacility
      (FactStatus.or c.subjectAircraft c.subjectPerson))
  let duty := FactStatus.and c.distress rescueSubject
  let vesselFacilityAircraft := FactStatus.or c.subjectShip
    (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)
  let authorized := FactStatus.and c.distress
    (FactStatus.and vesselFacilityAircraft
      (FactStatus.and c.nonCooperative c.situationCritical))
  let enumeratedObjectAbsent := FactStatus.not vesselFacilityAircraft
  { instructionDuty := duty
    instructionBreach := FactStatus.and duty
      (FactStatus.or (FactStatus.not c.obeysOrders) (FactStatus.not c.acceptsRescue))
    coerciveMeasureAuthorized := authorized
    personOnlyRemedyGap := FactStatus.all
      [c.distress, c.subjectPerson, c.nonCooperative, enumeratedObjectAbsent] }

@[legal_model] def art77Binding : LegalModel (RescueCase → Art77Outcome) :=
  ⟨{ source := art77p1, methods := [.literal, .systematic]
     supporting := [⟨art77p2, .relatedProvision, "第二款仅列举遇险船舶、海上设施、航空器不配合救助时现场指挥可采取救助措施，未列人员。"⟩]
     conclusion := "第一款义务主体包括遇险船舶、海上设施、航空器和遇险人员；第二款原文为对遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况可以采取相应救助措施。本模型将「相应救助措施」暂记为措施授权、将「险情危急情况」暂按三值外部事实处理，属待复核解释假设；对象匹配单独以三类列举对象的否定表达，人员为唯一对象且无列举对象时对象不匹配标记成立。"
     scopeNote := "仅判断第77条义务、措施授权（解释假设）与对象不匹配标记；不断言人身强制当然违法或当然允许，不擅自定性缺陷；身份可重叠，只要任一列举对象成立即标记否定，身份未知保留待定。"
     externalFacts := ["遇险状态、主体类别、是否服从指令、是否及时接受救助、是否不配合及险情是否危急（均三值外部事实）。"] },
   art77Rescue⟩

/-- 防误报；不作为缺陷入库；待法学复核。
第二款措施授权须同时具备遇险、对象为船舶/海上设施/航空器、不配合与险情危急。 -/
theorem art77_measureAuthorized_iff (c : RescueCase) :
    (art77Rescue c).coerciveMeasureAuthorized = .established ↔
      c.distress = .established ∧
        (c.subjectShip = .established ∨ c.subjectOffshoreFacility = .established ∨
          c.subjectAircraft = .established) ∧
        c.nonCooperative = .established ∧ c.situationCritical = .established := by
  unfold art77Rescue
  simp [FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
第77条第一款义务本身的三态充要：遇险且任一主体（船舶、海上设施、航空器或人员）成立时义务成立；
遇险否定或四类主体全否时义务否定；其余为未定。对任意主体与任意输入均适用。 -/
theorem art77_instructionDuty_three_state_iff (c : RescueCase) :
    ((art77Rescue c).instructionDuty = .established ↔
      c.distress = .established ∧
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .established) ∧
    ((art77Rescue c).instructionDuty = .negated ↔
      c.distress = .negated ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .negated) ∧
    ((art77Rescue c).instructionDuty = .undetermined ↔
      c.distress ≠ .negated ∧
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility
          (FactStatus.or c.subjectAircraft c.subjectPerson))) ≠ .negated ∧
      (c.distress = .undetermined ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .undetermined)) := by
  simpa [art77Rescue] using
    and_three c.distress
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility
          (FactStatus.or c.subjectAircraft c.subjectPerson)))

/-- 防误报；不作为缺陷入库；待法学复核。
第77条第一款违反状态的三态充要：义务成立且或不服从指令或未及时接受救助时为违反；
义务否定或服从与接受均成立时为否定；其余为未定（含接受救助未明）。
该定理将义务与行为要件分别锁定，防止把违反条件改为只看服从。 -/
theorem art77_instructionBreach_three_state_iff (c : RescueCase) :
    ((art77Rescue c).instructionBreach = .established ↔
      (art77Rescue c).instructionDuty = .established ∧
        (FactStatus.or (FactStatus.not c.obeysOrders)
          (FactStatus.not c.acceptsRescue)) = .established) ∧
    ((art77Rescue c).instructionBreach = .negated ↔
      (art77Rescue c).instructionDuty = .negated ∨
        (FactStatus.or (FactStatus.not c.obeysOrders)
          (FactStatus.not c.acceptsRescue)) = .negated) ∧
    ((art77Rescue c).instructionBreach = .undetermined ↔
      (art77Rescue c).instructionDuty ≠ .negated ∧
      (FactStatus.or (FactStatus.not c.obeysOrders)
        (FactStatus.not c.acceptsRescue)) ≠ .negated ∧
      ((art77Rescue c).instructionDuty = .undetermined ∨
        (FactStatus.or (FactStatus.not c.obeysOrders)
          (FactStatus.not c.acceptsRescue)) = .undetermined)) := by
  simpa [art77Rescue] using
    and_three
      (FactStatus.and c.distress
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))))
      (FactStatus.or (FactStatus.not c.obeysOrders)
        (FactStatus.not c.acceptsRescue))

/-- 防误报；不作为缺陷入库；待法学复核。
第77条第二款措施授权（解释假设）的三态充要：遇险、三类列举对象、不配合与危急均成立时授权成立；
任一要件否定时授权否定；其余为未定。 -/
theorem art77_measureAuthorized_three_state_iff (c : RescueCase) :
    ((art77Rescue c).coerciveMeasureAuthorized = .established ↔
      c.distress = .established ∧
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .established ∧
        c.nonCooperative = .established ∧ c.situationCritical = .established) ∧
    ((art77Rescue c).coerciveMeasureAuthorized = .negated ↔
      c.distress = .negated ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .negated ∨
        c.nonCooperative = .negated ∨ c.situationCritical = .negated) ∧
    ((art77Rescue c).coerciveMeasureAuthorized = .undetermined ↔
      c.distress ≠ .negated ∧
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) ≠ .negated ∧
      c.nonCooperative ≠ .negated ∧ c.situationCritical ≠ .negated ∧
      (c.distress = .undetermined ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .undetermined ∨
        c.nonCooperative = .undetermined ∨ c.situationCritical = .undetermined)) := by
  simpa [art77Rescue] using
    and4_three c.distress
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft))
      c.nonCooperative c.situationCritical

/-- 防误报；不作为缺陷入库；待法学复核。
对象不匹配标记的三态充要：遇险、人员、不配合成立且三类列举对象全否时成立；
任一要件否定或任一列举对象成立时否定；其余为未定。 -/
theorem art77_personOnlyGap_three_state_iff (c : RescueCase) :
    ((art77Rescue c).personOnlyRemedyGap = .established ↔
      c.distress = .established ∧ c.subjectPerson = .established ∧
        c.nonCooperative = .established ∧
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .negated) ∧
    ((art77Rescue c).personOnlyRemedyGap = .negated ↔
      c.distress = .negated ∨ c.subjectPerson = .negated ∨
        c.nonCooperative = .negated ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .established) ∧
    ((art77Rescue c).personOnlyRemedyGap = .undetermined ↔
      c.distress ≠ .negated ∧ c.subjectPerson ≠ .negated ∧
      c.nonCooperative ≠ .negated ∧
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) ≠ .established ∧
      (c.distress = .undetermined ∨ c.subjectPerson = .undetermined ∨
        c.nonCooperative = .undetermined ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)) = .undetermined)) := by
  simpa [art77Rescue, FactStatus.all, FactStatus.and_established,
    not_est_iff, not_neg_iff, not_undet_iff, not_ne_neg_iff] using
    and4_three c.distress c.subjectPerson c.nonCooperative
      (FactStatus.not
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility c.subjectAircraft)))

/-- 防误报；不作为缺陷入库；待法学复核。
仅人员遇险、服从指令但明确未及时接受救助且三类载具均否时：第一款义务与违反均成立，
第二款列举对象授权不成立；接受救助未明时第一款违反为未定。 -/
theorem art77_person_distress_refusal_regressions :
    let base : RescueCase :=
      ⟨.established, .negated, .negated, .negated, .established,
        .established, .negated, .established, .established,
        .negated, .negated, .negated, .negated, .negated,
        .negated, .negated, .negated, .negated, .negated,
        .negated, .negated⟩
    (art77Rescue base).instructionDuty = .established ∧
    (art77Rescue base).instructionBreach = .established ∧
    (art77Rescue base).coerciveMeasureAuthorized = .negated ∧
    (art77Rescue { base with acceptsRescue := .undetermined }).instructionDuty =
      .established ∧
    (art77Rescue { base with acceptsRescue := .undetermined }).instructionBreach =
      .undetermined ∧
    (art77Rescue { base with acceptsRescue := .undetermined }).coerciveMeasureAuthorized =
      .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
同一险情危急、不配合情形下，人员作为唯一对象时第二款措施授权不成立，船舶作为对象时成立。 -/
theorem personOnly_no_measured_authorization (c : RescueCase)
    (hDistress : c.distress = .established)
    (hPerson : c.subjectPerson = .established)
    (hNoShip : c.subjectShip = .negated)
    (hNoFacility : c.subjectOffshoreFacility = .negated)
    (hNoAircraft : c.subjectAircraft = .negated)
    (hNonCoop : c.nonCooperative = .established)
    (hCritical : c.situationCritical = .established) :
    (art77Rescue c).coerciveMeasureAuthorized = .negated ∧
      (art77Rescue c).personOnlyRemedyGap = .established := by
  unfold art77Rescue
  simp [hDistress, hPerson, hNoShip, hNoFacility, hNoAircraft, hNonCoop, hCritical,
    FactStatus.all, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。
若对象为遇险船舶，相同不配合与危急条件下第二款措施授权成立。 -/
theorem ship_noncooperation_authorized (c : RescueCase)
    (hDistress : c.distress = .established)
    (hShip : c.subjectShip = .established)
    (hNonCoop : c.nonCooperative = .established)
    (hCritical : c.situationCritical = .established) :
    (art77Rescue c).coerciveMeasureAuthorized = .established := by
  unfold art77Rescue
  simp [hDistress, hShip, hNonCoop, hCritical, FactStatus.and, FactStatus.or]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：分别改变主体类别、不配合与危急程度，核对措施授权和人员对象标记。 -/
theorem rescueExamples :
    let base : RescueCase :=
      ⟨.established, .negated, .negated, .negated, .established, .negated, .negated,
        .established, .established, .established, .established, .negated, .established, .negated,
        .established, .negated, .established, .negated, .negated, .negated, .negated⟩
    (art77Rescue base).coerciveMeasureAuthorized = .negated ∧
    (art77Rescue base).personOnlyRemedyGap = .established ∧
    (art77Rescue { base with subjectShip := .established }).coerciveMeasureAuthorized = .established ∧
    (art77Rescue { base with subjectShip := .established, situationCritical := .negated }).personOnlyRemedyGap = .negated ∧
    (art77Rescue { base with subjectShip := .undetermined }).personOnlyRemedyGap =
      .undetermined ∧
    (art77Rescue { base with nonCooperative := .negated }).personOnlyRemedyGap = .negated ∧
    (art77Rescue { base with situationCritical := .negated }).coerciveMeasureAuthorized = .negated ∧
    (art77Rescue { base with distress := .negated }).instructionDuty = .negated ∧
    (art75Duty base).savingBreach = .negated ∧
    (art75Duty { base with subjectShip := .established }).savingBreach = .established ∧
    (art75Duty { base with subjectShip := .undetermined }).savingBreach = .undetermined ∧
    (art76Duty base).unauthorizedWithdrawal = .negated ∧
    (art72Duty base).reportBreach = .negated := by
  decide

/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

/-- 目的解释假设下的措施对象：将遇险人员与三类列举对象并列纳入“相应救助措施”的对象范围。
该函数仅为候选解释对照，不表示现行法已授权对人员采取强制措施。 -/
@[legal_auxiliary "目的解释候选的对照函数，不表示现行法授权"]
def purposiveMeasureAuthorized (c : RescueCase) : FactStatus :=
  FactStatus.and c.distress
    (FactStatus.and
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility
          (FactStatus.or c.subjectAircraft c.subjectPerson)))
      (FactStatus.and c.nonCooperative c.situationCritical))

/-- 目的解释下的对象衔接空白：严格文义的对象不匹配标记在目的解释可授权对人员采取措施时消解。
仅用于候选解释对照，不作为现行规则集结论。 -/
@[legal_auxiliary "目的解释候选的对照函数，不表示现行法授权"]
def purposivePersonGap (c : RescueCase) : FactStatus :=
  FactStatus.and (art77Rescue c).personOnlyRemedyGap
    (FactStatus.not (purposiveMeasureAuthorized c))

/-- 防误报；不作为缺陷入库；待法学复核。
目的解释候选授权函数的三态充要：遇险、四类主体中任一、不配合与危急均成立时成立；
任一要件否定时否定；其余为未定。仅供候选对照。 -/
theorem art77_purposiveMeasureAuthorized_three_state_iff (c : RescueCase) :
    (purposiveMeasureAuthorized c = .established ↔
      c.distress = .established ∧
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .established ∧
        c.nonCooperative = .established ∧ c.situationCritical = .established) ∧
    (purposiveMeasureAuthorized c = .negated ↔
      c.distress = .negated ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .negated ∨
        c.nonCooperative = .negated ∨ c.situationCritical = .negated) ∧
    (purposiveMeasureAuthorized c = .undetermined ↔
      c.distress ≠ .negated ∧
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility
          (FactStatus.or c.subjectAircraft c.subjectPerson))) ≠ .negated ∧
      c.nonCooperative ≠ .negated ∧ c.situationCritical ≠ .negated ∧
      (c.distress = .undetermined ∨
        (FactStatus.or c.subjectShip
          (FactStatus.or c.subjectOffshoreFacility
            (FactStatus.or c.subjectAircraft c.subjectPerson))) = .undetermined ∨
        c.nonCooperative = .undetermined ∨ c.situationCritical = .undetermined)) := by
  simpa [purposiveMeasureAuthorized] using
    and4_three c.distress
      (FactStatus.or c.subjectShip
        (FactStatus.or c.subjectOffshoreFacility
          (FactStatus.or c.subjectAircraft c.subjectPerson)))
      c.nonCooperative c.situationCritical

/-- 防误报；不作为缺陷入库；待法学复核。
目的解释下对象衔接空白的三态充要：字面对象不匹配成立且目的解释授权否定时成立；
任一要件否定或目的解释授权成立时否定；其余为未定。仅供候选对照。 -/
theorem art77_purposiveGap_three_state_iff (c : RescueCase) :
    (purposivePersonGap c = .established ↔
      (art77Rescue c).personOnlyRemedyGap = .established ∧
        purposiveMeasureAuthorized c = .negated) ∧
    (purposivePersonGap c = .negated ↔
      (art77Rescue c).personOnlyRemedyGap = .negated ∨
        purposiveMeasureAuthorized c = .established) ∧
    (purposivePersonGap c = .undetermined ↔
      (art77Rescue c).personOnlyRemedyGap ≠ .negated ∧
      purposiveMeasureAuthorized c ≠ .established ∧
      ((art77Rescue c).personOnlyRemedyGap = .undetermined ∨
        purposiveMeasureAuthorized c = .undetermined)) := by
  simpa [purposivePersonGap,
    not_est_iff, not_neg_iff, not_undet_iff, not_ne_neg_iff] using
    and_three (art77Rescue c).personOnlyRemedyGap
      (FactStatus.not (purposiveMeasureAuthorized c))

@[legal_model] def literalPersonGapCandidate : Interpretation.Candidate RescueCase :=
  { id := "maritime-art77-person-literal-gap"
    provisionId := "cn_04_005:2021-09-01:77.2"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国海上交通安全法第77条两款文义"
               effectiveDate := some 20210901
               scopeNote := "仅检验第77条第二款列举对象与第一款义务主体是否匹配。" }
    status := .unverified
    applies := fun c => c.distress = .established ∧ c.subjectPerson = .established ∧
      c.subjectShip = .negated ∧ c.subjectOffshoreFacility = .negated ∧
      c.subjectAircraft = .negated ∧ c.nonCooperative = .established
    holds := fun c => (art77Rescue c).personOnlyRemedyGap = .established }

@[legal_model] def purposivePersonMeasureCandidate : Interpretation.Candidate RescueCase :=
  { id := "maritime-art77-person-purposive-measure"
    provisionId := "cn_04_005:2021-09-01:77.2"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "待核证的“相应救助措施”目的解释假设"
               scopeNote := "是否可对不配合遇险人员采取必要措施缺乏明文；本候选以目的解释将遇险人员纳入措施对象，仅供复核。" }
    status := .unverified
    applies := fun c => c.distress = .established ∧ c.subjectPerson = .established ∧
      c.subjectShip = .negated ∧ c.subjectOffshoreFacility = .negated ∧
      c.subjectAircraft = .negated ∧ c.nonCooperative = .established
    holds := fun c => purposivePersonGap c = .established }

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释成立与否分别由对应对象状态的三态穷尽刻画：成立当且仅当对应差距状态成立，
不成立当且仅当对应差距状态否定或未定。 -/
theorem rescueCandidates_three_state_iff (c : RescueCase) :
    (literalPersonGapCandidate.holds c ↔
      (art77Rescue c).personOnlyRemedyGap = .established) ∧
    (¬ literalPersonGapCandidate.holds c ↔
      ((art77Rescue c).personOnlyRemedyGap = .negated ∨
        (art77Rescue c).personOnlyRemedyGap = .undetermined)) ∧
    (purposivePersonMeasureCandidate.holds c ↔
      purposivePersonGap c = .established) ∧
    (¬ purposivePersonMeasureCandidate.holds c ↔
      (purposivePersonGap c = .negated ∨
        purposivePersonGap c = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [literalPersonGapCandidate]
  · simp only [literalPersonGapCandidate]
    cases (art77Rescue c).personOnlyRemedyGap <;> simp
  · simp [purposivePersonMeasureCandidate]
  · simp only [purposivePersonMeasureCandidate]
    cases purposivePersonGap c <;> simp

@[legal_model] def rescueCandidates :
    List (Interpretation.Candidate RescueCase) :=
  [literalPersonGapCandidate, purposivePersonMeasureCandidate]

@[legal_model] def rescueCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate RescueCase)) :=
  ⟨{ source := art77p2, methods := [.literal, .systematic, .purposive]
     supporting := [⟨art77p1, .relatedProvision, "第一款义务主体明确包括遇险人员。"⟩,
       ⟨art66, .relatedProvision, "遇险人员享有生命救助权，涉及人身措施更须明确授权依据。"⟩]
     conclusion := "第77条第二款强制措施对象未列人员，与第一款遇险人员义务不匹配；是否可对人员采取必要救助措施存在解释空白，候选均未获有权确认。"
     scopeNote := "候选全部 unverified，不进入现行规则集；不擅自认定立法缺陷、解释空白或有意留白。"
     externalFacts := ["其他法律、行政法规、国际条约或有权解释是否授权对人员采取措施，均未在本模块内核定。"] },
   fun _ => rescueCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释均未进入现行规则集。 -/
theorem rescueCandidates_unverified :
    rescueCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
在同一遇险人员不配合且险情危急情形下，字面口径保留对象不匹配空白，
目的解释口径因可将人员纳入措施对象而使空白消解。 -/
theorem rescueCandidates_disagree :
    Interpretation.DisagreeOn
      (fun c : RescueCase => c.distress = .established ∧ c.subjectPerson = .established ∧
        c.subjectShip = .negated ∧ c.subjectOffshoreFacility = .negated ∧
        c.subjectAircraft = .negated ∧ c.nonCooperative = .established ∧
        c.situationCritical = .established)
      literalPersonGapCandidate.holds purposivePersonMeasureCandidate.holds := by
  refine ⟨⟨.established, .negated, .negated, .negated, .established, .negated, .negated,
    .established, .established, .established, .established, .negated, .established, .negated,
    .established, .negated, .established, .negated, .negated, .negated, .negated⟩, ?_, ?_⟩
  · decide
  · left
    constructor
    · simp only [literalPersonGapCandidate, art77Rescue]
      decide
    · simp only [purposivePersonMeasureCandidate, purposivePersonGap,
        purposiveMeasureAuthorized, art77Rescue]
      decide

end CnLaw.Semantics.MaritimeTraffic.RescueRefusal
