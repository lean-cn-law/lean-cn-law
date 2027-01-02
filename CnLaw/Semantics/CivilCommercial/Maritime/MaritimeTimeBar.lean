import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTimeBar — 海商法时效

来源：`corpus/maritime_law.md`（2025-10-28 修订本，2026-05-01 施行）第十四章「时效」，
第二百八十三条至第二百九十四条，共 12 条。本模块覆盖第十四章全部 12 条。

## 一、期间类型 × 起算点（第二百八十三至二百九十二条）

1. **总则（第二百八十三条）**：发生海事纠纷的，当事人可以依法提起诉讼或者申请仲裁。
   `DisputeForum` 枚举诉讼与仲裁两种途径，`disputeForumPermitted` 对两者均许可。
2. **期间类型（`TimeBar`）**：以「请求权类别 × 起算点」二元组承载第十四章各条的时效期间，
   期间长度由 `timeBarYears` 给出：海上货物运输 1 年（第 284 条）、海上旅客运输 2 年
   （第 285 条）、租船合同 2 年（第 286 条）、海上拖航 1 年（第 287 条）、船舶碰撞 2 年
   （第 288 条第一款）、碰撞追偿 1 年（第 288 条第二款）、海难救助 2 年（第 289 条）、
   共同海损分摊 1 年（第 290 条）、海上保险赔偿 2 年（第 291 条）、船舶油污损害 3 年
   （第 292 条）。
3. **起算点**：各条分别规定交付或者应当交付之日、知道或者应当知道权利被侵害之日、
   应当离船之日、碰撞事故发生之日、连带支付损害赔偿之日、救助作业终止之日、
   共同海损理算结束之日、知道或者应当知道海上保险事故发生之日、损害发生之日。
   `AccrualPoint` 封闭枚举这些起算点，`timeBarOf` 给出类别与起算点的对应。
4. **期间计算**：复用 `MaritimeCore.periodElapsed`。「年」按 365 日、「六个月」按 180 日
   换算成日数（建模口径，见 `daysPerYear` 与 `sixMonthsInDays`）。以日索引的届满判断
   `barredOn`／`timeBarExpired` 只取各日的**日终快照**：届满日日终已届满，前一日日终
   未届满；它不表达届满日当日截止时刻（24:00）之前的状态。

## 二、90 日追偿时效（第二百八十四条第二款）

货物运输的原时效**已经届满，或者至届满不足九十日**的，被认定为负有责任的人对第三人
享有的追偿请求权，时效期间为 90 日，自追偿请求人解决原赔偿请求之日起计算。
`cargoRecourseTriggered` 记录两项触发条件，`cargoRecourseExpiry` 把起算点定在解决原赔偿
请求之日。原时效剩余期间不足 90 日时，追偿时效的届满日可以超过原时效届满日。

## 三、双上限（第二百八十五条 3 年、第二百九十条 6 年、第二百九十二条 6 年）

1. **旅客死亡（第 285 条第一项）**：死亡发生在运输期间的，自应当离船之日起 2 年；
   因运输期间内伤害离船后死亡的，自死亡之日起 2 年，但自离船之日起不超过 3 年。
   `passengerDeathExpiry` 对离船后死亡取「死亡之日 + 2 年」与「离船之日 + 3 年」的较早者。
2. **共同海损分摊（第 290 条）**：自理算结束之日起 1 年，但自共同航程终止之日起不超过 6 年。
3. **船舶油污损害（第 292 条）**：自损害发生之日起 3 年，但自造成损害的事故发生之日起
   不超过 6 年。
4. **上限与普通时效的关系**：三类情形统一取 `min 普通期间届满日 最长上限届满日`，故普通
   期间先到者优先，普通期间越过上限时上限优先；`*_cap_prevails` 与 `*_ordinary_prevails`
   分别证成两种情形。

## 四、中止与中断（第二百九十三、二百九十四条）

1. **中止（第 293 条）**：在时效期间的最后六个月内，因不可抗力或者其他障碍不能行使请求权的，
   时效中止；自中止原因消除之日起满六个月，时效期间届满。`inFinalSixMonths` 是按日索引
   的近似窗口（届满日 180 日以内、日终快照尚未届满），`suspendedExpiry` 把届满日重设为
   原因消除之日加 180 日。
   **最后一日截止时刻**：《民法典》第 200 至 204 条（2020-05-28 公布、2021-01-01 施行）
   要求关注期间最后一日的截止时刻（第 203 条：最后一日的截止时间为二十四时；有业务
   时间的，停止业务活动的时间为截止时间）。本模块固定**无节假日顺延**、不区分提前的
   业务截止时间，以 `lastDayCutoffMinute = 1440`（24:00）刻画最后一日的法定截止时刻：
   `timeBarExpiredAtLastDayMoment minuteOfDay` 在截止前为假、自截止时刻起为真；
   `suspensionOnLastDayMoment` 区分截止前后——最后一日上午才发生妨碍行权的障碍仍在
   时效期间内，可以中止（`last_day_morning_obstacle_still_suspends`），与该日截止后
   （不再中止，`last_day_after_cutoff_obstacle_no_suspension`）结论相反、并不等价
   （`last_day_morning_and_after_cutoff_not_equivalent`）。按日索引的
   `suspensionApplies`／`expired_and_suspended_disjoint` 只是日终快照口径，不得外推为
   法定「届满日整日排除」；日数近似（年 365 日、六个月 180 日）同时保留并披露。
2. **中断（第 294 条）**：因请求人提出履行请求、提起诉讼、申请仲裁或者被请求人同意履行
   义务而中断；请求人**申请扣船**的，自申请扣船之日起中断；自中断、有关程序终结时起，
   时效期间重新计算。`InterruptionGround` 枚举四项一般事由与申请扣船这一海事特别事由；
   `interruptionStartDay` 对扣船取申请日，`restartDay` 对诉讼、仲裁与扣船程序取程序终结日，
   `interruptionExpiry` 从重新起算日加回完整期间。
3. **与《民法典》第 194、195 条的差异**：中止的六个月的后果与《民法典》第 194 条第二款
   相同；本章的中断事由正面列举四项，没有《民法典》第 195 条「与提起诉讼或者申请仲裁
   具有同等效力的其他情形」的兜底项，另以第二款把「申请扣船」列为中断事由并明确自申请
   之日起中断——这是海商法的特别规则。第二百九十三、二百九十四条以「不可抗力或者其他
   障碍」概括中止原因，亦不列举《民法典》第 194 条的具体情形。对照条文不入本模块法源登记，
   只作为体系解释的背景。

## 五、时效届满的效力

第十四章只规定期间、起算、中止与中断，未规定时效届满后实体请求权是否消灭，也未如
《民法典》第 192 条那样规定届满产生抗辩权。本模块以 `timeBarExpired` 只记录「期间已届满」
这一事实，不把届满等同于请求权消灭；效力问题登记为解释空白（见 `statuteModel.scopeNote`）。

## 六、建模边界

期间以「日」为单位的 Nat 计算：1 年记 365 日、6 个月记 180 日，不处理闰年与大小月；
按日索引的届满与中止判断只取日终快照；最后一日的截止时刻另以当日分钟数
`minuteOfDay` 单列，固定无节假日顺延、截止时刻为 24:00，不区分有业务时间的提前截止。
「知道或者应当知道」「不可抗力或者其他障碍」「有关程序终结」「解决原赔偿请求」等属
外部认定的事实，以 Bool 或日期参数承载，不展开认定程序。第 288 条第三款对第 179 条
请求权的准用只作条文覆盖登记，不重复展开第 179 条的责任构成。
-/


namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTimeBar

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、条文覆盖与章数核算 -/

/-- 本模块覆盖的条文数：海商法第十四章共十二条（第二百八十三至二百九十四条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 12

/-- 第十四章共十二条。 -/
theorem chapter_article_count : chapterArticleCount = 12 := rfl

/-- 条号是否落在本模块覆盖的第二百八十三至二百九十四条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (283 ≤ n ∧ n ≤ 294)

/-- 边界：第二百八十三条在覆盖内。 -/
theorem article_283_covered : coveredArticle 283 = true := by decide

/-- 边界：第二百九十四条在覆盖内。 -/
theorem article_294_covered : coveredArticle 294 = true := by decide

/-! ## 二、第二百八十三条：诉讼或者仲裁 -/

/-- 第二百八十三条的争议解决途径：诉讼或者仲裁。 -/
@[legal_auxiliary "第二百八十三条争议解决途径的枚举，本身不作出法律判断"]
inductive DisputeForum where
  /-- 依法提起诉讼。 -/
  | litigation
  /-- 申请仲裁。 -/
  | arbitration
  deriving DecidableEq, Repr

/-- 第二百八十三条：发生海事纠纷的，当事人可以依法提起诉讼或者申请仲裁。两种途径均许可。 -/
@[legal_model]
def disputeForumPermitted (f : DisputeForum) : Bool :=
  match f with
  | .litigation => true
  | .arbitration => true

/-- 诉讼与仲裁两条途径都在第二百八十三条许可范围内。 -/
theorem dispute_forum_permitted_both :
    disputeForumPermitted .litigation = true ∧ disputeForumPermitted .arbitration = true := by
  decide

/-! ## 三、期间类型 × 起算点（`TimeBar`） -/

/-- 第十四章各条列举的请求权类别。 -/
@[legal_auxiliary "第十四章各条列举的请求权类别枚举，具体期间与起算点由 timeBarOf 与 timeBarYears 给出"]
inductive ClaimCategory where
  /-- 海上货物运输赔偿请求（第 284 条）。 -/
  | cargo
  /-- 海上旅客运输赔偿请求（第 285 条）。 -/
  | passenger
  /-- 租船合同请求（第 286 条）。 -/
  | charter
  /-- 海上拖航合同请求（第 287 条）。 -/
  | towage
  /-- 船舶碰撞请求（第 288 条第一款）。 -/
  | collision
  /-- 船舶碰撞追偿请求（第 288 条第二款）。 -/
  | collisionRecourse
  /-- 海难救助请求（第 289 条）。 -/
  | salvage
  /-- 共同海损分摊请求（第 290 条）。 -/
  | generalAverage
  /-- 海上保险合同赔偿请求（第 291 条）。 -/
  | marineInsurance
  /-- 船舶油污损害请求（第 292 条）。 -/
  | oilPollution
  deriving DecidableEq, Repr

/-- 各条规定的时效起算点。 -/
@[legal_auxiliary "第十四章各条规定的时效起算点枚举，本身不作出法律判断"]
inductive AccrualPoint where
  /-- 货物交付或者应当交付之日（第 284 条第一款后段）。 -/
  | deliveryOrDueDelivery
  /-- 权利人知道或者应当知道权利被侵害之日（第 284、286、287 条）。 -/
  | knowledgeOfInfringement
  /-- 旅客应当离船之日（第 285 条第一项）。 -/
  | passengerDisembark
  /-- 旅客死亡之日（第 285 条第一项）。 -/
  | passengerDeath
  /-- 碰撞事故发生之日（第 288 条第一款）。 -/
  | collisionOccurred
  /-- 当事人连带支付损害赔偿之日（第 288 条第二款）。 -/
  | jointPaymentOfDamages
  /-- 救助作业终止之日（第 289 条）。 -/
  | salvageTerminated
  /-- 共同海损理算结束之日（第 290 条）。 -/
  | adjustmentEnded
  /-- 知道或者应当知道海上保险事故发生之日（第 291 条）。 -/
  | insuranceAccidentKnown
  /-- 损害发生之日（第 292 条）。 -/
  | oilDamageOccurred
  /-- 追偿请求人解决原赔偿请求之日（第 284 条第二款）。 -/
  | recourseSettlement
  deriving DecidableEq, Repr

/-- 时效期间类型 × 起算点。期间长度另由 `timeBarYears` 给出。 -/
@[legal_auxiliary "期间类型与起算点的二元组，承载对应关系，本身不单独作出法律判断"]
structure TimeBar where
  /-- 请求权类别。 -/
  category : ClaimCategory
  /-- 起算点。 -/
  accrual : AccrualPoint
  deriving DecidableEq, Repr

/-- 「年」按 365 日换算的建模口径；不处理闰年。 -/
@[legal_auxiliary "公历年的日数约定（365 日），用于把法条的「年」换算为日数，属建模口径"]
def daysPerYear : Nat := 365  -- time-period-approx-ok: 法条的「年」按 365 日换算的建模口径，不处理闰年；已在模块说明、scopeNote 与 assumptions 中披露，属有意简化而非精确日历算法。

/-- 各类请求权的时效期间与起算点：按第十四章逐条对应。 -/
@[legal_model]
def timeBarOf (c : ClaimCategory) : TimeBar :=
  match c with
  | .cargo => ⟨.cargo, .deliveryOrDueDelivery⟩
  | .passenger => ⟨.passenger, .passengerDisembark⟩
  | .charter => ⟨.charter, .knowledgeOfInfringement⟩
  | .towage => ⟨.towage, .knowledgeOfInfringement⟩
  | .collision => ⟨.collision, .collisionOccurred⟩
  | .collisionRecourse => ⟨.collisionRecourse, .jointPaymentOfDamages⟩
  | .salvage => ⟨.salvage, .salvageTerminated⟩
  | .generalAverage => ⟨.generalAverage, .adjustmentEnded⟩
  | .marineInsurance => ⟨.marineInsurance, .insuranceAccidentKnown⟩
  | .oilPollution => ⟨.oilPollution, .oilDamageOccurred⟩

/-- 各类请求权的时效期间（年）：第 284 至 292 条。 -/
@[legal_model]
def timeBarYears (c : ClaimCategory) : Nat :=
  match c with
  | .cargo => 1
  | .passenger => 2
  | .charter => 2
  | .towage => 1
  | .collision => 2
  | .collisionRecourse => 1
  | .salvage => 2
  | .generalAverage => 1
  | .marineInsurance => 2
  | .oilPollution => 3

/-- 时效期间（日）：年数乘以 365。 -/
@[legal_model]
def timeBarDays (c : ClaimCategory) : Nat := timeBarYears c * daysPerYear

/-- 第二百八十四条第一款：海上货物运输请求赔偿的时效期间为一年；对承运人、实际承运人
    的请求自货物交付或者应当交付之日起算，对托运人、收货人或者运输单证持有人的请求自
    权利人知道或者应当知道权利被侵害之日起算。`againstCarrier` 区分两类相对人。 -/
@[legal_model]
def cargoClaimTimeBar (againstCarrier : Bool) : TimeBar :=
  ⟨.cargo, if againstCarrier then .deliveryOrDueDelivery else .knowledgeOfInfringement⟩

/-- 依类别与起算日计算的时效届满日。 -/
@[legal_model]
def timeBarExpiry (c : ClaimCategory) (start : Nat) : Nat :=
  start + timeBarDays c

/-- 在某一日的**日终快照**是否已过时效：复用内核 `periodElapsed`，「满」即届满日日终
    已届满、前一日日终尚未届满。本定义按日索引，不表达届满日当日截止时刻（24:00）
    之前的日内状态；最后一日截止前后由 `timeBarExpiredAtLastDayMoment` 单列。 -/
@[legal_model]
def barredOn (c : ClaimCategory) (start today : Nat) : Bool :=
  periodElapsed start (timeBarDays c) today

/-- 第二百八十四条：货物运输赔偿请求时效期间为一年。 -/
theorem cargo_bar_one_year : timeBarYears .cargo = 1 := rfl

/-- 第二百八十五条：旅客运输赔偿请求时效期间为二年。 -/
theorem passenger_bar_two_years : timeBarYears .passenger = 2 := rfl

/-- 第二百八十六条：租船合同请求时效期间为二年。 -/
theorem charter_bar_two_years : timeBarYears .charter = 2 := rfl

/-- 第二百八十七条：海上拖航合同请求时效期间为一年。 -/
theorem towage_bar_one_year : timeBarYears .towage = 1 := rfl

/-- 第二百八十八条第一款：船舶碰撞请求时效期间为二年。 -/
theorem collision_bar_two_years : timeBarYears .collision = 2 := rfl

/-- 第二百八十八条第二款：碰撞追偿请求时效期间为一年。 -/
theorem collision_recourse_bar_one_year : timeBarYears .collisionRecourse = 1 := rfl

/-- 第二百八十九条：海难救助请求时效期间为二年。 -/
theorem salvage_bar_two_years : timeBarYears .salvage = 2 := rfl

/-- 第二百九十条：共同海损分摊请求时效期间为一年。 -/
theorem general_average_bar_one_year : timeBarYears .generalAverage = 1 := rfl

/-- 第二百九十一条：海上保险赔偿请求时效期间为二年。 -/
theorem marine_insurance_bar_two_years : timeBarYears .marineInsurance = 2 := rfl

/-- 第二百九十二条：船舶油污损害请求时效期间为三年。 -/
theorem oil_pollution_bar_three_years : timeBarYears .oilPollution = 3 := rfl

/-- 第二百八十四条第一款：对承运人、实际承运人的请求自交付或者应当交付之日起算。 -/
theorem cargo_against_carrier_accrual :
    (cargoClaimTimeBar true).accrual = .deliveryOrDueDelivery := rfl

/-- 第二百八十四条第一款：对托运人、收货人或者运输单证持有人的请求自知道或者应当知道
    权利被侵害之日起算。 -/
theorem cargo_against_other_side_accrual :
    (cargoClaimTimeBar false).accrual = .knowledgeOfInfringement := rfl

/-- 时效届满判据与期间计算的一致性：某日已过时效，当且仅当起算日加期间不迟于该日。 -/
theorem barredOn_iff_period_elapsed (c : ClaimCategory) (start today : Nat) :
    barredOn c start today = true ↔ start + timeBarDays c ≤ today := by
  unfold barredOn
  exact period_elapsed_iff start (timeBarDays c) today

/-! ## 四、第二百八十四条第二款：90 日追偿时效 -/

/-- 第二百八十四条第二款的触发条件：前款时效期间已经届满，或者至届满不足九十日。
    `ordinaryStart` 为前款时效的起算日，`ordinaryDuration` 为其期间（日）。 -/
@[legal_model]
def cargoRecourseTriggered (ordinaryStart ordinaryDuration today : Nat) : Bool :=
  decide (ordinaryStart + ordinaryDuration ≤ today) ∨
    decide (ordinaryStart + ordinaryDuration - today < 90)

/-- 90 日追偿时效的届满日：自追偿请求人解决原赔偿请求之日起九十日。 -/
@[legal_model]
def cargoRecourseExpiry (settlement : Nat) : Nat :=
  settlement + 90

/-- 原时效已届满的，触发 90 日追偿时效。 -/
theorem cargo_recourse_triggered_of_expired (ordinaryStart ordinaryDuration today : Nat)
    (h : ordinaryStart + ordinaryDuration ≤ today) :
    cargoRecourseTriggered ordinaryStart ordinaryDuration today = true := by
  unfold cargoRecourseTriggered
  rw [decide_eq_true h]
  rfl

/-- 原时效尚未届满且至届满不少于九十日的，不触发 90 日追偿时效。 -/
theorem cargo_recourse_not_triggered_when_ample (ordinaryStart ordinaryDuration today : Nat)
    (h1 : today < ordinaryStart + ordinaryDuration)
    (h2 : 90 ≤ ordinaryStart + ordinaryDuration - today) :
    cargoRecourseTriggered ordinaryStart ordinaryDuration today = false := by
  unfold cargoRecourseTriggered
  have ha : decide (ordinaryStart + ordinaryDuration ≤ today) = false :=
    decide_eq_false (by omega)
  have hb : decide (ordinaryStart + ordinaryDuration - today < 90) = false :=
    decide_eq_false (by omega)
  rw [ha, hb]
  rfl

/-- 原时效剩余不足九十日时，90 日追偿时效的届满日晚于原时效届满日：追偿请求人获得
    完整的九十日期限。 -/
theorem recourse_extends_beyond_ordinary_expiry (expiry today : Nat)
    (hshort : expiry - today < 90) :
    expiry < cargoRecourseExpiry today := by
  unfold cargoRecourseExpiry
  omega

/-- 90 日追偿时效的期间短于货物运输普通时效的一年（365 日）。 -/
theorem ninety_days_shorter_than_cargo_year : 90 < timeBarDays .cargo := by decide

/-! ## 五、第二百八十五条：旅客运输的期间与死亡请求的 3 年上限 -/

/-- 第二百八十五条第一项：旅客死亡请求的届满日。死亡发生在运输期间的，自应当离船之日
    起二年；因运输期间内伤害离船后死亡的，自死亡之日起二年，但自离船之日起不超过三年，
    故取「死亡之日加二年」与「离船之日加三年」的较早者。 -/
@[legal_model]
def passengerDeathExpiry (disembark death : Nat) (deathDuringCarriage : Bool) : Nat :=
  if deathDuringCarriage then
    disembark + timeBarDays .passenger
  else
    min (death + timeBarDays .passenger) (disembark + 3 * daysPerYear)

/-- 死亡发生在运输期间的，自应当离船之日起二年。 -/
theorem passenger_death_during_carriage (disembark : Nat) :
    passengerDeathExpiry disembark 0 true = disembark + timeBarDays .passenger := by
  unfold passengerDeathExpiry
  rfl

/-- 离船后死亡的请求受「自离船之日起不超过三年」的上限约束。 -/
theorem passenger_death_after_disembark_cap (disembark death : Nat) :
    passengerDeathExpiry disembark death false ≤ disembark + 3 * daysPerYear := by
  unfold passengerDeathExpiry
  simp
  exact Nat.min_le_right _ _

/-- 离船后死亡的自死亡之日起二年越过三年上限时，上限优先。 -/
theorem passenger_death_cap_prevails (disembark death : Nat)
    (h : disembark + 3 * daysPerYear < death + timeBarDays .passenger) :
    passengerDeathExpiry disembark death false = disembark + 3 * daysPerYear := by
  unfold passengerDeathExpiry
  simp only [Bool.false_eq_true, ite_false]
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- 第二百八十五条第二项：旅客人身伤害、行李灭失或者损坏的请求，自离船或者应当离船之日
    起二年。 -/
@[legal_model]
def passengerInjuryExpiry (disembark : Nat) : Nat :=
  disembark + timeBarDays .passenger

/-- 旅客人身伤害与行李请求的二年期间自离船之日起算。 -/
theorem passenger_injury_baggage_from_disembark (disembark : Nat) :
    passengerInjuryExpiry disembark = disembark + 2 * daysPerYear := by
  unfold passengerInjuryExpiry timeBarDays timeBarYears daysPerYear
  rfl

/-! ## 六、第二百九十条：共同海损分摊的 1 年期间与 6 年上限 -/

/-- 第二百九十条：共同海损分摊请求的届满日为「理算结束之日起一年」与「共同航程终止之日
    起六年」的较早者。 -/
@[legal_model]
def generalAverageExpiry (adjustmentEnd voyageEnd : Nat) : Nat :=
  min (adjustmentEnd + timeBarDays .generalAverage) (voyageEnd + 6 * daysPerYear)

/-- 共同海损分摊请求不得超过自共同航程终止之日起六年。 -/
theorem general_average_expiry_le_six_year_cap (adjustmentEnd voyageEnd : Nat) :
    generalAverageExpiry adjustmentEnd voyageEnd ≤ voyageEnd + 6 * daysPerYear := by
  unfold generalAverageExpiry
  exact Nat.min_le_right _ _

/-- 自理算结束之日起的一年越过六年上限时，六年上限优先。 -/
theorem general_average_cap_prevails (adjustmentEnd voyageEnd : Nat)
    (h : voyageEnd + 6 * daysPerYear < adjustmentEnd + timeBarDays .generalAverage) :
    generalAverageExpiry adjustmentEnd voyageEnd = voyageEnd + 6 * daysPerYear := by
  unfold generalAverageExpiry
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- 一年期间未越过六年上限时，普通时效期间优先。 -/
theorem general_average_ordinary_prevails (adjustmentEnd voyageEnd : Nat)
    (h : adjustmentEnd + timeBarDays .generalAverage ≤ voyageEnd + 6 * daysPerYear) :
    generalAverageExpiry adjustmentEnd voyageEnd = adjustmentEnd + timeBarDays .generalAverage := by
  unfold generalAverageExpiry
  exact Nat.min_eq_left h

/-! ## 七、第二百九十二条：船舶油污损害的 3 年期间与 6 年上限 -/

/-- 第二百九十二条：船舶油污损害请求的届满日为「损害发生之日起三年」与「造成损害的事故
    发生之日起六年」的较早者。 -/
@[legal_model]
def oilPollutionExpiry (damage accident : Nat) : Nat :=
  min (damage + timeBarDays .oilPollution) (accident + 6 * daysPerYear)

/-- 船舶油污损害请求不得超过自造成损害的事故发生之日起六年。 -/
theorem oil_pollution_expiry_le_six_year_cap (damage accident : Nat) :
    oilPollutionExpiry damage accident ≤ accident + 6 * daysPerYear := by
  unfold oilPollutionExpiry
  exact Nat.min_le_right _ _

/-- 自损害发生之日起的三年越过六年上限时，六年上限优先。 -/
theorem oil_pollution_cap_prevails (damage accident : Nat)
    (h : accident + 6 * daysPerYear < damage + timeBarDays .oilPollution) :
    oilPollutionExpiry damage accident = accident + 6 * daysPerYear := by
  unfold oilPollutionExpiry
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- 三年期间未越过六年上限时，普通时效期间优先。 -/
theorem oil_pollution_ordinary_prevails (damage accident : Nat)
    (h : damage + timeBarDays .oilPollution ≤ accident + 6 * daysPerYear) :
    oilPollutionExpiry damage accident = damage + timeBarDays .oilPollution := by
  unfold oilPollutionExpiry
  exact Nat.min_eq_left h

/-! ## 八、第二百九十三条：时效中止 -/

/-- 六个月按 180 日计的建模口径。 -/
@[legal_auxiliary "六个月按 180 日计的建模约定，用于第293条中止后的六个月期间，属建模口径"]
def sixMonthsInDays : Nat := 180  -- time-period-approx-ok: 第293条「六个月」按 180 日换算的建模口径，不处理大小月；已在模块说明、scopeNote 与 assumptions 中披露，属有意简化而非精确日历算法。

/-- 第二百九十三条：在时效期间的最后六个月内（按日索引的**日终快照**口径：该日日终
    届满尚未到来且距届满不超过六个月）。这是以「年按 365 日、六个月按 180 日」换算的
    近似窗口：`today < expiry ∧ expiry ≤ today + 180`。届满日日终已判为届满（`barredOn`），
    故日终快照口径下届满日及其后不适用中止；该判断**不表示届满日整日被排除在期间之外**——
    届满日截止时刻（24:00）之前仍在期间内，最后一日截止前后的分时点判断见
    `timeBarExpiredAtLastDayMoment` 与 `suspensionOnLastDayMoment`。 -/
@[legal_model]
def inFinalSixMonths (expiry today : Nat) : Bool :=
  decide (today < expiry ∧ expiry ≤ today + sixMonthsInDays)

/-- 第二百九十三条：在最后六个月内因不可抗力或者其他障碍不能行使请求权的，时效中止。
    本判断是**日终快照口径**的按日近似：不区分最后一日截止前后的日内先后，最后一日
    截止前发生的障碍由 `suspensionOnLastDayMoment` 单独判断，不得以本判断的日终结果
    主张届满日整日不得中止。 -/
@[legal_model]
def suspensionApplies (expiry today : Nat) (obstacle : Bool) : Bool :=
  obstacle && inFinalSixMonths expiry today

/-- 第二百九十三条：自中止时效的原因消除之日起满六个月，时效期间届满。 -/
@[legal_model]
def suspendedExpiry (causeRemoved : Nat) : Nat :=
  causeRemoved + sixMonthsInDays

/-- 期间最后一日的截止时刻（以当日已过分钟数计）：固定无节假日顺延，截止时间为 24:00
    （1440 分）。对应《民法典》第 203 条「期间最后一日的截止时间为二十四时」；本模型
    不区分有业务时间的提前截止时间。 -/
@[legal_model]
def lastDayCutoffMinute : Nat := 1440

/-- 最后一日内的某一时刻（当日已过分钟数）是否已到截止时刻或者在其之后。 -/
@[legal_model]
def atOrAfterLastDayCutoff (minuteOfDay : Nat) : Bool :=
  decide (lastDayCutoffMinute ≤ minuteOfDay)

/-- 期间最后一日某一时刻的届满状态：截止时刻之前尚未届满，自截止时刻起届满。
    与按日索引、只取日终快照的 `timeBarExpired` 不同，本判断区分最后一日截止前后。 -/
@[legal_model]
def timeBarExpiredAtLastDayMoment (minuteOfDay : Nat) : Bool :=
  atOrAfterLastDayCutoff minuteOfDay

/-- 第 293 条中止在期间最后一日的适用：该时刻期间尚未届满（截止前）的，最后一日内
    发生的障碍仍可发生中止；自截止时刻起期间已届满，不再中止。本判断固定无节假日顺延。 -/
@[legal_model]
def suspensionOnLastDayMoment (minuteOfDay : Nat) (obstacle : Bool) : Bool :=
  obstacle && !timeBarExpiredAtLastDayMoment minuteOfDay

/-- 最后一日的截止时刻为 24:00（1440 分），固定无节假日顺延。 -/
theorem last_day_cutoff_value : lastDayCutoffMinute = 1440 := rfl

/-- 最后一日截止前（上午 9:00，540 分）：期间尚未届满。 -/
theorem last_day_morning_not_expired :
    timeBarExpiredAtLastDayMoment 540 = false := by decide

/-- 最后一日截止前一分钟（23:59，1439 分）：期间尚未届满，仍可发生中止。 -/
theorem last_day_one_minute_before_cutoff_still_suspends :
    timeBarExpiredAtLastDayMoment 1439 = false ∧
      suspensionOnLastDayMoment 1439 true = true := by decide

/-- 最后一日截止时刻（24:00，1440 分）：期间已届满，不再中止。 -/
theorem last_day_at_cutoff_expired :
    timeBarExpiredAtLastDayMoment 1440 = true ∧
      suspensionOnLastDayMoment 1440 true = false := by decide

/-- 最后一日上午才发生妨碍行权的障碍，仍在时效期间内，可以发生中止。 -/
theorem last_day_morning_obstacle_still_suspends :
    suspensionOnLastDayMoment 540 true = true := by decide

/-- 最后一日截止时刻及之后存在障碍的，期间已届满，不再中止。 -/
theorem last_day_after_cutoff_obstacle_no_suspension :
    suspensionOnLastDayMoment 1440 true = false ∧
      suspensionOnLastDayMoment 1441 true = false := by decide

/-- **上午障碍与截止后不等价**：同一障碍标志为真，最后一日上午 9:00 发生障碍可以中止，
    当日 24:00 截止后不再中止，两者结论相反。 -/
theorem last_day_morning_and_after_cutoff_not_equivalent :
    suspensionOnLastDayMoment 540 true ≠ suspensionOnLastDayMoment 1440 true := by decide

/-- **日终快照不等于整日排除**：以货物运输一年（起算日 0、届满日 365）为例，按日索引的
    日终快照在届满日 365 已记届满且日终不再中止；但最后一日上午 9:00 仍在期间内，
    障碍仍可中止。日终快照口径不得外推为法定「届满日整日排除」。 -/
theorem last_day_morning_not_excluded_by_end_of_day_snapshot :
    barredOn .cargo 0 365 = true ∧
      suspensionApplies 365 365 true = false ∧
        suspensionOnLastDayMoment 540 true = true := by decide

/-- 中止只在时效期间的最后六个月内发生。 -/
theorem suspension_only_in_final_six_months (expiry today : Nat) (obstacle : Bool)
    (h : suspensionApplies expiry today obstacle = true) :
    inFinalSixMonths expiry today = true := by
  unfold suspensionApplies at h
  simp at h
  exact h.2

/-- 距届满尚超过六个月的，即使存在障碍也不发生时效中止。 -/
theorem suspension_not_applied_before_final_six_months (expiry today : Nat) (obstacle : Bool)
    (h : today + sixMonthsInDays < expiry) :
    suspensionApplies expiry today obstacle = false := by
  unfold suspensionApplies inFinalSixMonths
  have hnot : ¬ (today < expiry ∧ expiry ≤ today + sixMonthsInDays) := by omega
  have hd : decide (today < expiry ∧ expiry ≤ today + sixMonthsInDays) = false :=
    decide_eq_false hnot
  rw [hd]
  simp

/-- 日终快照口径下，按日索引的中止判断只在届满日日终之前成立：满足 `suspensionApplies`
    必有 `today < expiry`。这不排除届满日当日截止时刻之前发生的障碍依
    `suspensionOnLastDayMoment` 发生中止。 -/
theorem suspension_only_before_expiry (expiry today : Nat) (obstacle : Bool)
    (h : suspensionApplies expiry today obstacle = true) : today < expiry := by
  unfold suspensionApplies inFinalSixMonths at h
  simp at h
  exact h.2.1

/-- 日终快照口径下，届满日日终及之后，即使存在障碍也不发生中止（最后一日截止前的
    日内障碍另见 `last_day_morning_obstacle_still_suspends`）。 -/
theorem suspension_not_applied_at_or_after_expiry (expiry today : Nat) (obstacle : Bool)
    (h : expiry ≤ today) : suspensionApplies expiry today obstacle = false := by
  unfold suspensionApplies inFinalSixMonths
  have hnot : ¬ (today < expiry ∧ expiry ≤ today + sixMonthsInDays) := by omega
  have hd : decide (today < expiry ∧ expiry ≤ today + sixMonthsInDays) = false :=
    decide_eq_false hnot
  rw [hd]
  simp

/-- 中止原因消除之日起满六个月的届满日：该日已满六个月。 -/
theorem suspension_full_six_months_boundary (causeRemoved : Nat) :
    periodElapsed causeRemoved sixMonthsInDays (suspendedExpiry causeRemoved) = true := by
  unfold suspendedExpiry
  exact period_boundary causeRemoved sixMonthsInDays

/-! ## 九、第二百九十四条：时效中断与重新计算 -/

/-- 第二百九十四条的中断事由：前四项为一般事由，申请扣船为海事特别事由。 -/
@[legal_auxiliary "第二百九十四条中断事由的枚举，具体中断与重新计算由后续函数给出"]
inductive InterruptionGround where
  /-- 请求人提出履行请求。 -/
  | demandPerformance
  /-- 提起诉讼。 -/
  | suit
  /-- 申请仲裁。 -/
  | arbitration
  /-- 被请求人同意履行义务。 -/
  | debtorAgreesToPerform
  /-- 请求人申请扣船（第二款）。 -/
  | arrestApplication
  deriving DecidableEq, Repr

/-- 第二百九十四条列举的全部中断事由：四项一般事由加申请扣船。 -/
@[legal_model]
def interruptionGroundList : List InterruptionGround :=
  [.demandPerformance, .suit, .arbitration, .debtorAgreesToPerform, .arrestApplication]

/-- 中断事由共五项：四项一般事由与申请扣船。 -/
theorem interruption_ground_count : interruptionGroundList.length = 5 := rfl

/-- 申请扣船是法定的中断事由。 -/
theorem arrest_application_is_interruption_ground :
    InterruptionGround.arrestApplication ∈ interruptionGroundList := by decide

/-- 中断日：第 294 条第二款规定申请扣船的自申请扣船之日起中断，其余事由自事件发生之日起
    中断。`eventDay` 为一般事由的发生日，`applicationDay` 为申请扣船之日。 -/
@[legal_model]
def interruptionStartDay (g : InterruptionGround) (eventDay applicationDay : Nat) : Nat :=
  if g = .arrestApplication then applicationDay else eventDay

/-- 哪些中断事由须待有关程序终结：诉讼、仲裁与申请扣船。 -/
@[legal_model]
def requiresProcedureConclusion (g : InterruptionGround) : Bool :=
  match g with
  | .suit => true
  | .arbitration => true
  | .arrestApplication => true
  | _ => false

/-- 第二百九十四条第三款：自中断、有关程序终结时起重新计算；须经程序的以程序终结日为
    重新起算日，其余以中断日为重新起算日。 -/
@[legal_model]
def restartDay (g : InterruptionGround) (interruptionDay procedureEnd : Nat) : Nat :=
  if requiresProcedureConclusion g then procedureEnd else interruptionDay

/-- 重新计算后的届满日：自重新起算日加回完整时效期间。 -/
@[legal_model]
def interruptionExpiry (restart duration : Nat) : Nat :=
  restart + duration

/-- 申请扣船的自申请扣船之日起中断（第 294 条第二款）。 -/
theorem arrest_interrupts_on_application_date (eventDay applicationDay : Nat) :
    interruptionStartDay .arrestApplication eventDay applicationDay = applicationDay := rfl

/-- 提起诉讼的中断，自有关程序终结时起重新计算（第 294 条第三款）。 -/
theorem suit_restarts_after_procedure_end (interruptionDay procedureEnd : Nat) :
    restartDay .suit interruptionDay procedureEnd = procedureEnd := rfl

/-- 时效中断后重新计算的是完整期间：新届满日为重新起算日加原期间。 -/
theorem interruption_restart_gives_full_period (restart duration : Nat) :
    interruptionExpiry restart duration = restart + duration := rfl

/-! ## 十、时效届满的事实与效力留白 -/

/-- 某日的时效届满事实。本章未规定届满后实体请求权是否消灭，故此定义只记录期间已届满，
    不表达「请求权消灭」的规范结论；效力问题登记为解释空白。 -/
@[legal_model]
def timeBarExpired (c : ClaimCategory) (start today : Nat) : Bool :=
  barredOn c start today

/-- 时效届满事实的判据：与期间计算一致。 -/
theorem time_bar_expired_iff (c : ClaimCategory) (start today : Nat) :
    timeBarExpired c start today = true ↔ start + timeBarDays c ≤ today := by
  unfold timeBarExpired
  exact barredOn_iff_period_elapsed c start today

/-- **日终快照口径**下时效届满事实与按日索引的中止适用互斥：届满日日终已属
    `timeBarExpired`，日终快照不得再主张同一日中止。本命题不主张届满日整日排除：
    最后一日截止时刻（24:00）之前发生的障碍依 `suspensionOnLastDayMoment` 仍可中止
    （`last_day_morning_obstacle_still_suspends`），与截止后并不等价。 -/
theorem expired_and_suspended_disjoint (c : ClaimCategory) (start today : Nat) (obstacle : Bool)
    (h : timeBarExpired c start today = true) :
    suspensionApplies (timeBarExpiry c start) today obstacle = false := by
  unfold timeBarExpired at h
  have hbar : start + timeBarDays c ≤ today :=
    (barredOn_iff_period_elapsed c start today).mp h
  unfold timeBarExpiry suspensionApplies inFinalSixMonths
  have hnot : ¬ (today < start + timeBarDays c ∧ start + timeBarDays c ≤ today + sixMonthsInDays) := by
    omega
  have hd : decide (today < start + timeBarDays c ∧
      start + timeBarDays c ≤ today + sixMonthsInDays) = false :=
    decide_eq_false hnot
  rw [hd]
  simp

/-- 第二百九十三条边界回归（**日终快照口径**；货物运输一年按 365 日，起算日 0、届满日 365）：
    前一日 364 日日终未届满且可中止；届满日 365 日日终已届满且日终快照下不中止；
    后一日 366 日日终同样已届满。最后一日截止前（上午）的障碍另见
    `last_day_morning_not_excluded_by_end_of_day_snapshot`，不得把本回归外推为整日排除。 -/
theorem cargo_two_hundred_ninety_three_boundary_regression :
    timeBarExpired .cargo 0 364 = false ∧
      suspensionApplies 365 364 true = true ∧
    timeBarExpired .cargo 0 365 = true ∧
      suspensionApplies 365 365 true = false ∧
    timeBarExpired .cargo 0 366 = true ∧
      suspensionApplies 365 366 true = false := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百八十四条的原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 284, "0"⟩
  quotation := "海上货物运输请求赔偿的请求权，时效期间为一年。其中，请求承运人、实际承运人赔偿的，时效自货物交付或者应当交付之日起计算；请求托运人、收货人或者运输单证持有人赔偿的，时效自权利人知道或者应当知道权利被侵害之日起计算。\n前款规定的时效期间已经届满或者至届满不足九十日的，被认定为负有责任的人对第三人享有的追偿请求权，时效期间为九十日，自追偿请求人解决原赔偿请求之日起计算。"

/-- 第二百八十三条的原文：海事纠纷的诉讼或者仲裁途径。 -/
@[legal_source] def statuteText283 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 283, "0"⟩
  quotation := "发生海事纠纷的，当事人可以依法提起诉讼或者申请仲裁。"

/-- 第二百八十五条的原文：海上旅客运输的二年期间与死亡请求的三年上限。 -/
@[legal_source] def statuteText285 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 285, "0"⟩
  quotation := "海上旅客运输请求赔偿的请求权，时效期间为二年，分别按照下列规定计算：\n（一）有关旅客死亡的请求权，发生在运输期间的，自旅客应当离船之日起计算；因运输期间内的伤害而导致旅客离船后死亡的，自旅客死亡之日起计算，但是此期限自旅客离船之日起不得超过三年；\n（二）有关旅客人身伤害、行李灭失或者损坏的请求权，自旅客离船或者应当离船之日起计算。"

/-- 第二百八十六条的原文：租船合同请求权的二年期间。 -/
@[legal_source] def statuteText286 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 286, "0"⟩
  quotation := "有关租船合同的请求权，时效期间为二年，自知道或者应当知道权利被侵害之日起计算。"

/-- 第二百八十七条的原文：海上拖航合同请求权的一年期间。 -/
@[legal_source] def statuteText287 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 287, "0"⟩
  quotation := "有关海上拖航合同的请求权，时效期间为一年，自知道或者应当知道权利被侵害之日起计算。"

/-- 第二百八十八条的原文：船舶碰撞的二年期间与追偿的一年期间。 -/
@[legal_source] def statuteText288 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 288, "0"⟩
  quotation := "有关船舶碰撞的请求权，时效期间为二年，自碰撞事故发生之日起计算。\n本法第一百七十八条第三款规定的追偿请求权，时效期间为一年，自当事人连带支付损害赔偿之日起计算。\n依据本法第一百七十九条规定产生的请求权或者追偿请求权的时效，适用本条规定。"

/-- 第二百八十九条的原文：海难救助请求权的二年期间。 -/
@[legal_source] def statuteText289 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 289, "0"⟩
  quotation := "有关海难救助的请求权，时效期间为二年，自救助作业终止之日起计算。"

/-- 第二百九十条的原文：共同海损分摊请求权的一年期间与六年上限。 -/
@[legal_source] def statuteText290 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 290, "0"⟩
  quotation := "有关共同海损分摊的请求权，时效期间为一年，自共同海损理算结束之日起计算，但是不得超过从共同航程终止之日起六年。"

/-- 第二百九十一条的原文：海上保险合同赔偿请求权的二年期间。 -/
@[legal_source] def statuteText291 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 291, "0"⟩
  quotation := "根据海上保险合同向保险人请求保险赔偿的请求权，时效期间为二年，自知道或者应当知道海上保险事故发生之日起计算。"

/-- 第二百九十二条的原文：船舶油污损害请求权的三年期间与六年上限。 -/
@[legal_source] def statuteText292 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 292, "0"⟩
  quotation := "有关船舶油污损害的请求权，时效期间为三年，自损害发生之日起计算，但是不得超过从造成损害的事故发生之日起六年。"

/-- 第二百九十三条的原文：时效中止。 -/
@[legal_source] def statuteText293 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 293, "0"⟩
  quotation := "在时效期间的最后六个月内，因不可抗力或者其他障碍不能行使请求权的，时效中止。自中止时效的原因消除之日起满六个月，时效期间届满。"

/-- 第二百九十四条的原文：时效中断与重新计算。 -/
@[legal_source] def statuteText294 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 294, "0"⟩
  quotation := "时效因请求人提出履行请求、提起诉讼、申请仲裁或者被请求人同意履行义务而中断。\n请求人申请扣船的，时效自申请扣船之日起中断。\n自中断、有关程序终结时起，时效期间重新计算。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (atOrAfterLastDayCutoff, barredOn, cargoClaimTimeBar, cargoRecourseExpiry, cargoRecourseTriggered,
   chapterArticleCount, coveredArticle, disputeForumPermitted, generalAverageExpiry,
   inFinalSixMonths, interruptionExpiry, interruptionGroundList, interruptionStartDay,
   lastDayCutoffMinute,
   oilPollutionExpiry, passengerDeathExpiry, passengerInjuryExpiry,
   requiresProcedureConclusion, restartDay, suspendedExpiry, suspensionApplies,
   suspensionOnLastDayMoment, timeBarDays, timeBarExpired, timeBarExpiredAtLastDayMoment,
   timeBarExpiry, timeBarOf, timeBarYears)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十四章时效（第二百八十三至二百九十四条）：海事纠纷可提起诉讼或者申请仲裁（283）；海上货物运输赔偿请求时效一年，对承运人方自交付或者应当交付之日起算、对托运人方自知道或者应当知道权利被侵害之日起算，原时效已届满或者至届满不足九十日时追偿请求权时效九十日自解决原赔偿请求之日起算（284）；旅客运输请求时效二年，旅客死亡发生在运输期间的自应当离船之日起算、离船后因运输期间伤害死亡的自死亡之日起算但自离船之日起不超过三年，人身伤害与行李请求自离船或者应当离船之日起算（285）；租船合同二年（286）、海上拖航一年（287）自知道或者应当知道权利被侵害之日起算；碰撞二年自事故发生之日起算，碰撞追偿一年自连带支付损害赔偿之日起算（288）；海难救助二年自救助作业终止之日起算（289）；共同海损分摊一年自理算结束之日起算但自共同航程终止之日起不超过六年（290）；海上保险赔偿二年自知道或者应当知道事故发生之日起算（291）；船舶油污损害三年自损害发生之日起算但自事故发生之日起不超过六年（292）；最后六个月内因不可抗力或者其他障碍不能行使请求权的时效中止，自原因消除之日起满六个月届满（293；按日索引的判断只取日终快照；最后一日截止时刻固定为 24:00、无节假日顺延，截止前发生的障碍仍可中止，截止后不再中止）；时效因提出履行请求、提起诉讼、申请仲裁、同意履行义务而中断，申请扣船自申请之日起中断，自中断、有关程序终结时起重新计算（294）。第285、290、292条的普通期间与最长上限统一取较早者：普通期间先到者优先，越过上限时上限优先"
      scopeNote := "覆盖第二百八十三至二百九十四条共 12 条。期间以「日」为单位的 Nat 计算，一年记 365 日、六个月记 180 日，不处理闰年与大小月。各条起算点为日期输入参数，「知道或者应当知道」「不可抗力或者其他障碍」「有关程序终结」「解决原赔偿请求」等属外部认定的事实，以 Bool 或日期参数承载。第 288 条第三款对第 179 条请求权的准用只作覆盖登记，不展开第 179 条的责任构成。**第 293 条边界口径（仅取日终快照 + 最后一日截止时刻单列）**：按日索引的 `barredOn`／`timeBarExpired` 只取各日的日终快照：届满日日终已届满（`timeBarExpired` 为真），前一日日终未届满；按日索引的「最后六个月内」取 `today < expiry` 且 `expiry ≤ today + 180`，只是以年 365 日、六个月 180 日换算的近似窗口，`suspensionApplies` 与 `expired_and_suspended_disjoint` 均为日终快照口径，不主张届满日整日被排除。按《民法典》第 200 至 204 条（尤其第 203 条最后一日的截止时间为二十四时），最后一日另以 `lastDayCutoffMinute = 1440`（24:00，固定无节假日顺延、不区分有业务时间的提前截止）单列：`timeBarExpiredAtLastDayMoment` 在截止前为假、自截止时刻起为真；`suspensionOnLastDayMoment` 在最后一日上午 9:00 发生的障碍仍可中止，与截止后不再中止结论相反、并不等价。`suspendedExpiry` 仍自原因消除日起满 180 日届满。**解释空白（时效届满的效力）**：第十四章只规定期间、起算、中止与中断，未规定时效届满后实体请求权是否消灭，也未如《民法典》第 192 条那样规定届满产生抗辩权；本模块的 timeBarExpired 只记录期间已届满的事实，不把届满等同于请求权消灭。**体系对照（不入法源）**：第 293 条中止的六个月后果与《民法典》第 194 条第二款相同；第 294 条的中断事由正面列举四项，无《民法典》第 195 条「与提起诉讼或者申请仲裁具有同等效力的其他情形」的兜底项，另以申请扣船为海事特别中断事由；第 28 条第二款对船舶优先权一年期限规定不得中止或者中断，构成第十四章中止中断的特别例外。"
      supporting :=
        [⟨statuteText283, .relatedProvision, "第二百八十三条提供海事纠纷的诉讼或者仲裁途径"⟩,
         ⟨statuteText285, .relatedProvision, "第二百八十五条提供旅客运输时效期间、起算点与三年上限"⟩,
         ⟨statuteText286, .relatedProvision, "第二百八十六条提供租船合同二年时效"⟩,
         ⟨statuteText287, .relatedProvision, "第二百八十七条提供海上拖航合同一年时效"⟩,
         ⟨statuteText288, .relatedProvision, "第二百八十八条提供碰撞二年时效与追偿一年时效"⟩,
         ⟨statuteText289, .relatedProvision, "第二百八十九条提供海难救助二年时效"⟩,
         ⟨statuteText290, .relatedProvision, "第二百九十条提供共同海损分摊一年时效与六年上限"⟩,
         ⟨statuteText291, .relatedProvision, "第二百九十一条提供海上保险赔偿二年时效"⟩,
         ⟨statuteText292, .relatedProvision, "第二百九十二条提供船舶油污损害三年时效与六年上限"⟩,
         ⟨statuteText293, .relatedProvision, "第二百九十三条提供时效中止与原因消除后的六个月期间"⟩,
         ⟨statuteText294, .relatedProvision, "第二百九十四条提供时效中断事由、申请扣船与重新计算"⟩]
      assumptions := ["期间以「日」为单位的 Nat 记录：一年记 365 日、六个月记 180 日，不处理闰年与大小月",
        "第二百八十四条第二款的「至届满不足九十日」以原时效届满日减当日不足 90 日表达；已届满与不足 90 日两个触发条件取析取",
        "第二百八十五条死亡请求的三年上限只适用于「因运输期间内的伤害而导致旅客离船后死亡」的分支；发生在运输期间的死亡直接自应当离船之日起二年",
        "第二百九十条与第二百九十二条的普通期间与最长上限统一取 min（届满日较早者）：普通期间未越过上限时普通期间优先，越过时上限优先",
        "第二百九十三条的「最后六个月」以年 365 日、六个月 180 日折算，按日索引的最后六个月窗口为 today < expiry 且 expiry ≤ today + 180，只取各日的日终快照（届满日日终已届满，日终快照下不再中止），不外推为届满日整日排除；最后一日另按分钟单列截止时刻：lastDayCutoffMinute = 1440（24:00），固定无节假日顺延、不区分有业务时间的提前截止，截止前（上午）发生的障碍仍可中止，截止后不再中止；中止后的期间为原因消除之日起满 180 日",
        "第二百九十四条对诉讼、仲裁与申请扣船的重新起算日取程序终结日，对提出履行请求与同意履行义务取中断日"]
      externalFacts := ["各请求权时效的起算日：交付或者应当交付之日、知道或者应当知道权利被侵害之日、应当离船之日、死亡之日、碰撞事故发生之日、连带支付损害赔偿之日、救助作业终止之日、共同海损理算结束之日、知道或者应当知道海上保险事故发生之日、损害发生之日、解决原赔偿请求之日",
        "海上货物运输的请求对象是承运人、实际承运人还是托运人、收货人或者运输单证持有人",
        "海上货物运输原时效届满日与追偿请求人解决原赔偿请求之日，原时效至届满是否不足九十日",
        "旅客死亡是否发生在运输期间，是否为运输期间内伤害导致的离船后死亡，旅客离船或者应当离船之日",
        "海洋污染损害发生之日与造成损害的事故发生之日",
        "是否存在不可抗力或者其他障碍致不能行使请求权，该障碍发生在时效期间最后六个月内的哪一日的哪一时刻（最后一日须区分截止时刻之前或之后，最后一日上午发生的障碍与截止后不等价），原因消除之日",
        "中断事由属于提出履行请求、提起诉讼、申请仲裁、同意履行义务还是申请扣船，中断日与有关程序终结之日",
        "船舶优先权的一年期限与第十四章时效中止中断的竞合情形（第 28 条第二款的特别例外）"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTimeBar
