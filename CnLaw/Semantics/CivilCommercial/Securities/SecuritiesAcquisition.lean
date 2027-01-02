import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》上市公司收购：5% 举牌、30% 要约与收购期限

2019 年 12 月 28 日第二次修订，2020 年 3 月 1 日施行。原文取自 `corpus/securities_law.md`。
覆盖第 62 至 77 条：收购方式、5% 与 1% 权益变动披露（第 63 条第 3 款的通知按“事实发生
的次日”相等判定）、要约收购触发与期限、部分要约超额承诺的按比例收购（第 65 条第 2 款，
整除时的比例等式与非整除的向下取整边界）、要约变更禁止、协议收购、30% 要约义务、
收购后锁定与报告。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅标准逻辑公理。
-/

namespace CnLaw.Semantics.SecuritiesAcquisition

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art62 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 62, "1"⟩
  quotation := "投资者可以采取要约收购、协议收购及其他合法方式收购上市公司。"

@[legal_source] def art63p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 63, "1"⟩
  quotation := "通过证券交易所的证券交易，投资者持有或者通过协议、其他安排与他人共同持有一个上市公司已发行的有表决权股份达到百分之五时，应当在该事实发生之日起三日内，向国务院证券监督管理机构、证券交易所作出书面报告，通知该上市公司，并予公告，在上述期限内不得再行买卖该上市公司的股票，但国务院证券监督管理机构规定的情形除外。"

@[legal_source] def art63p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 63, "2"⟩
  quotation := "投资者持有或者通过协议、其他安排与他人共同持有一个上市公司已发行的有表决权股份达到百分之五后，其所持该上市公司已发行的有表决权股份比例每增加或者减少百分之五，应当依照前款规定进行报告和公告，在该事实发生之日起至公告后三日内，不得再行买卖该上市公司的股票，但国务院证券监督管理机构规定的情形除外。"

@[legal_source] def art63p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 63, "3"⟩
  quotation := "投资者持有或者通过协议、其他安排与他人共同持有一个上市公司已发行的有表决权股份达到百分之五后，其所持该上市公司已发行的有表决权股份比例每增加或者减少百分之一，应当在该事实发生的次日通知该上市公司，并予公告。"

@[legal_source] def art63p4 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 63, "4"⟩
  quotation := "违反第一款、第二款规定买入上市公司有表决权的股份的，在买入后的三十六个月内，对该超过规定比例部分的股份不得行使表决权。"

@[legal_source] def art64 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 64, "1"⟩
  quotation := "依照前条规定所作的公告，应当包括下列内容：\n（一）持股人的名称、住所；\n（二）持有的股票的名称、数额；\n（三）持股达到法定比例或者持股增减变化达到法定比例的日期、增持股份的资金来源；\n（四）在上市公司中拥有有表决权的股份变动的时间及方式。"

@[legal_source] def art65p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 65, "1"⟩
  quotation := "通过证券交易所的证券交易，投资者持有或者通过协议、其他安排与他人共同持有一个上市公司已发行的有表决权股份达到百分之三十时，继续进行收购的，应当依法向该上市公司所有股东发出收购上市公司全部或者部分股份的要约。"

@[legal_source] def art65p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 65, "2"⟩
  quotation := "收购上市公司部分股份的要约应当约定，被收购公司股东承诺出售的股份数额超过预定收购的股份数额的，收购人按比例进行收购。"

@[legal_source] def art66 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 66, "1"⟩
  quotation := "依照前条规定发出收购要约，收购人必须公告上市公司收购报告书，并载明下列事项：\n（一）收购人的名称、住所；\n（二）收购人关于收购的决定；\n（三）被收购的上市公司名称；\n（四）收购目的；\n（五）收购股份的详细名称和预定收购的股份数额；\n（六）收购期限、收购价格；\n（七）收购所需资金额及资金保证；\n（八）公告上市公司收购报告书时持有被收购公司股份数占该公司已发行的股份总数的比例。"

@[legal_source] def art67 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 67, "1"⟩
  quotation := "收购要约约定的收购期限不得少于三十日，并不得超过六十日。"

@[legal_source] def art68 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 68, "1"⟩
  quotation := "在收购要约确定的承诺期限内，收购人不得撤销其收购要约。收购人需要变更收购要约的，应当及时公告，载明具体变更事项，且不得存在下列情形：\n（一）降低收购价格；\n（二）减少预定收购股份数额；\n（三）缩短收购期限；\n（四）国务院证券监督管理机构规定的其他情形。"

@[legal_source] def art69p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 69, "1"⟩
  quotation := "收购要约提出的各项收购条件，适用于被收购公司的所有股东。"

@[legal_source] def art69p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 69, "2"⟩
  quotation := "上市公司发行不同种类股份的，收购人可以针对不同种类股份提出不同的收购条件。"

@[legal_source] def art70 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 70, "1"⟩
  quotation := "采取要约收购方式的，收购人在收购期限内，不得卖出被收购公司的股票，也不得采取要约规定以外的形式和超出要约的条件买入被收购公司的股票。"

@[legal_source] def art71p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 71, "1"⟩
  quotation := "采取协议收购方式的，收购人可以依照法律、行政法规的规定同被收购公司的股东以协议方式进行股份转让。"

@[legal_source] def art71p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 71, "2"⟩
  quotation := "以协议方式收购上市公司时，达成协议后，收购人必须在三日内将该收购协议向国务院证券监督管理机构及证券交易所作出书面报告，并予公告。"

@[legal_source] def art71p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 71, "3"⟩
  quotation := "在公告前不得履行收购协议。"

@[legal_source] def art72 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 72, "1"⟩
  quotation := "采取协议收购方式的，协议双方可以临时委托证券登记结算机构保管协议转让的股票，并将资金存放于指定的银行。"

@[legal_source] def art73p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 73, "1"⟩
  quotation := "采取协议收购方式的，收购人收购或者通过协议、其他安排与他人共同收购一个上市公司已发行的有表决权股份达到百分之三十时，继续进行收购的，应当依法向该上市公司所有股东发出收购上市公司全部或者部分股份的要约。但是，按照国务院证券监督管理机构的规定免除发出要约的除外。"

@[legal_source] def art73p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 73, "2"⟩
  quotation := "收购人依照前款规定以要约方式收购上市公司股份，应当遵守本法第六十五条第二款、第六十六条至第七十条的规定。"

@[legal_source] def art74p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 74, "1"⟩
  quotation := "收购期限届满，被收购公司股权分布不符合证券交易所规定的上市交易要求的，该上市公司的股票应当由证券交易所依法终止上市交易；其余仍持有被收购公司股票的股东，有权向收购人以收购要约的同等条件出售其股票，收购人应当收购。"

@[legal_source] def art74p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 74, "2"⟩
  quotation := "收购行为完成后，被收购公司不再具备股份有限公司条件的，应当依法变更企业形式。"

@[legal_source] def art75 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 75, "1"⟩
  quotation := "在上市公司收购中，收购人持有的被收购的上市公司的股票，在收购行为完成后的十八个月内不得转让。"

@[legal_source] def art76p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 76, "1"⟩
  quotation := "收购行为完成后，收购人与被收购公司合并，并将该公司解散的，被解散公司的原有股票由收购人依法更换。"

@[legal_source] def art76p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 76, "2"⟩
  quotation := "收购行为完成后，收购人应当在十五日内将收购情况报告国务院证券监督管理机构和证券交易所，并予公告。"

@[legal_source] def art77p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 77, "1"⟩
  quotation := "国务院证券监督管理机构依照本法制定上市公司收购的具体办法。"

@[legal_source] def art77p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 77, "2"⟩
  quotation := "上市公司分立或者被其他公司合并，应当向国务院证券监督管理机构报告，并予公告。"


/-! ## 第 62 条 收购方式 -/

/-- 第 62 条：可以采取要约收购、协议收购及其他合法方式收购上市公司。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive AcquisitionMethod where
  | tenderOffer
  | agreement
  | otherLawful
  deriving DecidableEq

@[legal_model] def acquisitionMethodLawful : AcquisitionMethod → Bool
  | _ => true

theorem acquisitionMethodLawful_total (m : AcquisitionMethod) :
    acquisitionMethodLawful m = true := by
  cases m <;> rfl

@[legal_auxiliary "第 62 条三种收购方式的完整列举，用于计数与成员核验"]
def acquisitionMethods : List AcquisitionMethod :=
  [.tenderOffer, .agreement, .otherLawful]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem acquisitionMethods_length : acquisitionMethods.length = 3 := by decide

/-! ## 第 63 条 5% 与 1% 权益变动披露 - -/

/-- 持股比例达到给定百分比：`percent * total ≤ 100 * held`，含本数。 -/
@[legal_model] def atLeastPercent (percent held total : Nat) : Bool :=
  decide (percent * total ≤ 100 * held)

theorem atLeastPercent_iff (p h t : Nat) :
    atLeastPercent p h t = true ↔ p * t ≤ 100 * h := by
  simp [atLeastPercent, decide_eq_true_eq]

/-- 第 63 条第一款：持有已发行有表决权股份达到 5%。 -/
@[legal_model] def atLeastFivePercent (held total : Nat) : Bool :=
  atLeastPercent 5 held total

theorem atLeastFivePercent_iff (h t : Nat) :
    atLeastFivePercent h t = true ↔ 5 * t ≤ 100 * h := by
  simp [atLeastFivePercent, atLeastPercent, decide_eq_true_eq]

theorem five_percent_exact (t : Nat) :
    atLeastFivePercent t (20 * t) = true := by
  simp [atLeastFivePercent, atLeastPercent, decide_eq_true_eq]
  omega

/-- 达到 5% 后的报告、通知、公告义务。 -/
@[legal_model] def fivePercentReported (reachedFive reported notified announced : Bool) : Bool :=
  !reachedFive || (reported && notified && announced)

theorem fivePercentReported_iff (r p n a : Bool) :
    fivePercentReported r p n a = true ↔
      (r = false ∨ (p = true ∧ n = true ∧ a = true)) := by
  cases r <;> cases p <;> cases n <;> cases a <;> simp [fivePercentReported]

/-- 第 63 条第一款：自事实发生之日起三日内作出报告、通知、公告；在上述期限内不得再行
买卖。`factDay` 为持股变动事实发生之日，`actDay` 为报告、通知、公告作出之日；三日期限含
第三日，自事实发生日起算，故事前行为（`actDay < factDay`）不属于按期履行。 -/
@[legal_model] def withinThreeDays (factDay actDay : Nat) : Bool :=
  decide (factDay ≤ actDay ∧ actDay ≤ factDay + 3)

theorem withinThreeDays_iff (f a : Nat) :
    withinThreeDays f a = true ↔ f ≤ a ∧ a ≤ f + 3 := by
  simp [withinThreeDays, decide_eq_true_eq]

/-- 起算日下界：事实发生日以前作出的“报告、通知、公告”不能算作事实发生后的三日内履行。 -/
theorem withinThreeDays_before_fact_false (f a : Nat) (h : a < f) :
    withinThreeDays f a = false := by
  unfold withinThreeDays
  have hnot : ¬ (f ≤ a ∧ a ≤ f + 3) := by omega
  simp [hnot]

theorem three_day_boundary (f : Nat) :
    withinThreeDays f (f + 3) = true ∧ withinThreeDays f (f + 4) = false := by
  simp [withinThreeDays]

theorem three_day_boundary_witness :
    withinThreeDays 10 10 = true ∧ withinThreeDays 10 13 = true ∧
    withinThreeDays 10 14 = false ∧ withinThreeDays 10 9 = false := by decide

/-- 报告公告期限内不得再行买卖该公司股票。 -/
@[legal_model] def tradingBanDuringReport (inPeriod : Bool) (traded : Bool) : Bool :=
  !(inPeriod && traded)

theorem tradingBanDuringReport_iff (p t : Bool) :
    tradingBanDuringReport p t = true ↔ p = false ∨ t = false := by
  cases p <;> cases t <;> simp [tradingBanDuringReport]

/-- 持股增减幅度（绝对值）。 -/
@[legal_model] def holdingChange (oldHeld newHeld : Nat) : Nat :=
  if oldHeld ≤ newHeld then newHeld - oldHeld else oldHeld - newHeld

theorem holdingChange_increase (old new : Nat) (h : old ≤ new) :
    holdingChange old new = new - old := by
  simp [holdingChange, h]

theorem holdingChange_decrease (old new : Nat) (h : ¬ old ≤ new) :
    holdingChange old new = old - new := by
  simp [holdingChange, h]

/-- 第 63 条第二款：达到 5% 后，每增加或者减少 5% 应当报告和公告。 -/
@[legal_model] def fivePercentStepReached (oldHeld newHeld total : Nat) : Bool :=
  decide (5 * total ≤ 100 * holdingChange oldHeld newHeld)

theorem fivePercentStepReached_iff (o n t : Nat) :
    fivePercentStepReached o n t = true ↔
      5 * t ≤ 100 * holdingChange o n := by
  simp [fivePercentStepReached, decide_eq_true_eq]

/-- 第 63 条第三款：达到 5% 后，每增加或者减少 1%，应在事实发生的次日通知并公告。 -/
@[legal_model] def onePercentStepReached (oldHeld newHeld total : Nat) : Bool :=
  decide (total ≤ 100 * holdingChange oldHeld newHeld)

theorem onePercentStepReached_iff (o n t : Nat) :
    onePercentStepReached o n t = true ↔
      t ≤ 100 * holdingChange o n := by
  simp [onePercentStepReached, decide_eq_true_eq]

/-- 第 63 条第三款：达到 5% 后，每增加或者减少 1%，应当在事实发生的次日通知
该上市公司并予公告。“次日”按文义取事实发生日的下一日（`noticeDay = factDay + 1`），
不是“不超过次日”的期限：事实发生当日或者更早的通知不是本条的事后通知。
同条前两款规定“三日内”、第 76 条规定“十五日内”等期限上限，本款特意写“次日”，
故不采用将“次日”解释为期限上限的宽读法。 -/
@[legal_model] def notifiedNextDay (factDay noticeDay : Nat) : Bool :=
  decide (noticeDay = factDay + 1)

theorem notifiedNextDay_iff (f n : Nat) :
    notifiedNextDay f n = true ↔ n = f + 1 := by
  simp [notifiedNextDay, decide_eq_true_eq]

/-- 事实发生当日或更早的通知不合格：不能把事实发生前的行为当作本次变动的事后通知。 -/
theorem notified_before_fact_false (f n : Nat) (h : n ≤ f) :
    notifiedNextDay f n = false := by
  unfold notifiedNextDay
  have hne : n ≠ f + 1 := by omega
  rw [decide_eq_false_iff_not]
  exact hne

/-- 晚于次日的通知同样不合格。 -/
theorem notified_after_next_day_false (f n : Nat) (h : f + 1 < n) :
    notifiedNextDay f n = false := by
  unfold notifiedNextDay
  have hne : n ≠ f + 1 := by omega
  rw [decide_eq_false_iff_not]
  exact hne

theorem next_day_boundary (f : Nat) :
    notifiedNextDay f (f + 1) = true ∧
    notifiedNextDay f (f + 2) = false ∧
    notifiedNextDay f f = false := by
  simp [notifiedNextDay] <;> omega

/-- 评审所举边界：事实日 10、通知日 9 不合格；次日 11 合格，当日 10 与第 12 日不合格。 -/
theorem next_day_notice_10 :
    notifiedNextDay 10 11 = true ∧
    notifiedNextDay 10 10 = false ∧
    notifiedNextDay 10 9 = false ∧
    notifiedNextDay 10 12 = false := by decide

/-- 第 63 条第四款：违反第一、二款买入的股份，在买入后三十六个月内，
对超过规定比例部分的股份不得行使表决权。 -/
@[legal_model] def votingRightsSuspended (violation : Bool) (monthsSinceBuy : Nat) : Bool :=
  violation && decide (monthsSinceBuy ≤ 36)

theorem votingRightsSuspended_iff (v : Bool) (n : Nat) :
    votingRightsSuspended v n = true ↔ v = true ∧ n ≤ 36 := by
  cases v
  · simp [votingRightsSuspended]
  · simp [votingRightsSuspended, decide_eq_true_eq]

theorem voting_suspension_36_months_in :
    votingRightsSuspended true 36 = true ∧ votingRightsSuspended true 37 = false := by
  decide

/-- 超过规定比例部分的股份数：实际持有减去规定比例对应的上限。 -/
@[legal_model] def excessOverAllowed (held allowed : Nat) : Nat :=
  held - allowed

theorem excessOverAllowed_positive_iff (h a : Nat) :
    0 < excessOverAllowed h a ↔ a < h := by
  unfold excessOverAllowed
  omega

/-! ## 第 64 条 公告内容 - -/

/-- 第 64 条公告四项内容齐备。 -/
@[legal_auxiliary "第 64 条公告四项内容的清单，用于完备性核验"]
def art64ItemNames : List String :=
  ["持股人的名称、住所", "持有的股票的名称、数额", "持股达到法定比例或者持股增减变化达到法定比例的日期、增持股份的资金来源",
   "在上市公司中拥有有表决权的股份变动的时间及方式"]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem art64ItemCount : art64ItemNames.length = 4 := by decide

/-- 公告所列项目全部具备。 -/
@[legal_model] def announcementComplete (items : List Bool) : Bool :=
  items.all id

theorem announcementComplete_iff (xs : List Bool) :
    announcementComplete xs = true ↔ ∀ b ∈ xs, b = true := by
  simp [announcementComplete, List.all_eq_true]

/-! ## 第 65 条 30% 要约收购 - -/

/-- 第 65 条第一款：持有已发行有表决权股份达到 30% 后继续进行收购。 -/
@[legal_model] def atLeastThirtyPercent (held total : Nat) : Bool :=
  atLeastPercent 30 held total

theorem atLeastThirtyPercent_iff (h t : Nat) :
    atLeastThirtyPercent h t = true ↔ 30 * t ≤ 100 * h := by
  simp [atLeastThirtyPercent, atLeastPercent, decide_eq_true_eq]

theorem thirty_percent_exact (t : Nat) :
    atLeastThirtyPercent (3 * t) (10 * t) = true ∧
    atLeastThirtyPercent (30 * t) (100 * t) = true := by
  constructor <;> simp [atLeastThirtyPercent, atLeastPercent, decide_eq_true_eq] <;> omega

theorem thirty_percent_below :
    atLeastThirtyPercent 29 100 = false := by decide

@[legal_model] def mandatoryOfferRequired (reachedThirty continuing : Bool) : Bool :=
  reachedThirty && continuing

theorem mandatoryOfferRequired_iff (r c : Bool) :
    mandatoryOfferRequired r c = true ↔ r = true ∧ c = true := by
  simp [mandatoryOfferRequired]

/-- 第 65 条第二款：部分股份要约下，承诺出售的股份数额超过预定收购的股份数额的，
收购人按比例收购；未超过预定数量的，收购人应按要约条件收购股东承诺出售的全部股份。
`planned` 为预定收购数量，`tendered` 为某一股东承诺出售数量，`totalTendered` 为承诺
出售股份总数。模型分两支：
- 未超额（`0 < totalTendered ≤ planned`）：收购人全部收购，分配额等于该股东承诺出售数
  `tendered`（`proRata_non_oversubscribed_exact`）；
- 超额（`0 < planned < totalTendered`）：按整数交叉相乘比例
  `planned * tendered / totalTendered` 向下取整计算该股东可获分配的整数股份；非整除时
  零碎尾股如何分配，法条未规定，不在本模型裁断范围（`proRata_floor_bounds` 与
  `proRata_non_divisible_boundary` 均带 `planned < totalTendered` 前提）。 -/
@[legal_model] def proRataAllocation (planned tendered totalTendered : Nat) : Nat :=
  if totalTendered = 0 then 0
  else if totalTendered ≤ planned then tendered
  else planned * tendered / totalTendered

theorem proRata_le_planned (planned tendered total : Nat) (hT : 0 < total)
    (h : tendered ≤ total) : proRataAllocation planned tendered total ≤ planned := by
  have hne : total ≠ 0 := by omega
  unfold proRataAllocation
  rw [ite_eq_right hne]
  by_cases hle : total ≤ planned
  · rw [ite_eq_left hle]
    omega
  · rw [ite_eq_right hle]
    have hm : planned * tendered ≤ total * planned := by
      rw [Nat.mul_comm total planned]
      exact Nat.mul_le_mul_left planned h
    exact Nat.div_le_of_le_mul hm

/-- 第 65 条第二款未超额分支：承诺出售总数不超过预定收购数量的，该股东承诺出售的股份
全额获收购，分配额精确等于其承诺量 `tendered`。 -/
theorem proRata_non_oversubscribed_exact (planned tendered total : Nat)
    (hT : 0 < total) (h : total ≤ planned) :
    proRataAllocation planned tendered total = tendered := by
  have hne : total ≠ 0 := by omega
  unfold proRataAllocation
  rw [ite_eq_right hne, ite_eq_left h]

theorem proRata_ge_tendered_when_not_oversubscribed (planned tendered total : Nat)
    (hT : 0 < total) (h : total ≤ planned) :
    tendered ≤ proRataAllocation planned tendered total := by
  rw [proRata_non_oversubscribed_exact planned tendered total hT h]
  exact Nat.le_refl tendered

theorem proRata_zero_total (planned tendered : Nat) :
    proRataAllocation planned tendered 0 = 0 := rfl

/-- 评审所举未超额算例：预定收购 100 股、承诺出售总数 50 股、该股东承诺 20 股，
分配额为 20 股（全额收购其承诺量，而非 `100 * 20 / 50 = 40`）。 -/
theorem proRata_not_oversubscribed_example :
    proRataAllocation 100 20 50 = 20 := by decide

theorem proRata_all_tendered_example :
    proRataAllocation 100 100 100 = 100 := by decide

/-- 超额承诺分支（`0 < planned < total`）整数向下取整的普适边界：分配额乘总量不超过预定
量乘承诺量，且预定量乘承诺量严格小于（分配额 + 1）乘总量。 -/
theorem proRata_floor_bounds (planned tendered total : Nat) (hT : 0 < total)
    (hov : planned < total) :
    proRataAllocation planned tendered total * total ≤ planned * tendered ∧
    planned * tendered < total * (proRataAllocation planned tendered total + 1) := by
  have hne : total ≠ 0 := by omega
  have hle : ¬ total ≤ planned := by omega
  simp only [proRataAllocation, ite_eq_right hne, ite_eq_right hle]
  constructor
  · exact Nat.div_mul_le_self (planned * tendered) total
  · exact Nat.lt_mul_div_succ (planned * tendered) hT

/-- 超额承诺分支的带余除法恒等式：分配额乘总量加余数等于预定量乘承诺量；余数小于总量。 -/
theorem proRata_division_algorithm (planned tendered total : Nat) (hT : 0 < total)
    (hov : planned < total) :
    proRataAllocation planned tendered total * total + (planned * tendered) % total =
      planned * tendered := by
  have hne : total ≠ 0 := by omega
  have hle : ¬ total ≤ planned := by omega
  simp only [proRataAllocation, ite_eq_right hne, ite_eq_right hle]
  rw [Nat.mul_comm ((planned * tendered) / total) total]
  exact Nat.div_add_mod (planned * tendered) total

/-- 第 65 条第二款超额承诺分支（`0 < planned < total` 且 `tendered ≤ total`）的整除情形：
按比例分配额乘承诺总量恰好等于预定量乘该股东的承诺量。 -/
theorem proRata_oversubscribed_exact (planned tendered total : Nat)
    (_hp : 0 < planned) (hov : planned < total) (_ht : tendered ≤ total)
    (hdiv : total ∣ planned * tendered) :
    proRataAllocation planned tendered total * total = planned * tendered := by
  have hne : total ≠ 0 := by omega
  have hle : ¬ total ≤ planned := by omega
  simp only [proRataAllocation, ite_eq_right hne, ite_eq_right hle]
  exact Nat.div_mul_cancel hdiv

/-- 第 65 条第二款超额承诺分支的非整除边界：向下取整后，
`分配额 * 总量 < 预定量 * 承诺量 < (分配额 + 1) * 总量`。
预定量乘承诺量与分配额乘总量之差为整数除法余数，除以总量后对应不足一股的比例份额。
本款未规定尾股最终如何分配，留待模型外确定。 -/
theorem proRata_non_divisible_boundary (planned tendered total : Nat)
    (hT : 0 < total) (hov : planned < total) (hnd : ¬ total ∣ planned * tendered) :
    proRataAllocation planned tendered total * total < planned * tendered ∧
    planned * tendered < total * (proRataAllocation planned tendered total + 1) := by
  have hne : total ≠ 0 := by omega
  have hdecomp := proRata_division_algorithm planned tendered total hT hov
  have hmodlt : (planned * tendered) % total < total := Nat.mod_lt _ hT
  have hmodne : (planned * tendered) % total ≠ 0 := by
    intro h0
    exact hnd (Nat.dvd_of_mod_eq_zero h0)
  have hpos : 0 < (planned * tendered) % total := Nat.pos_of_ne_zero hmodne
  constructor
  · omega
  · exact (proRata_floor_bounds planned tendered total hT hov).2

/-- 评审所举算例：预定 60、承诺总量 120、该股东承诺 40，应得 20，
且 `20 * 120 = 60 * 40`。 -/
theorem proRata_60_40_120 :
    proRataAllocation 60 40 120 = 20 ∧
    proRataAllocation 60 40 120 * 120 = 60 * 40 := by decide

/-- 非整除算例：预定 60 股、承诺总量 130 股、该股东承诺 40 股。
`60 * 40 = 2400 = 18 * 130 + 60`，整数余数 60 对应 `60/130 = 6/13` 股。
该股东的精确比例份额为 18 又 6/13 股，向下取整得 18 股。尾股最终如何分配留待模型外确定。 -/
theorem proRata_non_divisible_example :
    proRataAllocation 60 40 130 = 18 ∧
    proRataAllocation 60 40 130 * 130 = 2340 ∧
    2340 < 60 * 40 ∧ 60 * 40 < 130 * (proRataAllocation 60 40 130 + 1) := by decide

/-! ## 第 67 条 收购期限 - -/

/-- 第 67 条：收购要约约定的收购期限不得少于三十日，并不得超过六十日。 -/
@[legal_model] def offerPeriodValid (days : Nat) : Bool :=
  decide (30 ≤ days ∧ days ≤ 60)

theorem offerPeriodValid_iff (d : Nat) :
    offerPeriodValid d = true ↔ 30 ≤ d ∧ d ≤ 60 := by
  simp [offerPeriodValid, decide_eq_true_eq]

theorem offer_period_boundaries :
    offerPeriodValid 29 = false ∧ offerPeriodValid 30 = true ∧
    offerPeriodValid 60 = true ∧ offerPeriodValid 61 = false := by decide

/-! ## 第 68 条 要约的撤销与变更 - -/

/-- 第 68 条：承诺期限内不得撤销收购要约；变更不得降低价格、减少预定股份、
缩短期限，也不得存在证监会规定的其他情形。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive OfferChange where
  | reducePrice
  | reduceShares
  | shortenPeriod
  | otherCsrc
  deriving DecidableEq

@[legal_model] def offerChangeForbidden : OfferChange → Bool
  | _ => true

theorem offerChangeForbidden_total (c : OfferChange) :
    offerChangeForbidden c = true := by
  cases c <;> rfl

@[legal_auxiliary "第 68 条禁止的四类要约变更，用于计数与成员核验"]
def forbiddenOfferChanges : List OfferChange :=
  [.reducePrice, .reduceShares, .shortenPeriod, .otherCsrc]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem forbiddenOfferChanges_length : forbiddenOfferChanges.length = 4 := by decide

theorem offerChangeListBarred (c : OfferChange) (cs : List OfferChange) :
    ((c :: cs).all (fun x => !offerChangeForbidden x)) = false := by
  cases c <;> simp [offerChangeForbidden]

/-- 承诺期限内收购要约不得撤销。 -/
@[legal_model] def revocationAllowed (withinCommitmentPeriod : Bool) : Bool :=
  !withinCommitmentPeriod

theorem revocationAllowed_iff (w : Bool) :
    revocationAllowed w = true ↔ w = false := by
  cases w <;> simp [revocationAllowed]

/-! ## 第 69、70 条 要约条件与要约期内交易禁止 - -/

/-- 第 69 条第一款：收购要约提出的各项收购条件，适用于被收购公司的所有股东；
不同种类股份可提出不同条件（第二款）。 -/
@[legal_model] def offerConditionsEqual (sameShareClass : Bool) (conditionsEqual : Bool) : Bool :=
  !sameShareClass || conditionsEqual

theorem offerConditionsEqual_iff (s c : Bool) :
    offerConditionsEqual s c = true ↔ (s = true → c = true) := by
  cases s <;> cases c <;> simp [offerConditionsEqual]

/-- 第 70 条：要约收购的收购人在收购期限内，不得卖出被收购公司的股票，
也不得采取要约规定以外的形式和超出要约的条件买入。 -/
@[legal_model] def offerPeriodTradingLawful (sellingTarget : Bool) (outsideOffer : Bool) : Bool :=
  !sellingTarget && !outsideOffer

theorem offerPeriodTradingLawful_iff (s o : Bool) :
    offerPeriodTradingLawful s o = true ↔ s = false ∧ o = false := by
  cases s <;> cases o <;> simp [offerPeriodTradingLawful]

/-! ## 第 71 条 协议收购 - -/

/-- 第 71 条第二款：达成协议后，收购人必须在三日内将收购协议作出书面报告并公告。 -/
@[legal_model] def agreementReportRequired (agreementReached : Bool) (reported : Bool) : Bool :=
  !agreementReached || reported

theorem agreementReportRequired_iff (r p : Bool) :
    agreementReportRequired r p = true ↔ (r = true → p = true) := by
  cases r <;> cases p <;> simp [agreementReportRequired]

/-- 第 71 条第三款：公告前不得履行收购协议。 -/
@[legal_model] def agreementPerformable (announced : Bool) : Bool := announced

theorem agreementPerformable_iff (a : Bool) :
    agreementPerformable a = true ↔ a = true := Iff.rfl

/-! ## 第 73 条 协议收购触发要约义务 - -/

/-- 第 73 条：以协议方式收购（或与他人共同收购）达到已发行有表决权股份 30% 后，
继续进行收购的，应当依法发出收购要约；证监会规定免除的除外。 -/
@[legal_model] def agreementOfferRequired (reachedThirty continuing exempt : Bool) : Bool :=
  reachedThirty && continuing && !exempt

theorem agreementOfferRequired_iff (r c e : Bool) :
    agreementOfferRequired r c e = true ↔
      r = true ∧ c = true ∧ e = false := by
  simp [agreementOfferRequired, and_assoc]

/-! ## 第 74、75、76 条 收购后果、锁定与报告 - -/

/-- 第 74 条：收购期限届满，被收购公司股权分布不符合上市交易要求的，
股票由证券交易所依法终止上市交易；其余股东有权按同等条件向收购人出售，收购人应当收购。 -/
@[legal_model] def remainingShareholdersPutRight (distributionFailed : Bool) : Bool :=
  distributionFailed

theorem remainingShareholdersPutRight_iff (d : Bool) :
    remainingShareholdersPutRight d = true ↔ d = true := Iff.rfl

/-- 第 75 条：收购人持有的被收购公司股票，在收购行为完成后十八个月内不得转让。 -/
@[legal_model] def acquisitionLockupValid (monthsAfterCompletion : Nat) : Bool :=
  decide (18 < monthsAfterCompletion)

theorem acquisitionLockupValid_iff (m : Nat) :
    acquisitionLockupValid m = true ↔ 18 < m := by
  simp [acquisitionLockupValid, decide_eq_true_eq]

theorem acquisition_lockup_boundaries :
    acquisitionLockupValid 18 = false ∧ acquisitionLockupValid 19 = true := by decide

/-- 第 76 条第二款：收购行为完成后，收购人应当在十五日内将收购情况报告并公告。
`completionDay` 为收购行为完成之日，`reportDay` 为报告、公告作出之日；十五日期限自
收购完成之日起算，事后报告不含事前行为（`reportDay < completionDay` 不合格）。 -/
@[legal_model] def completionReportTimely (completionDay reportDay : Nat) : Bool :=
  decide (completionDay ≤ reportDay ∧ reportDay ≤ completionDay + 15)

theorem completionReportTimely_iff (c r : Nat) :
    completionReportTimely c r = true ↔ c ≤ r ∧ r ≤ c + 15 := by
  simp [completionReportTimely, decide_eq_true_eq]

/-- 起算日下界：收购完成日以前作出的报告、公告不能算作收购完成后的十五日内履行。 -/
theorem completion_report_before_completion_false (c r : Nat) (h : r < c) :
    completionReportTimely c r = false := by
  unfold completionReportTimely
  have hnot : ¬ (c ≤ r ∧ r ≤ c + 15) := by omega
  simp [hnot]

theorem completion_report_15_day_boundary (c : Nat) :
    completionReportTimely c (c + 15) = true ∧
    completionReportTimely c (c + 16) = false := by
  simp [completionReportTimely]

theorem completion_report_boundary_witness :
    completionReportTimely 10 25 = true ∧ completionReportTimely 10 26 = false ∧
    completionReportTimely 10 5 = false := by decide

/-! ## 法源与模型登记 -/

@[legal_model] def moduleJudgments :=
  (
   acquisitionMethodLawful,
   atLeastPercent,
   atLeastFivePercent,
   fivePercentReported,
   withinThreeDays,
   tradingBanDuringReport,
   holdingChange,
   fivePercentStepReached,
   onePercentStepReached,
   notifiedNextDay,
   votingRightsSuspended,
   excessOverAllowed,
   announcementComplete,
   atLeastThirtyPercent,
   mandatoryOfferRequired,
   proRataAllocation,
   offerPeriodValid,
   offerChangeForbidden,
   revocationAllowed,
   offerConditionsEqual,
   offerPeriodTradingLawful,
   agreementReportRequired,
   agreementPerformable,
   agreementOfferRequired,
   remainingShareholdersPutRight,
   acquisitionLockupValid,
   completionReportTimely)

@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art65p1
      methods := [.literal, .systematic]
      supporting :=
        [⟨art63p1, .relatedProvision, "第六十三条第一款：持有已发行有表决权股份达到 5% 的报告公告义务。"⟩,
         ⟨art63p2, .relatedProvision, "第六十三条第二款：每增减 5% 的报告公告义务。"⟩,
         ⟨art63p3, .relatedProvision, "第六十三条第三款：达到 5% 后每增减 1%，应当在事实发生的次日通知并公告。“次日”按文义取事实发生日的下一日（通知日 = 事实日 + 1），事前与当日通知不合格。"⟩,
         ⟨art65p2, .relatedProvision, "第六十五条第二款：部分要约承诺出售的股份数额超过预定收购的股份数额的，收购人按比例进行收购；整除时分配额乘总量等于预定量乘承诺量，非整除按整数向下取整并保留尾股边界；承诺出售总数未超过预定收购数量的，收购人全额收购，分配额等于该股东承诺出售数量。"⟩,
         ⟨art67, .relatedProvision, "第六十七条：收购期限三十日至六十日。"⟩,
         ⟨art73p1, .relatedProvision, "第七十三条：协议收购达到 30% 后继续收购同样触发要约义务。"⟩]
      conclusion := "持股达到 5% 后每增减 1% 的，应当在事实发生的次日通知该上市公司并公告（通知日等于事实日的下一日，事前通知不合格）；达到 5% 后三日内报告、通知、公告的期限自事实发生之日起算，收购完成后十五日内报告、公告的期限自收购完成之日起算，事前行为均不合格；通过证券交易所的证券交易持有已发行有表决权股份达到 30% 继续收购的，应当依法向所有股东发出收购全部或者部分股份的要约；部分要约承诺出售超过预定数量的，按比例收购，整除时分配额乘总量等于预定量乘承诺量，非整除向下取整、尾股分配不在本模型裁断范围；承诺出售总数未超过预定收购数量的，按要约条件全额收购该股东承诺出售的股份。"
      scopeNote := "本模型登记两类不同适用范围：第 63 条第 3 款只适用于持股达到 5% 后每增加或者减少 1% 的次日通知与公告（notifiedNextDay 是次日相等，不是期限上限）；第 65 条只适用于要约收购触发与部分要约承诺的收购数量分配（proRataAllocation：未超额分支全额收购 tendered，超额分支按比例向下取整）。二者适用条件不同，第 65 条的比例分配不减免第 63 条第 3 款的次日通知义务；模型不判断持股比例、交易日与公告效力的事实认定。"
      assumptions := ["持股数量与已发行有表决权股份总数作为外部事实输入；比例以整数交叉相乘比较。",
        "通知日与事实发生日按整数日输入；第 63 条第三款按文义取次日相等（通知日 = 事实日 + 1）；第 63 条第一款三日期间、第 76 条第二款十五日期间均自各该事实发生或行为完成之日起算，含最后一日，事前行为不合格。",
        "第 65 条第二款：承诺出售总数不超过预定收购数量时全额收购、分配额等于股东承诺出售数量；超过预定数量时按比例分配以整数向下取整，非整除余数（尾股）的分配法条未规定，不在本模型裁断范围。"]
      externalFacts := ["实际持股数量、已发行有表决权股份总数、是否继续收购。",
        "第 63 条第三款的事实发生日、通知日。",
        "第 65 条第二款的预定收购数量、承诺出售总数、各股东承诺出售数量及尾股分配规则。"] }
    moduleJudgments
end CnLaw.Semantics.SecuritiesAcquisition
