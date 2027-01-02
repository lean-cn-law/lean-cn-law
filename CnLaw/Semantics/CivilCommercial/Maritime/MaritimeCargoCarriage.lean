import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage — 海上货物运输合同

来源：`corpus/maritime_law.md` 第四章（第四十三至七十二条，2025-10-28 修订本，
2026-05-01 施行）。本模块覆盖前三节：一般规定（第四十三至四十六条）、承运人的
责任（第四十七至六十六条）、托运人的责任（第六十七至七十二条）；第四节至第八节
（运输单证、电子运输记录、货物交付、变更解除、多式联运）由 `MaritimeCargoDocuments`
承接，不在本模块。

## 三处核心规则

**一、第五十七条的双轨限额取高**。第一款把赔偿限额写成两条轨道：每件（或者其他
货运单位）666.67 计算单位，或者每千克毛重 2 计算单位，**以其中赔偿限额较高的为准**。
本模块把计算单位按「百分之一计算单位」的整数记录，故每件 66667、每千克 200；两条
轨道分别记作 `pieceTrack`、`weightTrack`，限额即二者之 max（`cargoLimit`）。给定每件
毛重 d 千克与件数 n，限额为 `n × max 66667 (200·d)`，临界条件 `200·d = 66667` 在
整数千克上落在 333 与 334 之间——每件 333 千克及以下件数轨更高，334 千克及以上毛
重轨更高，且该结论与件数无关。第二款给出集装箱件数认定规则（提单载明按载明件数，
未载明每一装运器具视为一件），第三款把不属于承运人所有或非承运人提供的装运器具
本身算作一件。第二款使同一箱货的限额随「是否载明件数」成倍变动。

**二、第六十五条的总额封顶与合成顺序**。第六十五条只给一句上限：「赔偿总额不得
超过本法第五十七条或者第五十八条规定的限额」。它是**请求人一侧**的总上限，与
第六十四条承运人及实际承运人之间连带责任（责任主体一侧）并存不矛盾。本模块并
列建模两种合成顺序：`totalCapLast`（逐请求人先受第五十七条限额约束，最后对全体
请求总额封顶）与 `totalCapFirst`（先把总请求额封顶，再逐请求人适用限额），并证明
前者恒不超过后者、且在两名请求人各自请求满额时严格小于后者（= 2 × 限额），只有
前者满足第六十五条「赔偿总额不得超过……限额」。第六十五条未规定总限额在多个请
求人之间如何分配（没有按比例规则），本模块把它证成解释空白
（`cap_does_not_determine_allocation`）。

**三、责任期间与免责事由**。第四十七条按装运方式分野：集装箱装运自装货港接收
时起至卸货港交付时止，非集装箱装运自装上船时起至卸下船时止；两者在「装船前」
时点上的判定不同。第二款允许承运人就非集装箱装运的货物在装船前、卸船后另订
协议（扩张期间）。第五十二条第一款的免责事由列举十二项，第十二项是「非由于……
过错造成的其他原因」的一般无过错条款，不是「法律、行政法规规定的其他原因」的
授权式兜底，故列举在形式上封闭、在实质上由无过错标准半开放；第二款把第一项（航
海过失）与第二项（火灾）从国内海上货物运输中剔除；第三款把举证责任放在承运人
一侧，惟火灾除外。第一项只列受雇人过错而**没有**「承运人本人的过错除外」但书，
第二项有——这一不对称由 `only_fire_has_carrier_fault_exception` 证出。

## 建模口径

1. 金额一律以整数记录：计算单位以「百分之一计算单位」（0.01 SDR）为单位；人民币
   换算复用 `MaritimeCore.sdrToRmbFen` 后再整除 100（向下取整），舍入口径写在
   `cargoLimitRmbFen` 的注释里。
2. 「件数」与「毛重」是两个独立的自然数通道；件数认定（第二款规定）单独由
   `containerPieces` 给出。
3. 「行为标准」（妥善、谨慎、合理、适航状态等）不进入量化模型，属外部事实；本模
   块只建模可判定的时点、枚举与算术结构。
4. 第六十五条的总额封顶只按第五十七条的货物限额建模；第五十八条的迟延限额通过
   `cargoOrDelayLimit` 给出其数值后同样作为 cap 传入。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、一般规定（第四十三至四十六条） -/

/-- 第四十三条：海上货物运输合同是承运人收取运费，负责将货物经海路由一港运至另一港
的合同。两要件并列：收取运费 ∧ 经海路运送。 -/
@[legal_model]
def carriageContractOk (freight routeSea : Bool) : Bool :=
  freight && routeSea

/-- 第四十三条的两要件同时具备才构成海上货物运输合同。 -/
theorem contract_needs_both (freight routeSea : Bool) :
    carriageContractOk freight routeSea = true ↔ freight = true ∧ routeSea = true := by
  simp [carriageContractOk]

/-- 第四十三条明列本章同时覆盖国际海上货物运输合同与中华人民共和国港口之间的国内
海上货物运输合同。 -/
@[legal_model]
def chapterScopeIncludes (_domestic : Bool) : Bool := true

/-- 国际运输与国内港口间运输都在本章范围之内。 -/
theorem domestic_and_international_in_scope :
    chapterScopeIncludes true = true ∧ chapterScopeIncludes false = true := ⟨rfl, rfl⟩

/-- 第四十四条第五项：货物包括活动物和由托运人提供的用于集装货物的集装箱、货盘、
车辆或者类似的装运器具。 -/
@[legal_model]
def goodsIncludes (liveAnimal shipperAppliance : Bool) : Bool :=
  liveAnimal || shipperAppliance

/-- 活动物与托运人提供的装运器具都属于「货物」。 -/
theorem goods_include_live_animals_and_appliances :
    goodsIncludes true false = true ∧ goodsIncludes false true = true := ⟨rfl, rfl⟩

/-- 第四十五条：违反本章规定的合同条款、提单条款以及将货物保险利益转让给承运人的
条款无效；有效性只取决于该条款自身是否违反本章。 -/
@[legal_model]
def violatingTermVoid (violatesChapter : Bool) : Bool := violatesChapter

/-- 第四十五条的分性：条款效力逐条判定，一个条款无效不外溢到同合同的其他条款。 -/
@[legal_model]
def effectiveTerms (terms : List Bool) : List Bool :=
  terms.map fun v => !v

/-- 第四十五条「不影响其他条款效力」：列表逐项取反，任一位置的效力只依赖自身。 -/
theorem void_term_separable (v : Bool) (rest : List Bool) :
    effectiveTerms (v :: rest) = (!v) :: effectiveTerms rest := rfl

/-- 第四十五条与第四十六条的合成：承运人责任是下界——约定只能加重，不能减损；约定
数额与法定数额取较大者（`liabilityFloor`）。 -/
@[legal_model]
def liabilityFloor (statutory agreed : Nat) : Nat := max statutory agreed

/-- 约定责任不得低于法定责任。 -/
theorem agreed_liability_cannot_fall_below_statute (statutory agreed : Nat) :
    statutory ≤ liabilityFloor statutory agreed := Nat.le_max_left statutory agreed

/-! ## 二、承运人的责任期间（第四十七条） -/

/-- 第四十七条按装运方式的二分：集装箱装运与非集装箱装运。 -/
@[legal_auxiliary "第四十七条两种责任期间分类的枚举载体，本身不作出法律判断"]
inductive Packing where
  /-- 集装箱装运。 -/
  | container
  /-- 非集装箱装运。 -/
  | nonContainer
  deriving DecidableEq, Repr

/-- 第四十七条第一款的责任期间端点（起、止两个时点）。
集装箱：自装货港接收货物时起至卸货港交付货物时止；
非集装箱：自装上船时起至卸下船时止。 -/
@[legal_model]
def liabilityPeriod (p : Packing) (received onBoard delivered discharged : Nat) : Nat × Nat :=
  match p with
  | .container => (received, delivered)
  | .nonContainer => (onBoard, discharged)

/-- 集装箱装运的责任期间为「接收 → 交付」。 -/
theorem container_period_from_receipt_to_delivery (r o d e : Nat) :
    liabilityPeriod .container r o d e = (r, d) := rfl

/-- 非集装箱装运的责任期间为「装船 → 卸船」。 -/
theorem noncontainer_period_from_loading_to_discharge (r o d e : Nat) :
    liabilityPeriod .nonContainer r o d e = (o, e) := rfl

/-- 责任期间内的判定：起止端点皆含（法条用「自……时起至……时止」）。 -/
@[legal_model]
def inLiabilityPeriod (p : Packing) (received onBoard delivered discharged day : Nat) : Bool :=
  decide ((liabilityPeriod p received onBoard delivered discharged).1 ≤ day ∧
    day ≤ (liabilityPeriod p received onBoard delivered discharged).2)

/-- 第四十七条第一款的离散反例：接收 0、装船 10、交付 20、卸船 30，取装船前时点 5。
集装箱装运把该时点纳入责任期间（收货 0 至交货 20），非集装箱装运把它排除（装船 10
起算）——同一时点两种装运方式的判定相反。 -/
theorem period_depends_on_packing :
    inLiabilityPeriod .container 0 10 20 30 5 = true ∧
      inLiabilityPeriod .nonContainer 0 10 20 30 5 = false := by
  constructor <;> decide

/-- 第四十七条第二款：非集装箱装运的货物，承运人可以就装船前、卸船后所承担的责任
另行达成协议（此处把协议建模为把责任期间扩张至「接收 → 交付」）。 -/
@[legal_model]
def periodWithAgreement (p : Packing) (received onBoard delivered discharged : Nat)
    (agreed : Bool) : Nat × Nat :=
  match p, agreed with
  | .container, _ => (received, delivered)
  | .nonContainer, false => (onBoard, discharged)
  | .nonContainer, true => (received, delivered)

/-- 有协议时，非集装箱装运的责任期间扩张为「接收 → 交付」。 -/
theorem agreement_expands_noncontainer (r o d e : Nat) :
    periodWithAgreement .nonContainer r o d e true = (r, d) := rfl

/-! ## 三、适航、绕航与迟延（第四十八至五十一条） -/

/-- 第四十八条的时点三分：开航前、开航当时、航程中。 -/
@[legal_auxiliary "第四十八条适航义务时点的枚举载体，本身不作出法律判断"]
inductive DiligencePhase where
  /-- 开航前。 -/
  | beforeDeparture
  /-- 开航当时。 -/
  | atDeparture
  /-- 航程中。 -/
  | duringVoyage
  deriving DecidableEq, Repr

/-- 第四十八条：国际与国内运输都须在开航前和开航当时谨慎处理使船舶适航；航程中的
该项义务仅国内海上货物运输的承运人承担（第二款）。 -/
@[legal_model]
def dueDiligenceRequired (domestic : Bool) (phase : DiligencePhase) : Bool :=
  match phase with
  | .beforeDeparture => true
  | .atDeparture => true
  | .duringVoyage => domestic

/-- 开航前与开航当时，无论国内或国际运输都要尽谨慎处理义务。 -/
theorem due_diligence_before_and_at_departure (domestic : Bool) :
    dueDiligenceRequired domestic .beforeDeparture = true ∧
      dueDiligenceRequired domestic .atDeparture = true := ⟨rfl, rfl⟩

/-- 航程中的适航义务只落在国内海上货物运输的承运人身上。 -/
theorem during_voyage_only_domestic :
    dueDiligenceRequired false .duringVoyage = false ∧
      dueDiligenceRequired true .duringVoyage = true := ⟨rfl, rfl⟩

/-- 第五十条第二款：为救助或者企图救助人命或者财产而发生的绕航，或者其他合理绕航，
不属于违反航线义务。 -/
@[legal_model]
def deviationExcused (rescueAttempt reasonable : Bool) : Bool :=
  rescueAttempt || reasonable

/-- 救助绕航一律不违反航线义务。 -/
theorem rescue_deviation_excused (reasonable : Bool) :
    deviationExcused true reasonable = true := by simp [deviationExcused]

/-- 第五十一条第一款：国际运输以「明确约定的期限 + 约定的卸货港」为迟延判据；国内
运输以「合理期限」为迟延判据。 -/
@[legal_model]
def delayEstablished (domestic : Bool) (explicitDeadline missed : Bool)
    (reasonablePeriodLapsed : Bool) : Bool :=
  (explicitDeadline && missed) || (domestic && reasonablePeriodLapsed)

/-- 国际运输没有约定明确期限时，不因合理期间经过而成立迟延。 -/
theorem delay_international_requires_missed_explicit_deadline (reasonablePeriodLapsed : Bool) :
    delayEstablished false false false reasonablePeriodLapsed = false := by
  simp [delayEstablished]

/-- 第五十一条第三款：期限届满六十日内未交付，请求人可认为货物已经灭失。复用
MaritimeCore 的期间代数（`periodElapsed` 的「满」判据）。 -/
@[legal_model]
def deemedLost (deadline deliveryDay : Nat) : Bool :=
  periodElapsed deadline 60 deliveryDay

/-- 届满六十日当日即视为灭失。 -/
theorem deemed_lost_at_sixty_days (deadline : Nat) :
    deemedLost deadline (deadline + 60) = true := by
  unfold deemedLost
  exact period_boundary deadline 60

/-- 六十日届满之前不视为灭失。 -/
theorem deemed_lost_before_sixty_days (deadline deliveryDay : Nat)
    (h : deliveryDay < deadline + 60) : deemedLost deadline deliveryDay = false := by
  unfold deemedLost
  exact period_not_elapsed_before deadline 60 deliveryDay h

/-! ## 四、承运人的免责事由（第五十二至五十五条） -/

/-- 第五十二条第一款十二项免责事由的枚举载体。 -/
@[legal_auxiliary "第五十二条第一款十二项免责事由的枚举载体，本身不作出法律判断"]
inductive ExemptCause where
  /-- 第一项：船长、船员、引航员或者承运人的其他受雇人在驾驶船舶或者管理船舶中的过错。 -/
  | nauticalFault
  /-- 第二项：船上火灾（承运人本人过错除外）。 -/
  | fire
  /-- 第三项：天灾，海上或者与海相通的可航水域的危险或者意外事故。 -/
  | actOfGod
  /-- 第四项：战争或者武装冲突、海盗或者恐怖活动。 -/
  | warPiracyTerror
  /-- 第五项：政府或者主管部门的行为、检疫限制，或者符合条件的司法扣押。 -/
  | governmentDetention
  /-- 第六项：罢工、停工或者劳动受到限制。 -/
  | strike
  /-- 第七项：救助、企图救助人命或者财产。 -/
  | salvage
  /-- 第八项：托运人、货物所有人、收货人或者他们的受雇人、代理人的行为。 -/
  | shipperAct
  /-- 第九项：货物的自然特性或者固有缺陷。 -/
  | inherentVice
  /-- 第十项：货物包装不当或者标志欠缺、不清。 -/
  | badPacking
  /-- 第十一项：经谨慎处理仍不能发现的船舶潜在缺陷。 -/
  | latentDefect
  /-- 第十二项：非由于承运人、实际承运人或者其受雇人、代理人的过错造成的其他原因。 -/
  | otherNoFault
  deriving DecidableEq, Repr

/-- 十二项免责事由的穷尽列举。 -/
@[legal_model]
def exemptCauses : List ExemptCause :=
  [.nauticalFault, .fire, .actOfGod, .warPiracyTerror, .governmentDetention, .strike,
   .salvage, .shipperAct, .inherentVice, .badPacking, .latentDefect, .otherNoFault]

/-- 列举的项数。 -/
@[legal_model]
def exemptionListLength : Nat := 12

/-- 第五十二条第一款是十二项封闭列举。 -/
theorem exemption_list_has_twelve :
    exemptCauses.length = 12 ∧ exemptionListLength = 12 := ⟨rfl, rfl⟩

/-- 第五十二条第二款：第一项、第二项不适用于国内海上货物运输；其余十项国内国际皆适用。 -/
@[legal_model]
def domesticApplicable (cause : ExemptCause) : Bool :=
  match cause with
  | .nauticalFault => false
  | .fire => false
  | _ => true

/-- 第五十二条第一款在指定运输类型下的适用：国际运输十二项全适用，国内运输剔除前两项。 -/
@[legal_model]
def exemptIn (domestic : Bool) (cause : ExemptCause) : Bool :=
  (!domestic) || domesticApplicable cause

/-- 航海过失免责与火灾免责只在国际运输适用，国内运输不适用。 -/
theorem nautical_fault_and_fire_exempt_abroad_only :
    exemptIn false .nauticalFault = true ∧ exemptIn true .nauticalFault = false ∧
      exemptIn false .fire = true ∧ exemptIn true .fire = false := ⟨rfl, rfl, rfl, rfl⟩

/-- 其余十项（第三至第十二项）在国内与国际运输中都适用。 -/
theorem remaining_ten_causes_exempt_in_both (cause : ExemptCause)
    (h1 : cause ≠ .nauticalFault) (h2 : cause ≠ .fire) :
    exemptIn false cause = true ∧ exemptIn true cause = true := by
  cases cause <;> simp_all [exemptIn, domesticApplicable]

/-- 第五十二条第一款第二项的但书：火灾免责以非承运人本人过错为条件（第一项没有这个但书）。 -/
@[legal_model]
def exemptFinal (domestic : Bool) (cause : ExemptCause) (carrierFault : Bool) : Bool :=
  exemptIn domestic cause && !(decide (cause = ExemptCause.fire) && carrierFault)

/-- 承运人本人过错的火灾不获免责。 -/
theorem fire_exemption_lost_on_carrier_fault :
    exemptFinal false .fire true = false := by
  simp [exemptFinal, exemptIn, domesticApplicable]

/-- 只有火灾这一项带「承运人本人过错除外」但书：其余事由的免责与承运人本人过错无关。 -/
theorem only_fire_has_carrier_fault_exception (cause : ExemptCause) (h : cause ≠ .fire)
    (domestic carrierFault : Bool) :
    exemptFinal domestic cause carrierFault = exemptIn domestic cause := by
  have hdec : decide (cause = ExemptCause.fire) = false := decide_eq_false h
  unfold exemptFinal
  rw [hdec]
  simp

/-- 第五十二条第一款第十二项：兜底项的构成要件是「非由于……过错造成」，不是
「法律、行政法规规定的其他原因」这类授权式开放列举。 -/
@[legal_model]
def twelfthCatchall (carrierFault : Bool) : Bool := !carrierFault

/-- 第十二项以无过错为要件：有过错即不成立，无过错即成立。 -/
theorem twelfth_catchall_requires_no_fault :
    twelfthCatchall true = false ∧ twelfthCatchall false = true := ⟨rfl, rfl⟩

/-- 第五十二条第三款：承运人对免责事由负举证责任，惟第二项（火灾）除外。 -/
@[legal_model]
def burdenOnCarrier (cause : ExemptCause) : Bool :=
  decide (cause ≠ ExemptCause.fire)

/-- 除火灾外，各免责原因的举证责任在承运人。 -/
theorem carrier_bears_burden_except_fire (cause : ExemptCause) (h : cause ≠ .fire) :
    burdenOnCarrier cause = true := by
  unfold burdenOnCarrier
  exact decide_eq_true h

/-- 火灾免责的举证责任不在承运人（第三款明文除外）。 -/
theorem fire_burden_not_on_carrier : burdenOnCarrier .fire = false := by
  unfold burdenOnCarrier
  decide

/-- 第五十三条：因运输活动物固有的特殊风险造成活动物灭失、损害或者迟延交付的，承运人
不承担赔偿责任，但须证明已履行托运人关于运输活动物的特别要求且损失由该固有特殊风险造成。 -/
@[legal_model]
def liveAnimalExempt (performedSpecialRequest inherentRiskCaused : Bool) : Bool :=
  performedSpecialRequest && inherentRiskCaused

/-- 活动物免责须同时证明履行特别要求与固有特殊风险因果，两项缺一不可。 -/
theorem live_animal_exemption_requires_both_proofs (a b : Bool) :
    liveAnimalExempt a b = true ↔ a = true ∧ b = true := by
  simp [liveAnimalExempt]

/-- 第五十四条第一款：舱面载运货物的合法通道三选一——与托运人协议、符合航运惯例、
符合有关法律行政法规的规定。 -/
@[legal_model]
def deckCarriageLawful (agreement usage law : Bool) : Bool :=
  agreement || usage || law

/-- 三条通道任一成立即合法；三条都不成立即非法。 -/
theorem deck_carriage_lawful_iff (usage law : Bool) :
    deckCarriageLawful true usage law = true ∧
      deckCarriageLawful false false false = false := by
  constructor <;> simp [deckCarriageLawful]

/-- 第五十四条第二款：舱面载运的特殊风险免责以该舱面载运合法为前提。 -/
@[legal_model]
def deckSpecialRiskExempt (lawful specialRisk : Bool) : Bool :=
  lawful && specialRisk

/-- 舱面载运不合法时不享有舱面特殊风险免责；合法且风险属舱面特殊风险时享有。 -/
theorem deck_exemption_requires_lawful_deck_carriage (specialRisk : Bool) :
    deckSpecialRiskExempt false specialRisk = false ∧
      deckSpecialRiskExempt true true = true := by
  constructor <;> simp [deckSpecialRiskExempt]

/-- 第五十四条第三款：协议舱面载运应在提单中载明；未载明的，不得对抗善意第三人。 -/
@[legal_model]
def deckAgreementInBill (agreement inBill : Bool) : Bool :=
  !agreement || inBill

/-- 协议舱面装运未在提单载明时，对善意第三人不生对抗力。 -/
theorem deck_agreement_without_bill_not_against_good_faith :
    deckAgreementInBill true false = false := rfl

/-- 第五十五条：灭失、损坏或者迟延交付由不能免责的原因与其他原因共同造成时，承运人
仅在其不能免责的范围内承担赔偿责任；`exemptShare` 为其他原因造成部分、`liableShare`
为不能免责原因造成部分。 -/
@[legal_model]
def mixedCauseLiability (exemptShare liableShare : Nat) : Nat :=
  (exemptShare + liableShare) - exemptShare

/-- 混合原因下只赔不可免责的那一份。 -/
theorem mixed_cause_limited_to_liable_share (e l : Nat) :
    mixedCauseLiability e l = l := by
  unfold mixedCauseLiability
  omega

/-- 第五十六条第一款至第三款：实际价值按交付时市场价，不能确定时按装船时价值加保险费
加运费；赔偿时减去因灭失或者损坏少付或者免付的费用。 -/
@[legal_model]
def cargoActualValue (marketKnown : Bool) (market shipValue insurance freight : Nat) : Nat :=
  if marketKnown then market else shipValue + insurance + freight

/-- 实际价值的两条计算路径。 -/
theorem actual_value_two_valued (market shipValue insurance freight : Nat) :
    cargoActualValue true market shipValue insurance freight = market ∧
      cargoActualValue false market shipValue insurance freight =
        shipValue + insurance + freight := ⟨rfl, rfl⟩

/-- 第五十六条第三款：减去少付或者免付的费用。 -/
@[legal_model]
def netCargoIndemnity (actualValue savedCosts : Nat) : Nat :=
  actualValue - savedCosts

/-- 净赔偿额不超过实际价值。 -/
theorem indemnity_never_exceeds_actual_value (a c : Nat) :
    netCargoIndemnity a c ≤ a := by
  unfold netCargoIndemnity
  exact Nat.sub_le a c

/-! ## 五、第五十七条的双轨赔偿限额 -/

/-- 第五十七条第一款：每件或者每个其他货运单位 666.67 计算单位。以「百分之一计算
单位」（0.01 SDR）为单位的整数：66667。 -/
@[legal_model]
def centiSdrPerPiece : Nat := 66667

/-- 第五十七条第一款：按毛重每千克 2 计算单位。以「百分之一计算单位」为单位：200。 -/
@[legal_model]
def centiSdrPerKg : Nat := 200

/-- 第五十七条第一款件数轨：每件 666.67 计算单位 × 件数（单位：0.01 SDR）。 -/
@[legal_model]
def pieceTrack (pieces : Nat) : Nat := centiSdrPerPiece * pieces

/-- 第五十七条第一款毛重轨：每千克 2 计算单位 × 毛重千克数（单位：0.01 SDR）。 -/
@[legal_model]
def weightTrack (grossKg : Nat) : Nat := centiSdrPerKg * grossKg

/-- 第五十七条第一款的「以其中赔偿限额较高的为准」：两轨取高。 -/
@[legal_model]
def cargoLimit (pieces grossKg : Nat) : Nat :=
  max (pieceTrack pieces) (weightTrack grossKg)

/-- 双轨限额就是两个轨道值的 max。 -/
theorem cargo_limit_is_max_of_two_tracks (pieces grossKg : Nat) :
    cargoLimit pieces grossKg = max (pieceTrack pieces) (weightTrack grossKg) := rfl

/-- 件数增加，限额不减。 -/
theorem cargo_limit_monotone_pieces (p₁ p₂ w : Nat) (h : p₁ ≤ p₂) :
    cargoLimit p₁ w ≤ cargoLimit p₂ w := by
  unfold cargoLimit pieceTrack
  exact Nat.max_le.mpr
    ⟨Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- 毛重增加，限额不减。 -/
theorem cargo_limit_monotone_weight (p w₁ w₂ : Nat) (h : w₁ ≤ w₂) :
    cargoLimit p w₁ ≤ cargoLimit p w₂ := by
  unfold cargoLimit weightTrack
  exact Nat.max_le.mpr
    ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_max_right _ _)⟩

/-- 限额总是恰等于两轨之一：双轨不是折中，而是择高。 -/
theorem cargo_limit_is_one_of_two_tracks (pieces grossKg : Nat) :
    cargoLimit pieces grossKg = pieceTrack pieces ∨
      cargoLimit pieces grossKg = weightTrack grossKg := by
  unfold cargoLimit
  rcases Nat.le_total (pieceTrack pieces) (weightTrack grossKg) with h | h
  · exact Or.inr (Nat.max_eq_right h)
  · exact Or.inl (Nat.max_eq_left h)

/-- 每件毛重固定为 d 千克时，单件的双轨限额（0.01 SDR）。 -/
@[legal_model]
def cargoLimitPerPiece (kgPerPiece : Nat) : Nat :=
  max centiSdrPerPiece (centiSdrPerKg * kgPerPiece)

/-- 算术引理：max 在乘以件数后可提出公因子。 -/
@[legal_auxiliary "max 的乘法分配引理，用于把按件数缩放的限额提公因子"]
theorem max_mul_right (a b n : Nat) : max (a * n) (b * n) = max a b * n := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_right n h)]
  · have h2 : b ≤ a := Nat.le_of_not_le h
    rw [Nat.max_eq_left h2, Nat.max_eq_left (Nat.mul_le_mul_right n h2)]

/-- **按件数缩放**：n 件、每件毛重 d 千克的货物，双轨限额 = n × 单件双轨限额。 -/
theorem cargo_limit_scales_with_pieces (n d : Nat) :
    cargoLimit n (n * d) = n * cargoLimitPerPiece d := by
  unfold cargoLimit pieceTrack weightTrack cargoLimitPerPiece
  have hmul : centiSdrPerKg * (n * d) = centiSdrPerKg * d * n := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [hmul]
  rw [max_mul_right centiSdrPerPiece (centiSdrPerKg * d) n]
  exact Nat.mul_comm _ _

/-- **临界点（件数轨占优）**：每件毛重 d ≤ 333 千克时，件数轨（每件 666.67 计算单位）
高于毛重轨，单件限额取 66667（0.01 SDR）。 -/
theorem density_cutoff_piece_wins (d : Nat) (h : d ≤ 333) :
    cargoLimitPerPiece d = centiSdrPerPiece := by
  unfold cargoLimitPerPiece
  have hle : centiSdrPerKg * d ≤ centiSdrPerPiece := by
    show 200 * d ≤ 66667
    omega
  exact Nat.max_eq_left hle

/-- **临界点（毛重轨占优）**：每件毛重 d ≥ 334 千克时，毛重轨高于件数轨，单件限额等于
200 × d（0.01 SDR）。 -/
theorem density_cutoff_weight_wins (d : Nat) (h : 334 ≤ d) :
    cargoLimitPerPiece d = centiSdrPerKg * d := by
  unfold cargoLimitPerPiece
  have hle : centiSdrPerPiece ≤ centiSdrPerKg * d := by
    show 66667 ≤ 200 * d
    omega
  exact Nat.max_eq_right hle

/-- **临界点恰在 333 与 334 之间**：解 200·d = 66667 得 d = 333.335；整数千克上，
333 千克取件数轨（66667），334 千克取毛重轨（66800），且严格增大。 -/
theorem density_breakpoint_exact :
    cargoLimitPerPiece 333 = centiSdrPerPiece ∧
      cargoLimitPerPiece 334 = centiSdrPerKg * 334 ∧
      cargoLimitPerPiece 333 < cargoLimitPerPiece 334 := by
  unfold cargoLimitPerPiece centiSdrPerPiece centiSdrPerKg
  decide

/-- 第五十七条第二款：提单载明装运器具内货物件数的，按载明件数认定；未载明的，每一
装运器具视为一件货物或者一个其他货运单位。 -/
@[legal_model]
def containerPieces (declaredInBill : Bool) (declaredPieces : Nat) : Nat :=
  if declaredInBill then declaredPieces else 1

/-- 载明件数时按载明件数。 -/
theorem container_declared_pieces_counted (k : Nat) :
    containerPieces true k = k := rfl

/-- 未载明时整箱视为一件。 -/
theorem container_undeclared_is_one_piece (k : Nat) :
    containerPieces false k = 1 := rfl

/-- **件数认定的敏感性反例**：同一箱 500 件、每件 10 千克（毛重 5000 千克）。
未载明时按 1 件算：限额 = max(66667, 1000000) = 1000000；载明 500 件时限额 =
max(33333500, 1000000) = 33333500——同一箱货，载明与否使限额相差 33 倍。 -/
theorem container_declaration_sensitivity :
    cargoLimit (containerPieces false 500) (500 * 10) <
      cargoLimit (containerPieces true 500) (500 * 10) := by
  unfold cargoLimit pieceTrack weightTrack containerPieces
  decide

/-- 第五十七条第三款：装运器具不属于承运人所有或者非由承运人提供的，装运器具本身
视为一件货物或者一个其他货运单位（以「承运人所有且提供」的布尔值建模）。 -/
@[legal_model]
def appliancePieces (carrierOwnedProvided : Bool) : Nat :=
  if carrierOwnedProvided then 0 else 1

/-- 未载明箱内件数且装运器具非承运人提供时，箱内货物一件 + 器具本身一件 = 两件。 -/
theorem undeclared_container_plus_appliance_two_units :
    containerPieces false 500 + appliancePieces false = 2 := rfl

/-- 第五十七条第一款但书：托运人在装运前申报性质和价值并在提单中载明，或者承运人与
托运人另行约定更高限额的，不适用法定限额而从其申报／约定。 -/
@[legal_model]
def declaredValueOverride (declared : Bool) (declaredValue defaultLimit : Nat) : Nat :=
  if declared then declaredValue else defaultLimit

/-- 申报价值载明的，限额被申报价值取代。 -/
theorem declared_value_overrides_limit (v l : Nat) :
    declaredValueOverride true v l = v := rfl

/-- 未申报的，回到法定限额。 -/
theorem no_declaration_uses_default_limit (v l : Nat) :
    declaredValueOverride false v l = l := rfl

/-- 第五十七条的限额以计算单位计，人民币数额按第三百零六条换算（复用
MaritimeCore.sdrToRmbFen）。本单位是 0.01 SDR，故：先乘每单位 SDR 的人民币分，
再整除 100 得人民币分，向下取整。 -/
@[legal_model]
def cargoLimitRmbFen (rate : SdrRate) (pieces grossKg : Nat) : Nat :=
  sdrToRmbFen rate (cargoLimit pieces grossKg) / 100

/-- 换算后仍对计算单位数单调不减（整除向下取整不破坏单调）。 -/
theorem cargo_limit_rmb_monotone (rate : SdrRate) {p w p' w' : Nat}
    (h : cargoLimit p w ≤ cargoLimit p' w') :
    cargoLimitRmbFen rate p w ≤ cargoLimitRmbFen rate p' w' := by
  unfold cargoLimitRmbFen
  exact Nat.div_le_div_right (sdr_monotone rate h)

/-! ## 六、迟延交付的赔偿限额（第五十八条） -/

/-- 第五十八条第一句：迟延交付造成经济损失的赔偿限额，为所迟延交付的货物的运费数额。 -/
@[legal_model]
def delayLimit (freight : Nat) : Nat := freight

/-- 第五十八条第二句：货物的灭失、损坏和迟延交付同时发生的，适用第五十七条第一款的
限额；只有迟延交付时适用运费限额。 -/
@[legal_model]
def cargoOrDelayLimit (concurrent : Bool) (cargoLim freight : Nat) : Nat :=
  if concurrent then cargoLim else delayLimit freight

/-- 竞合时用第五十七条的限额，不竞合时用运费限额。 -/
theorem delay_limit_selection (cargoLim freight : Nat) :
    cargoOrDelayLimit true cargoLim freight = cargoLim ∧
      cargoOrDelayLimit false cargoLim freight = freight := ⟨rfl, rfl⟩

/-! ## 七、抗辩与责任限制的适用范围、限额的剥夺（第五十九至六十条） -/

/-- 第五十九条第一款：就海上货物运输合同所涉灭失、损坏或者迟延交付提起的赔偿请求，
无论请求人是否为合同一方，也无论依合同或者侵权行为提出，均适用本章抗辩与限制责任
的规定。 -/
@[legal_model]
def chapterDefenceApplies (_contractOrTort : Bool) (_claimantIsParty : Bool) : Bool := true

/-- 请求权基础（合同／侵权）与请求人是否为合同一方，都不影响本章抗辩与限额的适用。 -/
theorem defence_applies_regardless_of_basis_and_party :
    chapterDefenceApplies false false = true ∧
      chapterDefenceApplies true true = true := ⟨rfl, rfl⟩

/-- 第五十九条第二款：对承运人的受雇人或者代理人提起请求的，其证明行为在受雇或者
受委托范围内的，适用第一款的抗辩与限额。 -/
@[legal_model]
def servantDefence (withinScope : Bool) : Bool := withinScope

/-- 受雇人、代理人仅在受雇或者受委托范围内享有本章抗辩与限额；范围之外的请求不适用。 -/
theorem servant_defence_iff_within_scope :
    servantDefence true = true ∧ servantDefence false = false := ⟨rfl, rfl⟩

/-- 第六十条：承运人故意或者明知可能造成损失而轻率地作为或者不作为的，不得援用第
五十七条或者第五十八条的限制赔偿责任的规定。 -/
@[legal_model]
def limitAvailable (intentionalOrReckless : Bool) : Bool := !intentionalOrReckless

/-- 第六十条的后果：可以限额时赔偿 = min(请求, 限额)；被剥夺限额时赔偿 = 请求额。 -/
@[legal_model]
def compensationWithLimit (reckless : Bool) (claim limit : Nat) : Nat :=
  if limitAvailable reckless then min claim limit else claim

/-- **限额剥夺改变结果**：当请求额超过限额时，未剥夺时封顶为限额，剥夺后赔全额，
后者严格更大。 -/
theorem liability_limit_stripping_changes_outcome (claim limit : Nat) (h : limit < claim) :
    compensationWithLimit false claim limit <
      compensationWithLimit true claim limit := by
  unfold compensationWithLimit limitAvailable
  simp
  rw [Nat.min_eq_right (Nat.le_of_lt h)]
  exact h

/-! ## 八、实际承运人、连带责任与第六十五条的总限额（第六十一至六十六条） -/

/-- 第六十一条第二款：合同约定特定区段由指定的实际承运人履行、货物在该区段发生灭失
损坏或者迟延交付承运人不承担赔偿责任的，该约定应当在提单中载明；未载明的，不得对抗
善意第三人。`inBill` 表示约定已在提单载明，`goodFaithThirdParty` 表示请求人是善意第三人。 -/
@[legal_model]
def segmentExemptionEnforceable (inBill goodFaithThirdParty : Bool) : Bool :=
  inBill || !goodFaithThirdParty

/-- 未在提单载明的区段免责约定不得对抗善意第三人。 -/
theorem segment_exemption_without_bill_not_against_good_faith_third_party :
    segmentExemptionEnforceable false true = false := rfl

/-- 第六十二条：本章关于承运人责任的规定适用于实际承运人。 -/
@[legal_model]
def chapterDutyApplies (isCarrier isActualCarrier : Bool) : Bool :=
  isCarrier || isActualCarrier

/-- 实际承运人与订约承运人一样受本章约束。 -/
theorem actual_carrier_bound_by_chapter (isCarrier : Bool) :
    chapterDutyApplies isCarrier true = true := by simp [chapterDutyApplies]

/-- 第六十三条：承运人承担本章未规定的义务或者放弃本章赋予的权利的特别协议，经实际
承运人书面明确同意的，对实际承运人发生效力；实际承运人是否同意，不影响此项特别协议
对承运人的效力。 -/
@[legal_model]
def specialAgreementBindsActualCarrier (writtenConsent : Bool) : Bool := writtenConsent

/-- 特别协议只在有书面明确同意时约束实际承运人。 -/
theorem special_agreement_binds_only_on_written_consent :
    specialAgreementBindsActualCarrier true = true ∧
      specialAgreementBindsActualCarrier false = false := ⟨rfl, rfl⟩

/-- 第六十四条：承运人与实际承运人均负有赔偿责任的，在此项责任范围内承担连带责任。 -/
@[legal_model]
def jointLiability (bothLiable : Bool) : Bool := bothLiable

/-- 双方都有责任时连带；仅一方有责任时无从连带。 -/
theorem both_carriers_liable_are_jointly_liable :
    jointLiability true = true ∧ jointLiability false = false := ⟨rfl, rfl⟩

/-- **第六十五条（合成顺序甲，法条口径）**：就灭失、损坏或者迟延交付分别向承运人、
实际承运人及其受雇人、代理人提出请求的，各请求人先受第五十七条或者第五十八条的单
项限额约束，最后对全体赔偿总额封顶。`cap` 为第五十七条或者第五十八条的限额。 -/
@[legal_model]
def totalCapLast (cap : Nat) (claims : List Nat) : Nat :=
  min cap ((claims.map fun c => min c cap).sum)

/-- **第六十五条（合成顺序乙，对照口径）**：先把总请求额封顶为 `min cap claims.sum`，
再以该封顶额作为逐请求人的可用上限（逐个取 min）。 -/
@[legal_model]
def totalCapFirst (cap : Nat) (claims : List Nat) : Nat :=
  (claims.map fun c => min c (min cap claims.sum)).sum

/-- 算术引理：总额封顶前置时逐项化简。 -/
@[legal_auxiliary "总额封顶前置时逐项化简的算术引理"]
theorem min_step (c cap s : Nat) (h : c ≤ s) :
    min c (min cap s) = min c cap := by
  rcases Nat.le_total s cap with hs | hs
  · have hc : c ≤ cap := Nat.le_trans h hs
    rw [Nat.min_eq_right hs, Nat.min_eq_left h, Nat.min_eq_left hc]
  · rw [Nat.min_eq_left hs]

/-- 算术引理：列表任一成员不超过总和。 -/
@[legal_auxiliary "列表成员不超过总和的算术引理"]
theorem mem_le_sum (c : Nat) (l : List Nat) (h : c ∈ l) : c ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

/-- 算术引理：先总额封顶再逐项 min，与直接逐项 min 同值。 -/
@[legal_auxiliary "先总额封顶再逐项 min 与直接逐项 min 同值的算术引理"]
theorem first_cap_map_eq (cap : Nat) (claims : List Nat) :
    claims.map (fun c => min c (min cap claims.sum)) =
      claims.map (fun c => min c cap) := by
  apply List.map_congr_left
  intro c hc
  exact min_step c cap claims.sum (mem_le_sum c claims hc)

/-- 合成顺序乙的闭式：等于逐请求人受限后的总和。 -/
theorem cap_first_eq (cap : Nat) (claims : List Nat) :
    totalCapFirst cap claims = (claims.map fun c => min c cap).sum := by
  unfold totalCapFirst
  rw [first_cap_map_eq]

/-- 合成顺序甲恒受总限额约束（第六十五条的明文要求）。 -/
theorem total_cap_last_respects_cap (cap : Nat) (claims : List Nat) :
    totalCapLast cap claims ≤ cap := Nat.min_le_left _ _

/-- 合成顺序甲恒不大于合成顺序乙。 -/
theorem total_cap_last_le_cap_first (cap : Nat) (claims : List Nat) :
    totalCapLast cap claims ≤ totalCapFirst cap claims := by
  unfold totalCapLast
  rw [cap_first_eq]
  exact Nat.min_le_right _ _

/-- **合成顺序严格有别**：限额 L > 0、两名请求人各请求 L。
顺序甲（先各自限额、后总额封顶）= L；顺序乙（先总额封顶、后各自限额）= 2L。
只有顺序甲满足第六十五条「赔偿总额不得超过限额」。 -/
theorem cap_order_matters (limit : Nat) (h : 0 < limit) :
    totalCapLast limit [limit, limit] < totalCapFirst limit [limit, limit] := by
  have hLL : min limit limit = limit := Nat.min_self limit
  have hS : min limit (limit + limit) = limit := by
    rw [Nat.min_eq_left (Nat.le_add_right limit limit)]
  unfold totalCapLast totalCapFirst
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.map_cons, List.map_nil]
  rw [hS]
  simp only [hLL]
  omega

/-- 第六十五条只总限额在多个请求人之间的分配：把限额 cap 任意切给第一人 x，其余
`cap - x` 归第二人（x ≤ cap 时两种切法都满足「总额不超过限额」）。 -/
@[legal_model]
def splitWithinCap (cap toFirst : Nat) : Nat × Nat :=
  (toFirst, cap - toFirst)

/-- **第六十五条的解释空白**：同样满足「总额不超过限额」的两种分配（0, cap）与
（cap, 0）在同一 cap > 0 下不同，条文本身不给出唯一的分配规则。 -/
theorem cap_does_not_determine_allocation (cap : Nat) (h : 0 < cap) :
    splitWithinCap cap 0 ≠ splitWithinCap cap cap := by
  intro heq
  have h1 : (0 : Nat) = cap := congrArg Prod.fst heq
  omega

/-- 第六十六条：第六十一条至第六十五条的规定不影响承运人和实际承运人之间相互追偿。
（内部追偿不改变对外总限额。） -/
@[legal_model]
def externalCapWithRecourse (cap _recourse : Nat) : Nat := cap

/-- 内部追偿不影响对外限额。 -/
theorem recourse_does_not_raise_external_cap (cap recourse : Nat) :
    externalCapWithRecourse cap recourse = cap := rfl

/-! ## 九、托运人的责任（第六十七至七十二条） -/

/-- 第六十七条：托运人按照合同约定交付货物，并保证交付运输的货物适于约定的运输。 -/
@[legal_model]
def shipperDeliveryDuty (delivered seafit : Bool) : Bool :=
  delivered && seafit

/-- 交付义务与适运保证缺一不可。 -/
theorem shipper_duty_requires_both :
    shipperDeliveryDuty true false = false ∧
      shipperDeliveryDuty true true = true := ⟨rfl, rfl⟩

/-- 第六十八条第一款：包装不当或者提供的品名、标志、包数或者件数、重量或者体积资
料不正确，对承运人造成损失的，托运人应当承担赔偿责任。 -/
@[legal_model]
def shipperMisstatementLiable (badPacking incorrectInfo : Bool) : Bool :=
  badPacking || incorrectInfo

/-- 包装不当与资料不正确都单独引起托运人的赔偿责任。 -/
theorem shipper_liable_on_bad_packing_or_incorrect_info :
    shipperMisstatementLiable true false = true ∧
      shipperMisstatementLiable false true = true := ⟨rfl, rfl⟩

/-- 第七十条第一款：托运人托运危险货物，应当将货物正式名称和性质以及应当采取的预
防危害措施、应急处置措施书面通知承运人（三要素）。 -/
@[legal_model]
def dangerNoticeComplete (name nature measures : Bool) : Bool :=
  name && nature && measures

/-- 危险货物通知须具备正式名称、性质、预防及应急处置措施三要素。 -/
theorem danger_notice_needs_all_three (n nat ms : Bool) :
    dangerNoticeComplete n nat ms = true ↔
      n = true ∧ nat = true ∧ ms = true := by
  simp [dangerNoticeComplete, and_assoc]

/-- 第七十条：托运人未通知或者通知有误的，承运人可以在任何时间、任何地点根据情况需
要将货物卸下、销毁或者消除危险性，而不承担赔偿责任；承运人知道危险货物性质并已同
意装运的，仍可在货物构成实际危险时处置而不承担赔偿责任。 -/
@[legal_model]
def dangerDisposalRight (actualDanger : Bool) : Bool := actualDanger

/-- 处置权以实际危险为条件；无实际危险时没有处置权。 -/
theorem danger_disposal_only_on_actual_danger :
    dangerDisposalRight false = false ∧ dangerDisposalRight true = true := ⟨rfl, rfl⟩

/-- 第七十条第二款：即使承运人知道性质并已同意装运，实际危险时仍可处置。 -/
@[legal_model]
def consentedCargoStillDisposable (_consented actualDanger : Bool) : Bool :=
  actualDanger

/-- 同意装运不排除实际危险时的处置权。 -/
theorem consented_danger_still_disposable :
    consentedCargoStillDisposable true true = true := rfl

/-- 第七十条第二款但书：处置不影响共同海损的分摊。 -/
@[legal_model]
def gaSharingSurvivesDangerDisposal : Bool := true

/-- 危险货物处置不消灭共同海损分摊请求权。 -/
theorem general_average_sharing_survives_danger_disposal :
    gaSharingSurvivesDangerDisposal = true := rfl

/-- 第七十一条第二款：托运人与承运人可以约定运费由收货人支付；但此项约定应当在运
输单证中载明。 -/
@[legal_model]
def freightOwedByConsignee (agreedInDocument : Bool) : Bool := agreedInDocument

/-- 收货人支付运费的约定须在运输单证中载明才成立。 -/
theorem consignee_freight_duty_requires_document (b : Bool) :
    freightOwedByConsignee b = b := rfl

/-- 第七十二条：托运人及其受雇人、代理人对承运人、实际承运人所受损失或者船舶损坏
原则上不承担赔偿责任；损失由过错造成时除外。 -/
@[legal_model]
def shipperLiableForCarrierLoss (fault : Bool) : Bool := fault

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第四十三条的原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText43 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 43, "0"⟩
  quotation := "海上货物运输合同，是指承运人收取运费，负责将托运人托运的货物经海路由一港运至另一港的合同，包括国际海上货物运输合同和中华人民共和国港口之间的国内海上货物运输合同。"

/-- 第四十四条的原文：七项用语含义。 -/
@[legal_source] def statuteText44 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 44, "1-7"⟩
  quotation := "本章下列用语的含义：\n（一）承运人，是指本人或者委托他人以本人名义与托运人订立海上货物运输合同的人。\n（二）实际承运人，是指接受承运人委托或者转委托，实际履行本法第四十九条规定的全部或者部分承运人义务的人。\n（三）托运人，是指：\n1.本人或者委托他人以本人名义或者委托他人为本人与承运人订立海上货物运输合同的人。\n2.本人或者委托他人以本人名义或者委托他人为本人将货物交给与海上货物运输合同有关的承运人的人。\n（四）收货人，是指有权提取货物的人。\n（五）货物，包括活动物和由托运人提供的用于集装货物的集装箱、货盘、车辆或者类似的装运器具。\n（六）运输单证，是指提单、海运单以及其他证明海上货物运输合同和货物已经由承运人接收或者装船的单证。\n（七）提单，是指用以证明海上货物运输合同和货物已经由承运人接收或者装船，以及承运人保证据以交付货物的单证。"

/-- 第四十五条的原文：违反本章条款无效与无效的可分性。 -/
@[legal_source] def statuteText45 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 45, "0"⟩
  quotation := "违反本章规定的海上货物运输合同和作为合同证明的提单或者其他运输单证中的条款，以及将货物的保险利益转让给承运人的条款或者类似条款无效。此类条款的无效，不影响该合同和提单或者其他运输单证中其他条款的效力。"

/-- 第四十六条的原文：可增加承运人的责任和义务。 -/
@[legal_source] def statuteText46 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 46, "0"⟩
  quotation := "本法第四十五条的规定不影响承运人在本章规定的承运人责任和义务之外，增加其责任和义务。"

/-- 第四十七条的原文：集装箱与非集装箱的责任期间及协议扩张。 -/
@[legal_source] def statuteText47 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 47, "1-2"⟩
  quotation := "承运人对集装箱装运的货物的责任期间，是指从装货港接收货物时起至卸货港交付货物时止，货物处于承运人掌管之下的全部期间。承运人对非集装箱装运的货物的责任期间，是指从货物装上船时起至卸下船时止，货物处于承运人掌管之下的全部期间。在承运人的责任期间，货物发生灭失或者损坏，除本节另有规定外，承运人应当承担赔偿责任。\n前款规定，不影响承运人就非集装箱装运的货物在装船前和卸船后所承担的责任达成任何协议。"

/-- 第四十八条的原文：适航义务的时点与国内航程中义务。 -/
@[legal_source] def statuteText48 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 48, "1-2"⟩
  quotation := "承运人在船舶开航前和开航当时，应当谨慎处理，使船舶处于适航状态，妥善配备船员、装备船舶和配备供应品，并使货舱、船舶其他载货处所以及承运人提供的载货集装箱适于并能安全收受、载运和保管货物。\n国内海上货物运输的承运人，还应当在航程中尽到前款义务。"

/-- 第四十九条的原文：妥善、谨慎管货。 -/
@[legal_source] def statuteText49 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 49, "0"⟩
  quotation := "承运人应当妥善、谨慎地接收、装载、搬移、积载、运输、保管、照料、卸载和交付所运货物。"

/-- 第五十条的原文：航线义务与合理绕航。 -/
@[legal_source] def statuteText50 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 50, "1-2"⟩
  quotation := "承运人应当按照约定的或者习惯的或者地理上的航线，将货物运往卸货港。\n船舶在海上或者与海相通的可航水域为救助或者企图救助人命或者财产而发生的绕航或者其他合理绕航，不属于违反前款规定的行为。"

/-- 第五十一条的原文：迟延交付定义与六十日拟制灭失。 -/
@[legal_source] def statuteText51 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 51, "1-3"⟩
  quotation := "货物未能在明确约定的期限内，在约定的卸货港交付的，构成迟延交付；国内海上货物运输中，货物未能在合理期限内交付的，也构成迟延交付。\n除依照本章规定承运人不承担赔偿责任的情形外，由于承运人的过错，致使货物因迟延交付而灭失、损坏或者遭受其他经济损失的，承运人应当承担赔偿责任。\n承运人未能在本条第一款规定的期限届满六十日内交付货物，有权对货物灭失提出赔偿请求的人可以认为货物已经灭失。"

/-- 第五十二条的原文：十二项免责、国内排除与举证责任。 -/
@[legal_source] def statuteText52 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 52, "1-3"⟩
  quotation := "在责任期间货物发生的灭失、损坏，或者迟延交付是由于下列原因之一造成的，承运人不承担赔偿责任：\n（一）船长、船员、引航员或者承运人的其他受雇人在驾驶船舶或者管理船舶中的过错；\n（二）船上火灾，但是由于承运人本人的过错所造成的除外；\n（三）天灾，海上或者与海相通的可航水域的危险或者意外事故；\n（四）战争或者武装冲突、海盗或者恐怖活动；\n（五）政府或者主管部门的行为、检疫限制，或者非因承运人、实际承运人或者其受雇人、代理人原因引起的司法扣押；\n（六）罢工、停工或者劳动受到限制；\n（七）在海上或者与海相通的可航水域救助、企图救助人命或者财产；\n（八）托运人、货物所有人、收货人或者他们的受雇人、代理人的行为；\n（九）货物的自然特性或者固有缺陷；\n（十）货物包装不当或者标志欠缺、不清；\n（十一）经谨慎处理仍不能发现的船舶潜在缺陷；\n（十二）非由于承运人、实际承运人或者其受雇人、代理人的过错造成的其他原因。\n前款第一项、第二项不适用于国内海上货物运输。\n承运人依照本条第一款规定免除赔偿责任的，除第二项规定的原因外，应当承担举证责任。"

/-- 第五十三条的原文：活动物固有特殊风险免责与双重证明。 -/
@[legal_source] def statuteText53 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 53, "0"⟩
  quotation := "因运输活动物固有的特殊风险造成活动物灭失、损害或者迟延交付的，承运人不承担赔偿责任。但是，承运人应当证明其已经履行托运人关于运输活动物的特别要求，并证明根据实际情况，灭失、损害或者迟延交付是由于运输活动物固有的特殊风险造成的。"

/-- 第五十四条的原文：舱面载货的三条通道、特殊风险免责与提单载明。 -/
@[legal_source] def statuteText54 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 54, "1-3"⟩
  quotation := "承运人在舱面上载运货物，应当与托运人达成协议，或者符合航运惯例，或者符合有关法律、行政法规的规定。\n承运人依照前款规定将货物装载在舱面上，对由于此种载运的特殊风险造成的货物灭失、损坏或者迟延交付，不承担赔偿责任。\n承运人与托运人达成协议在舱面上载运货物的，应当在提单中载明；未载明的，不得对抗善意第三人。"

/-- 第五十五条的原文：混合原因下仅就不可免责范围负责。 -/
@[legal_source] def statuteText55 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 55, "0"⟩
  quotation := "货物的灭失、损坏或者迟延交付是由于承运人或者承运人的受雇人、代理人不能免除赔偿责任的原因和其他原因共同造成的，承运人仅在其不能免除赔偿责任的范围内承担赔偿责任；但是，承运人对其他原因造成的灭失、损坏或者迟延交付应当承担举证责任。"

/-- 第五十六条的原文：赔偿额计算与减省费用。 -/
@[legal_source] def statuteText56 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 56, "1-3"⟩
  quotation := "货物灭失的赔偿额，按照货物的实际价值计算；货物损坏的赔偿额，按照货物受损前后实际价值的差额或者货物的修复费用计算。\n货物的实际价值，按照在交货地交付时的市场价格计算；不能确定在交货地交付时的市场价格的，按照货物装船时的价值加保险费加运费计算。\n前款规定的货物实际价值，赔偿时应当减去因货物灭失或者损坏而少付或者免付的有关费用。"

/-- 第五十七条的原文（本模块主法源）：双轨限额取高、集装箱件数认定、装运器具体。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 57, "1-3"⟩
  quotation := "承运人对货物灭失或者损坏的赔偿限额，按照货物件数或者其他货运单位数计算，每件或者每个其他货运单位为666.67计算单位，或者按照货物毛重计算，每千克为2计算单位，以其中赔偿限额较高的为准。但是，托运人在货物装运前已经申报其性质和价值并在提单中载明，或者承运人与托运人已经另行约定高于本条规定的赔偿限额的除外。\n货物用集装箱、货盘、车辆或者类似装运器具集装的，提单中载明装在此类装运器具中的货物件数或者其他货运单位数，视为前款规定的货物件数或者其他货运单位数；未载明的，每一装运器具视为一件货物或者一个其他货运单位。\n装运器具不属于承运人所有或者非由承运人提供的，装运器具本身应当视为一件货物或者一个其他货运单位。"

/-- 第五十八条的原文：迟延限额与竞合时适用第五十七条。 -/
@[legal_source] def statuteText58 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 58, "0"⟩
  quotation := "承运人对于货物因迟延交付造成经济损失的赔偿限额，为所迟延交付的货物的运费数额。货物的灭失、损坏和迟延交付同时发生的，承运人的赔偿责任限额适用本法第五十七条第一款规定的限额。"

/-- 第五十九条的原文：抗辩与限额不论请求基础与请求人身份均适用。 -/
@[legal_source] def statuteText59 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 59, "1-2"⟩
  quotation := "就海上货物运输合同所涉及的货物灭失、损坏或者迟延交付通过诉讼、仲裁等方式对承运人提起的任何赔偿请求，无论海事请求人是否为合同的一方，也无论是根据合同或者侵权行为提出请求，均适用本章关于承运人的抗辩理由和限制赔偿责任的规定。\n对承运人的受雇人或者代理人提起前款赔偿请求的，承运人的受雇人或者代理人证明其行为在受雇或者受委托的范围内的，适用前款规定。"

/-- 第六十条的原文：故意或者明知轻率行为剥夺限额。 -/
@[legal_source] def statuteText60 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 60, "1-2"⟩
  quotation := "经证明，货物的灭失、损坏或者迟延交付是由于承运人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，承运人不得援用本法第五十七条或者第五十八条限制赔偿责任的规定。\n经证明，货物的灭失、损坏或者迟延交付是由于承运人的受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，承运人的受雇人或者代理人不得援用本法第五十七条或者第五十八条限制赔偿责任的规定。"

/-- 第六十一条的原文：承运人对全程负责与区段免责须提单载明。 -/
@[legal_source] def statuteText61 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 61, "1-2"⟩
  quotation := "承运人将货物运输或者部分运输委托给实际承运人履行的，承运人仍然应当依照本章规定对全部运输负责。对实际承运人承担的运输，承运人应当对实际承运人的行为或者实际承运人的受雇人、代理人在受雇或者受委托的范围内的行为负责。\n虽有前款规定，在海上货物运输合同中明确约定合同所包括的特定的部分运输由承运人以外的指定的实际承运人履行的，合同可以同时约定，货物在指定的实际承运人掌管期间发生的灭失、损坏或者迟延交付，承运人不承担赔偿责任。但是，此种约定应当在提单中载明；未载明的，不得对抗善意第三人。"

/-- 第六十二条的原文：本章责任适用于实际承运人。 -/
@[legal_source] def statuteText62 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 62, "0"⟩
  quotation := "本章关于承运人责任的规定，适用于实际承运人。对实际承运人的受雇人、代理人提起赔偿请求的，适用本法第五十九条第二款和第六十条第二款的规定。"

/-- 第六十三条的原文：特别协议对实际承运人须书面同意。 -/
@[legal_source] def statuteText63 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 63, "0"⟩
  quotation := "承运人承担本章未规定的义务或者放弃本章赋予的权利的任何特别协议，经实际承运人书面明确同意的，对实际承运人发生效力；实际承运人是否同意，不影响此项特别协议对承运人的效力。"

/-- 第六十四条的原文：承运人与实际承运人连带责任。 -/
@[legal_source] def statuteText64 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 64, "0"⟩
  quotation := "承运人与实际承运人均负有赔偿责任的，应当在此项责任范围内承担连带责任。"

/-- 第六十五条的原文：分别请求的赔偿总额不得超过限额。 -/
@[legal_source] def statuteText65 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 65, "0"⟩
  quotation := "就货物的灭失、损坏或者迟延交付分别向承运人、实际承运人以及他们的受雇人、代理人提出赔偿请求的，赔偿总额不得超过本法第五十七条或者第五十八条规定的限额。"

/-- 第六十六条的原文：不影响相互追偿。 -/
@[legal_source] def statuteText66 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 66, "0"⟩
  quotation := "本法第六十一条至第六十五条的规定，不影响承运人和实际承运人之间相互追偿。"

/-- 第六十七条的原文：托运人交付并保证货物适于约定运输。 -/
@[legal_source] def statuteText67 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 67, "0"⟩
  quotation := "托运人应当按照海上货物运输合同的约定将货物交付承运人运输，并保证交付运输的货物适于约定的运输。"

/-- 第六十八条的原文：包装与申报资料的正确性保证。 -/
@[legal_source] def statuteText68 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 68, "1-2"⟩
  quotation := "托运人托运货物，应当妥善包装，并向承运人保证货物装船时所提供货物的品名、标志、包数或者件数、重量或者体积的正确性；由于包装不当或者上述资料不正确，对承运人造成损失的，托运人应当承担赔偿责任。\n承运人依照前款规定享有的受偿权利，不影响其根据海上货物运输合同对托运人以外的人所承担的责任。"

/-- 第六十九条的原文：办理运输手续与送交单证。 -/
@[legal_source] def statuteText69 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 69, "0"⟩
  quotation := "托运人应当及时向港口、海关和其他主管机关办理货物运输所需要的各项手续，并将已办理各项手续的单证送交承运人；因办理各项手续不及时、不完备或者不正确，使承运人的利益受到损害的，托运人应当承担赔偿责任。"

/-- 第七十条的原文：危险货物的通知义务与处置权。 -/
@[legal_source] def statuteText70 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 70, "1-2"⟩
  quotation := "托运人托运危险货物，应当按照有关海上危险货物运输的规定妥善包装，作出危险品标志和标签，并将货物正式名称和性质以及应当采取的预防危害措施、应急处置措施书面通知承运人；托运人未通知或者通知有误的，承运人可以在任何时间、任何地点根据情况需要将货物卸下、销毁或者消除危险性，而不承担赔偿责任。托运人对承运人因运输此类货物所受到的损害，应当承担赔偿责任。\n承运人知道危险货物的性质并已同意装运的，仍然可以在该项货物对于船舶、人员或者其他货物构成实际危险时，将货物卸下、销毁或者消除危险性，并且不承担赔偿责任。但是，本款规定不影响共同海损的分摊。"

/-- 第七十一条的原文：运费支付与收货人支付约定须载明。 -/
@[legal_source] def statuteText71 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 71, "1-2"⟩
  quotation := "托运人应当按照约定向承运人支付运费。\n托运人与承运人可以约定运费由收货人支付；但是，此项约定应当在运输单证中载明。"

/-- 第七十二条的原文：托运人及其受雇人代理人的过错赔偿责任。 -/
@[legal_source] def statuteText72 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 72, "1-2"⟩
  quotation := "托运人对承运人、实际承运人所遭受的损失或者船舶所遭受的损坏，不承担赔偿责任；但是，此种损失或者损坏是由于托运人或者托运人的受雇人、代理人的过错造成的除外。\n托运人的受雇人、代理人对承运人、实际承运人所遭受的损失或者船舶所遭受的损坏，不承担赔偿责任；但是，此种损失或者损坏是由于托运人的受雇人、代理人的过错造成的除外。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (appliancePieces, burdenOnCarrier, cargoActualValue, cargoLimit,
   cargoLimitPerPiece, cargoLimitRmbFen, cargoOrDelayLimit, carriageContractOk,
   consentedCargoStillDisposable, compensationWithLimit, containerPieces,
   dangerDisposalRight, dangerNoticeComplete, deckAgreementInBill, deckCarriageLawful,
   deckSpecialRiskExempt, declaredValueOverride, deemedLost, delayEstablished, delayLimit,
   domesticApplicable, dueDiligenceRequired, effectiveTerms, exemptionListLength,
   exemptCauses, exemptFinal, exemptIn, externalCapWithRecourse, freightOwedByConsignee,
   gaSharingSurvivesDangerDisposal, goodsIncludes, inLiabilityPeriod, jointLiability,
   liabilityFloor, liabilityPeriod, limitAvailable, liveAnimalExempt, mixedCauseLiability,
   netCargoIndemnity, periodWithAgreement, pieceTrack, shipperDeliveryDuty,
   shipperLiableForCarrierLoss, shipperMisstatementLiable, splitWithinCap,
   specialAgreementBindsActualCarrier, twelfthCatchall, totalCapFirst, totalCapLast,
   violatingTermVoid, weightTrack, centiSdrPerKg, centiSdrPerPiece,
   chapterDefenceApplies, chapterDutyApplies, chapterScopeIncludes, deviationExcused,
   servantDefence, segmentExemptionEnforceable)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对海上货物运输合同的承运人责任期间（第四十七条）、十二项免责与举证（第五十二条）、第五十七条的双轨赔偿限额与集装箱件数认定，以及第六十五条的总额封顶与合成顺序"
      scopeNote := "覆盖第四十三至七十二条的合同定义、承运人责任与托运人责任；运输单证、电子运输记录、货物交付、合同变更解除与多式联运另属 MaritimeCargoDocuments；行为标准（妥善、谨慎、合理）属外部事实"
      supporting :=
        [⟨statuteText43, .relatedProvision, "第四十三条提供海上货物运输合同定义与国内、国际运输的双重范围"⟩,
         ⟨statuteText44, .relatedProvision, "第四十四条第五项提供货物包括活动物与托运人提供的装运器具"⟩,
         ⟨statuteText45, .relatedProvision, "第四十五条提供违反本章条款无效与无效的可分性"⟩,
         ⟨statuteText46, .relatedProvision, "第四十六条提供承运人责任只能加重不能减损"⟩,
         ⟨statuteText47, .relatedProvision, "第四十七条提供集装箱与非集装箱的责任期间与协议扩张"⟩,
         ⟨statuteText48, .relatedProvision, "第四十八条提供开航前、开航当时的适航义务与国内航程中义务"⟩,
         ⟨statuteText50, .relatedProvision, "第五十条提供航线义务与救助、合理绕航例外"⟩,
         ⟨statuteText51, .relatedProvision, "第五十一条提供迟延交付定义与届满六十日拟制灭失"⟩,
         ⟨statuteText52, .relatedProvision, "第五十二条提供十二项免责、国内排除与举证责任分配"⟩,
         ⟨statuteText53, .relatedProvision, "第五十三条提供活动物固有特殊风险免责的双重证明"⟩,
         ⟨statuteText54, .relatedProvision, "第五十四条提供舱面载货的三条合法通道与提单载明要求"⟩,
         ⟨statuteText55, .relatedProvision, "第五十五条提供混合原因下仅就不可免责范围负责"⟩,
         ⟨statuteText56, .relatedProvision, "第五十六条提供赔偿额的计算基与减省费用"⟩,
         ⟨statuteText58, .relatedProvision, "第五十八条提供迟延交付的运费限额及竞合时适用第五十七条"⟩,
         ⟨statuteText59, .relatedProvision, "第五十九条提供抗辩与限额不因请求基础、请求人身份而异"⟩,
         ⟨statuteText60, .relatedProvision, "第六十条提供故意或者明知轻率行为剥夺限额"⟩,
         ⟨statuteText61, .relatedProvision, "第六十一条提供承运人对全程负责与区段免责的提单载明"⟩,
         ⟨statuteText62, .relatedProvision, "第六十二条提供本章责任适用于实际承运人"⟩,
         ⟨statuteText63, .relatedProvision, "第六十三条提供特别协议对实际承运人须书面同意"⟩,
         ⟨statuteText64, .relatedProvision, "第六十四条提供承运人与实际承运人连带责任"⟩,
         ⟨statuteText65, .relatedProvision, "第六十五条提供分别请求的赔偿总额封顶"⟩,
         ⟨statuteText66, .relatedProvision, "第六十六条提供相互追偿不受影响"⟩,
         ⟨statuteText67, .relatedProvision, "第六十七条提供托运人交付与适运保证"⟩,
         ⟨statuteText68, .relatedProvision, "第六十八条提供包装与申报资料的正确性保证"⟩,
         ⟨statuteText70, .relatedProvision, "第七十条提供危险货物通知义务与处置权"⟩,
         ⟨statuteText71, .relatedProvision, "第七十一条提供运费支付与收货人支付约定须载明"⟩,
         ⟨statuteText72, .relatedProvision, "第七十二条提供托运人一侧以过错为要件的赔偿责任"⟩]
      assumptions := ["金额一律以「百分之一计算单位」（0.01 SDR）的自然数记录", "人民币换算向下取整到分", "件数与毛重分别以自然数计", "行为标准（妥善、谨慎、合理）不进入量化模型，属外部事实", "装运器具的「非承运人所有且非提供」以布尔值抽象"]
      externalFacts := ["货物的件数、毛重、每件毛重", "提单是否载明装运器具内货物件数", "装运器具是否属于承运人所有并由其提供", "是否已申报性质和价值并在提单中载明", "运输类型（国际或者国内）", "各免责事由是否成立、承运人本人是否有过错", "各请求人的请求额", "第三百零六条的 SDR 对人民币汇率"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

