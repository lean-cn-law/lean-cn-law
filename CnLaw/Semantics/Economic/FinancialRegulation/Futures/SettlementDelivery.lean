import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》结算与交割

本文件核验第 39、41、42、43、44、45、47 条：

* 第 39 条：当日无负债结算与当日通知；
* 第 41 条：保证金不足时的追加、自行平仓与强行平仓；
* 第 42 条：结算参与人违约时的资源动用顺序与追偿；
* 第 43 条：结算、交割财产优先用于结算和交割，破产隔离；
* 第 44 条：到期合约的实物或现金交割，标准化期权行权；
* 第 45 条：现金交割按交割结算价划付盈亏（每手、元）；
* 第 47 条：交割违约时对标准仓单等权利凭证的处置权。

金额与资源数额以同一种计量单位（元）输入，本文件只作顺序动用与守恒证明，
不假设具体保证金比例、结算价与合约乘数。
-/

namespace CnLaw.Semantics.FuturesDerivatives.SettlementDelivery

open CnLaw

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 39, "1"⟩
  quotation := "期货交易实行当日无负债结算制度。在期货交易场所规定的时间，期货结算机构应当在当日按照结算价对结算参与人进行结算；结算参与人应当根据期货结算机构的结算结果对交易者进行结算。结算结果应当在当日及时通知结算参与人和交易者。"

@[legal_model] structure DailyFacts where
  institutionSettlesToday : Bool
  participantSettlesToday : Bool
  notifiedToday : Bool
  deriving DecidableEq

@[legal_model] def moduleJudgments (d : DailyFacts) : Bool :=
  d.institutionSettlesToday && d.participantSettlesToday && d.notifiedToday

@[legal_model] def statuteModel : LegalModel (DailyFacts → Bool) :=
  ⟨{ source := art39, methods := [.literal],
     conclusion := "当日无负债结算要求结算机构当日结算、结算参与人按结算结果当日结算，并在当日通知结算参与人和交易者。",
     scopeNote := "只核验三层主体的当日履行与通知，不核验结算价的确定方法，也不判断结算担保的具体金额。",
     externalFacts := ["结算机构是否当日结算、结算参与人是否当日结算、结算结果是否当日通知。"] },
   moduleJudgments⟩

theorem daily_iff (d : DailyFacts) :
    statuteModel.expected d = true ↔
      d.institutionSettlesToday = true ∧ d.participantSettlesToday = true ∧ d.notifiedToday = true := by
  simp [statuteModel, moduleJudgments]
  grind

theorem no_today_notice_violation (d : DailyFacts) (h : d.notifiedToday = false) :
    statuteModel.expected d = false := by
  simp [statuteModel, moduleJudgments, h]

theorem participant_must_settle (d : DailyFacts) (h : d.participantSettlesToday = false) :
    statuteModel.expected d = false := by
  simp [statuteModel, moduleJudgments, h]

@[legal_source] def art41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 41, "1"⟩
  quotation := "结算参与人的保证金不符合期货结算机构业务规则规定标准的，期货结算机构应当按照业务规则的规定通知结算参与人在规定时间内追加保证金或者自行平仓；结算参与人未在规定时间内追加保证金或者自行平仓的，通知期货交易场所强行平仓。"

@[legal_source] def art41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 41, "2"⟩
  quotation := "交易者的保证金不符合结算参与人与交易者约定标准的，结算参与人应当按照约定通知交易者在约定时间内追加保证金或者自行平仓；交易者未在约定时间内追加保证金或者自行平仓的，按照约定强行平仓。"

@[legal_model] structure MarginCall where
  belowStandard : Bool
  notified : Bool
  deadlineGiven : Bool
  addedOrClosed : Bool
  deriving DecidableEq

/-- 保证金不足且已通知、已给期限，期限届满仍未追加或自行平仓的，触发强行平仓前提。 -/
@[legal_model] def marginCallJudgments (m : MarginCall) : Bool :=
  m.belowStandard && m.notified && m.deadlineGiven && !m.addedOrClosed

@[legal_model] def marginCallModel : LegalModel (MarginCall → Bool) :=
  ⟨{ source := art41p1, methods := [.literal],
     supporting := [⟨art41p2, .relatedProvision, "第二款对交易者适用相同的通知、期限与未补足后强平结构，具体标准由约定确定。"⟩],
     conclusion := "保证金不足时先通知追加保证金或自行平仓；只有届期仍未追加或自行平仓才进入强行平仓。",
     scopeNote := "只判断强行平仓的触发前提，不判断业务规则与合同约定的具体标准，也不判断强行平仓执行的损失分配。",
     externalFacts := ["保证金是否低于适用标准、是否通知、是否给予期限、是否已在期限内追加或自行平仓。"] },
   marginCallJudgments⟩

theorem margin_call_iff (m : MarginCall) :
    marginCallModel.expected m = true ↔
      m.belowStandard = true ∧ m.notified = true ∧ m.deadlineGiven = true ∧
        m.addedOrClosed = false := by
  simp [marginCallModel, marginCallJudgments]
  grind

theorem cured_within_deadline_not_forced (m : MarginCall) (h : m.addedOrClosed = true) :
    marginCallModel.expected m = false := by
  simp [marginCallModel, marginCallJudgments, h]

theorem no_notice_no_forced_liquidation (m : MarginCall) (h : m.notified = false) :
    marginCallModel.expected m = false := by
  simp [marginCallModel, marginCallJudgments, h]

theorem sufficient_margin_no_call (m : MarginCall) (h : m.belowStandard = false) :
    marginCallModel.expected m = false := by
  simp [marginCallModel, marginCallJudgments, h]

/-- 顺序动用资源的通用计算：用 available 填补 deficit，返回实际动用额。 -/
@[legal_auxiliary "顺序动用保证金、担保金、风险准备金与自有资金的三段计算共用同一个截断函数"]
def useUp (available deficit : Nat) : Nat :=
  if deficit ≤ available then deficit else available

@[legal_auxiliary "截断动用不超过可用额、不超过缺口，且缺口小于可用额时正好填满"]
theorem useUp_spec (available deficit : Nat) :
    useUp available deficit ≤ available ∧ useUp available deficit ≤ deficit ∧
      (deficit ≤ available → useUp available deficit = deficit) := by
  unfold useUp
  repeat (first | split | omega)

@[legal_source] def art42p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 42, "1"⟩
  quotation := "结算参与人在结算过程中违约的，期货结算机构按照业务规则动用结算参与人的保证金、结算担保金以及结算机构的风险准备金、自有资金等完成结算；期货结算机构以其风险准备金、自有资金等完成结算的，可以依法对该结算参与人进行追偿。"

@[legal_model] structure DefaultResources where
  participantMargin : Nat
  guaranteeFund : Nat
  riskReserve : Nat
  ownFunds : Nat
  deficit : Nat
  deriving DecidableEq

/-- 返回（动用参与人保证金，动用结算担保金，动用结算机构风险准备金及自有资金，未弥补缺口）。 -/
@[legal_model] def defaultJudgments (r : DefaultResources) :
    Nat × Nat × Nat × Nat :=
  let a := useUp r.participantMargin r.deficit
  let d1 := r.deficit - a
  let b := useUp r.guaranteeFund d1
  let d2 := d1 - b
  let c := useUp (r.riskReserve + r.ownFunds) d2
  (a, b, c, d2 - c)

@[legal_model] def defaultModel : LegalModel (DefaultResources → Nat × Nat × Nat × Nat) :=
  ⟨{ source := art42p1, methods := [.literal],
     conclusion := "结算参与人违约时依次动用其保证金、结算担保金、结算机构风险准备金与自有资金；结算机构以风险准备金、自有资金完成结算的部分可向该参与人追偿。",
     scopeNote := "只刻画依次动用的顺序与守恒，不判断业务规则内部的具体分配比例，也不计算追偿金额的利息。",
     assumptions := ["各项资源以同一货币单位计，且仅就本次结算缺口一次动用，不重复计入。"],
     externalFacts := ["参与人保证金、结算担保金、结算机构风险准备金与自有资金数额、结算缺口。"] },
   defaultJudgments⟩

theorem default_conservation (r : DefaultResources) :
    let x := defaultModel.expected r
    x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = r.deficit := by
  simp only [defaultModel, defaultJudgments, useUp]
  repeat (first | split | omega)

theorem default_unpaid_zero_iff (r : DefaultResources) :
    (defaultModel.expected r).2.2.2 = 0 ↔
      r.deficit ≤ r.participantMargin + r.guaranteeFund + r.riskReserve + r.ownFunds := by
  simp only [defaultModel, defaultJudgments, useUp]
  repeat (first | split | omega)

theorem unused_institution_funds_iff (r : DefaultResources) :
    (defaultModel.expected r).2.2.1 = 0 ↔
      r.deficit ≤ r.participantMargin + r.guaranteeFund ∨
        r.riskReserve + r.ownFunds = 0 := by
  simp only [defaultModel, defaultJudgments, useUp]
  repeat (first | split | omega)

theorem no_shortfall_resources_untouched (r : DefaultResources)
    (h : r.deficit = 0) :
    defaultModel.expected r = (0, 0, 0, 0) := by
  simp [defaultModel, defaultJudgments, useUp, h]

theorem shortfall_beyond_resources_leaves_deficit (r : DefaultResources)
    (h : r.participantMargin + r.guaranteeFund + r.riskReserve + r.ownFunds < r.deficit) :
    (defaultModel.expected r).2.2.2 = r.deficit -
      (r.participantMargin + r.guaranteeFund + r.riskReserve + r.ownFunds) := by
  simp only [defaultModel, defaultJudgments, useUp]
  repeat (first | split | omega)

@[legal_source] def art43 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 43, "0"⟩
  quotation := "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行。\n在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产。\n依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。"

@[legal_model] structure PriorityFacts where
  coveredAsset : Bool
  settlementCompleted : Bool
  inBankruptcy : Bool
  deriving DecidableEq

/-- 返回（优先用于结算交割且不得被强制，完成前不得动用，破产隔离）。 -/
@[legal_model] def priorityJudgments (p : PriorityFacts) : Bool × Bool × Bool :=
  (p.coveredAsset, p.coveredAsset && !p.settlementCompleted, p.coveredAsset)

@[legal_model] def priorityModel : LegalModel (PriorityFacts → Bool × Bool × Bool) :=
  ⟨{ source := art43, methods := [.literal],
     conclusion := "结算机构依业务规则收取、提取的保证金、权利金、结算担保金、风险准备金等资产优先用于结算和交割，不得被查封、冻结、扣押或强制执行；完成前任何人不得动用；依法结算交割不受参与方破产影响。",
     scopeNote := "只刻画资产范围命题与三项法定效果，不判断资产是否确属该条列举范围，也不计算优先清偿数额。",
     externalFacts := ["资产是否属于业务规则收取或提取的保证金、权利金、结算担保金、风险准备金等；结算交割是否完成；是否进入破产程序。"] },
   priorityJudgments⟩

theorem priority_iff (p : PriorityFacts) :
    (priorityModel.expected p).1 = true ↔ p.coveredAsset = true := by
  simp [priorityModel, priorityJudgments]

theorem use_before_completion_iff (p : PriorityFacts) :
    (priorityModel.expected p).2.1 = true ↔
      p.coveredAsset = true ∧ p.settlementCompleted = false := by
  simp [priorityModel, priorityJudgments]

theorem settled_assets_may_be_used (p : PriorityFacts) (h : p.settlementCompleted = true) :
    (priorityModel.expected p).2.1 = false := by
  simp [priorityModel, priorityJudgments, h]

theorem priority_survives_bankruptcy (p : PriorityFacts) :
    priorityModel.expected { p with inBankruptcy := true } = priorityModel.expected p := by
  simp [priorityModel, priorityJudgments]

@[legal_source] def art44 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 44, "1"⟩
  quotation := "期货合约到期时，交易者应当通过实物交割或者现金交割，了结到期未平仓合约。"

@[legal_model] structure DeliveryFacts where
  contractMature : Bool
  openPosition : Bool
  physical : Bool
  cash : Bool
  deriving DecidableEq

@[legal_model] def deliveryJudgments (d : DeliveryFacts) : Bool :=
  d.contractMature && d.openPosition && !d.physical && !d.cash

@[legal_model] def deliveryModel : LegalModel (DeliveryFacts → Bool) :=
  ⟨{ source := art44, methods := [.literal],
     conclusion := "到期的未平仓期货合约必须通过实物交割或现金交割了结；两者皆未采用即处于未了结状态。",
     scopeNote := "只判断到期未平仓合约是否未以两种法定方式了结，不判断交割组织、交割地点与违约处置。",
     externalFacts := ["合约是否到期、是否仍有未平仓头寸、是否完成实物或现金交割。"] },
   deliveryJudgments⟩

theorem delivery_outstanding_iff (d : DeliveryFacts) :
    deliveryModel.expected d = true ↔
      d.contractMature = true ∧ d.openPosition = true ∧ d.physical = false ∧ d.cash = false := by
  simp [deliveryModel, deliveryJudgments]
  grind

theorem physical_settles (d : DeliveryFacts) (h : d.physical = true) :
    deliveryModel.expected d = false := by
  simp [deliveryModel, deliveryJudgments, h]

theorem cash_settles (d : DeliveryFacts) (h : d.cash = true) :
    deliveryModel.expected d = false := by
  simp [deliveryModel, deliveryJudgments, h]

theorem closed_position_no_delivery_duty (d : DeliveryFacts) (h : d.openPosition = false) :
    deliveryModel.expected d = false := by
  simp [deliveryModel, deliveryJudgments, h]

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 45, "2"⟩
  quotation := "期货合约采取现金交割的，由期货结算机构以交割结算价为基础，划付持仓双方的盈亏款项。"

/-- 每手现金交割盈亏（元）：多头为交割结算价减开仓价，空头相反。 -/
@[legal_model] def cashPnlJudgments (entry settlementPrice : Int) (isLong : Bool) : Int :=
  if isLong then settlementPrice - entry else entry - settlementPrice

@[legal_model] def cashPnlModel : LegalModel (Int → Int → Bool → Int) :=
  ⟨{ source := art45p2, methods := [.literal],
     conclusion := "现金交割以交割结算价为基础在持仓双方之间划付盈亏，同一合约同一价差下多头与空头盈亏互为相反数，合计为零。",
     scopeNote := "只核验每手盈亏的零和与方向，不判断交割结算价如何形成、手续费与合约乘数。",
     assumptions := ["entry 为开仓价，settlementPrice 为交割结算价，二者以元的整数输入；按每手计算。"],
     externalFacts := ["开仓价、交割结算价、持仓方向。"] },
   cashPnlJudgments⟩

theorem long_short_zero_sum (entry settlementPrice : Int) :
    cashPnlModel.expected entry settlementPrice true +
      cashPnlModel.expected entry settlementPrice false = 0 := by
  simp [cashPnlModel, cashPnlJudgments]
  omega

theorem long_profit_iff (entry settlementPrice : Int) :
    0 < cashPnlModel.expected entry settlementPrice true ↔ entry < settlementPrice := by
  simp [cashPnlModel, cashPnlJudgments]

theorem short_profit_iff (entry settlementPrice : Int) :
    0 < cashPnlModel.expected entry settlementPrice false ↔ settlementPrice < entry := by
  simp [cashPnlModel, cashPnlJudgments]

theorem equal_price_zero_pnl (price : Int) :
    cashPnlModel.expected price price true = 0 ∧ cashPnlModel.expected price price false = 0 := by
  simp [cashPnlModel, cashPnlJudgments]

@[legal_source] def art47 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 47, "0"⟩
  quotation := "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置。\n交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置。"

@[legal_model] structure DeliveryDefault where
  participantDefault : Bool
  traderDefault : Bool
  warrantHeld : Bool
  deriving DecidableEq

/-- 返回（结算机构可处置，结算参与人可处置）。 -/
@[legal_model] def disposalJudgments (d : DeliveryDefault) : Bool × Bool :=
  (d.participantDefault && d.warrantHeld, d.traderDefault && d.warrantHeld)

@[legal_model] def disposalModel : LegalModel (DeliveryDefault → Bool × Bool) :=
  ⟨{ source := art47, methods := [.literal],
     conclusion := "结算参与人违约时由期货结算机构处置其标准仓单等权利凭证；交易者违约时由结算参与人处置交易者的标准仓单等权利凭证。",
     scopeNote := "只判断处置权的归属与前提，不判断处置方式、价格与剩余款项返还。",
     externalFacts := ["违约主体是结算参与人还是交易者、违约是否发生在交割过程中、是否持有标准仓单等权利凭证。"] },
   disposalJudgments⟩

theorem institution_disposal_iff (d : DeliveryDefault) :
    (disposalModel.expected d).1 = true ↔
      d.participantDefault = true ∧ d.warrantHeld = true := by
  simp [disposalModel, disposalJudgments]

theorem participant_disposal_iff (d : DeliveryDefault) :
    (disposalModel.expected d).2 = true ↔
      d.traderDefault = true ∧ d.warrantHeld = true := by
  simp [disposalModel, disposalJudgments]

theorem no_warrant_no_disposal (d : DeliveryDefault) (h : d.warrantHeld = false) :
    (disposalModel.expected d).1 = false ∧ (disposalModel.expected d).2 = false := by
  simp [disposalModel, disposalJudgments, h]

theorem participant_default_does_not_grant_trader_disposal (d : DeliveryDefault)
    (h : d.traderDefault = false) : (disposalModel.expected d).2 = false := by
  simp [disposalModel, disposalJudgments, h]

end CnLaw.Semantics.FuturesDerivatives.SettlementDelivery
