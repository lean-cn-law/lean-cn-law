import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》结算与交割

本文件核验第 39、41、42、43、44、45、47 条：

* 第 39 条：当日无负债结算与当日通知；
* 第 41 条：保证金不足时的追加、自行平仓与强行平仓；
* 第 42 条：结算参与人违约时，按假设的动用顺序计算各项用款与剩余缺口；
* 第 43 条：结算、交割财产优先用于结算和交割，破产隔离；
* 第 44 条：到期合约的实物或现金交割，标准化期权行权；
* 第 45 条：现金交割按交割结算价划付盈亏（每手、元）；
* 第 47 条：交割违约时对标准仓单等权利凭证的处置权。

金额与资源数额以同一种计量单位（元）输入。资源动用顺序由业务规则确定，
本文件只证明给定计算情景下的守恒与缺口，不假设具体保证金比例、结算价与合约乘数。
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
  deadlineExpired : Bool
  /-- 在规定或约定时间内已追加保证金或自行平仓。 -/
  addedOrClosed : Bool
  deriving DecidableEq

/-- 保证金不足且已通知、已给期限，期限届满仍未追加或自行平仓的，触发强行平仓前提。 -/
@[legal_model] def marginCallJudgments (m : MarginCall) : Bool :=
  m.belowStandard && m.notified && m.deadlineGiven && m.deadlineExpired && !m.addedOrClosed

@[legal_model] def marginCallModel : LegalModel (MarginCall → Bool) :=
  ⟨{ source := art41p1, methods := [.literal],
     supporting := [⟨art41p2, .relatedProvision, "第二款对交易者适用相同的通知、期限与未补足后强平结构，具体标准由约定确定。"⟩],
     conclusion := "保证金不足时先通知追加保证金或自行平仓；只有届期仍未追加或自行平仓才进入强行平仓。",
     scopeNote := "只判断强行平仓的触发前提，不判断业务规则与合同约定的具体标准，也不判断强行平仓执行的损失分配。",
     externalFacts := ["保证金是否低于适用标准、是否通知、是否给予期限、规定或约定期限是否届满、是否在期限内追加或自行平仓。"] },
   marginCallJudgments⟩

theorem margin_call_iff (m : MarginCall) :
    marginCallModel.expected m = true ↔
      m.belowStandard = true ∧ m.notified = true ∧ m.deadlineGiven = true ∧
        m.deadlineExpired = true ∧ m.addedOrClosed = false := by
  simp [marginCallModel, marginCallJudgments]
  grind

theorem before_deadline_not_forced (m : MarginCall) (h : m.deadlineExpired = false) :
    marginCallModel.expected m = false := by
  simp [marginCallModel, marginCallJudgments, h]

theorem uncured_at_expiry_triggers :
    marginCallModel.expected ⟨true, true, true, true, false⟩ = true := by
  decide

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

/-- 情景假设：先用参与人保证金，再用结算担保金，最后合并使用机构风险准备金和自有资金。
返回上述三段各自的动用额及未弥补缺口；第 42 条第 1 款未指定该顺序。 -/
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
     conclusion := "结算参与人违约时，期货结算机构按照业务规则动用相关资源完成结算；动用额与未弥补缺口之和等于初始缺口。",
     scopeNote := "仅计算假设顺序下的用款与缺口。守恒不证明法定顺位；实际顺序须查业务规则。机构以风险准备金、自有资金等完成结算时可依法追偿，模型不裁判追偿权或金额。",
     assumptions := ["本情景先用参与人保证金，再用结算担保金，最后合并使用机构风险准备金和自有资金。",
                     "各项资源以同一货币单位计，且仅就本次结算缺口一次动用，不重复计入。"],
     externalFacts := ["参与人保证金、结算担保金、结算机构风险准备金与自有资金数额、结算缺口。"] },
   defaultJudgments⟩

/-- 给定计算情景的金额守恒，与业务规则采用何种顺位是两个问题。 -/
theorem default_conservation (r : DefaultResources) :
    let x := defaultModel.expected r
    x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = r.deficit := by
  simp only [defaultModel, defaultJudgments, useUp]
  repeat (first | split | omega)

/-- 同一缺口改用结算担保金也能守恒；仅凭总额无法确定哪一项先用。 -/
theorem conservation_does_not_determine_order :
    let r : DefaultResources := ⟨1, 1, 1, 0, 1⟩
    let alternative : Nat × Nat × Nat × Nat := (0, 1, 0, 0)
    defaultModel.expected r = (1, 0, 0, 0) ∧ alternative ≠ defaultModel.expected r ∧
      alternative.2.1 ≤ r.guaranteeFund ∧
      alternative.1 + alternative.2.1 + alternative.2.2.1 + alternative.2.2.2 = r.deficit := by
  decide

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

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 43, "1"⟩
  quotation := "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行。"

@[legal_source] def art43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 43, "2"⟩
  quotation := "在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产。"

@[legal_source] def art43p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 43, "3"⟩
  quotation := "依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。"

@[legal_model] structure PriorityFacts where
  /-- 第一款：结算机构依业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等。 -/
  ruleCollectedAsset : Bool
  /-- 第二款的两类财产分别核定，均不以第一款适用为前提。 -/
  performanceAndDeliveryMargin : Bool
  propertyInDelivery : Bool
  settlementCompleted : Bool
  lawfulSettlementDelivery : Bool
  inBankruptcy : Bool
  deriving DecidableEq

/-- 返回（第一款优先用途及禁止强制措施，第二款完成前禁用，第三款依法结算交割受破产隔离保护）。
第三项表示保护的适用范围，参与方进入破产程序前后均可判断。 -/
@[legal_model] def priorityJudgments (p : PriorityFacts) : Bool × Bool × Bool :=
  (p.ruleCollectedAsset,
   (p.performanceAndDeliveryMargin || p.propertyInDelivery) && !p.settlementCompleted,
   p.lawfulSettlementDelivery)

@[legal_model] def priorityModel : LegalModel (PriorityFacts → Bool × Bool × Bool) :=
  ⟨{ source := art43p1, methods := [.literal],
     supporting := [⟨art43p2, .relatedProvision, "第二款另定完成前禁止动用的财产范围。"⟩,
                    ⟨art43p3, .relatedProvision, "第三款保护依法进行的结算和交割。"⟩],
     conclusion := "第一款资产优先用于结算和交割，不得被查封、冻结、扣押或强制执行；完成前不得动用用于担保履约和交割的保证金、进入交割环节的交割财产；依法进行的结算和交割不因参与方依法破产而中止、无效或撤销。",
     scopeNote := "分别判断两款财产保护及第三款对结算交割的保护。禁令不适用不产生动用授权，破产隔离只排除因参与方进入破产程序而发生的影响。",
     externalFacts := ["是否为结算机构依业务规则收取和提取的第一款资产，是否为担保履约和交割的保证金，是否为已进入交割环节的交割财产。",
                       "结算和交割是否完成、是否依法进行、参与结算的任何一方是否依法进入破产程序。"] },
   priorityJudgments⟩

theorem priority_iff (p : PriorityFacts) :
    (priorityModel.expected p).1 = true ↔ p.ruleCollectedAsset = true := by
  simp [priorityModel, priorityJudgments]

theorem use_before_completion_barred_iff (p : PriorityFacts) :
    (priorityModel.expected p).2.1 = true ↔
      (p.performanceAndDeliveryMargin = true ∨ p.propertyInDelivery = true) ∧
        p.settlementCompleted = false := by
  simp [priorityModel, priorityJudgments]

theorem completion_ends_use_bar (p : PriorityFacts) (h : p.settlementCompleted = true) :
    (priorityModel.expected p).2.1 = false := by
  simp [priorityModel, priorityJudgments, h]

theorem bankruptcy_protection_iff (p : PriorityFacts) :
    (priorityModel.expected p).2.2 = true ↔ p.lawfulSettlementDelivery = true := by
  simp [priorityModel, priorityJudgments]

theorem lawful_settlement_protected (p : PriorityFacts) (h : p.lawfulSettlementDelivery = true) :
    (priorityModel.expected { p with inBankruptcy := false }).2.2 = true ∧
    (priorityModel.expected { p with inBankruptcy := true }).2.2 = true := by
  simp [priorityModel, priorityJudgments, h]

/-- 完成前：仅第一款的风险准备金、仅第二款的交割财产、同时落入两款的保证金。 -/
theorem asset_scopes_distinct (lawful bankrupt : Bool) :
    priorityModel.expected ⟨true, false, false, false, lawful, bankrupt⟩ = (true, false, lawful) ∧
    priorityModel.expected ⟨false, false, true, false, lawful, bankrupt⟩ = (false, true, lawful) ∧
    priorityModel.expected ⟨true, true, false, false, lawful, bankrupt⟩ = (true, true, lawful) := by
  simp [priorityModel, priorityJudgments]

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

@[legal_source] def art47p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 47, "1"⟩
  quotation := "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置。"

@[legal_source] def art47p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 47, "2"⟩
  quotation := "交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置。"

@[legal_model] structure DeliveryDefault where
  participantDefault : Bool
  traderDefault : Bool
  participantHasWarrant : Bool
  traderHasWarrant : Bool
  deriving DecidableEq

/-- 返回（结算机构可处置参与人的凭证，结算参与人可处置交易者的凭证）。 -/
@[legal_model] def disposalJudgments (d : DeliveryDefault) : Bool × Bool :=
  (d.participantDefault && d.participantHasWarrant, d.traderDefault && d.traderHasWarrant)

@[legal_model] def disposalModel : LegalModel (DeliveryDefault → Bool × Bool) :=
  ⟨{ source := art47p1, methods := [.literal],
     supporting := [⟨art47p2, .relatedProvision, "第二款规定结算参与人对违约交易者名下凭证的处置权。"⟩],
     conclusion := "交割过程中，结算参与人违约时，期货结算机构有权处置该参与人的标准仓单等权利凭证；交易者违约时，结算参与人有权处置该交易者的权利凭证。",
     scopeNote := "分别判断针对各违约主体名下凭证的处置权，可同时核验双方违约；不判断处置方式、价格与剩余款项返还。",
     externalFacts := ["结算参与人、交易者是否各自在交割过程中违约，各自名下是否有标准仓单等合约标的物权利凭证。"] },
   disposalJudgments⟩

theorem institution_disposal_iff (d : DeliveryDefault) :
    (disposalModel.expected d).1 = true ↔
      d.participantDefault = true ∧ d.participantHasWarrant = true := by
  simp [disposalModel, disposalJudgments]

theorem participant_disposal_iff (d : DeliveryDefault) :
    (disposalModel.expected d).2 = true ↔
      d.traderDefault = true ∧ d.traderHasWarrant = true := by
  simp [disposalModel, disposalJudgments]

theorem no_warrant_no_disposal (d : DeliveryDefault)
    (hp : d.participantHasWarrant = false) (ht : d.traderHasWarrant = false) :
    (disposalModel.expected d).1 = false ∧ (disposalModel.expected d).2 = false := by
  simp [disposalModel, disposalJudgments, hp, ht]

theorem both_default_disposal_by_owner (participant trader : Bool) :
    disposalModel.expected ⟨true, true, participant, trader⟩ = (participant, trader) := by
  simp [disposalModel, disposalJudgments]

theorem participant_default_does_not_grant_trader_disposal (d : DeliveryDefault)
    (h : d.traderDefault = false) : (disposalModel.expected d).2 = false := by
  simp [disposalModel, disposalJudgments, h]

end CnLaw.Semantics.FuturesDerivatives.SettlementDelivery
