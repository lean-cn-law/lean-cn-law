import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》期货交易规则

本文件核验第 18、20、21、22、23、24、28 条：

* 第 18 条：账户实名制与出借、借用账户的禁止；
* 第 20 条：交易指令应当明确、具体、全面；
* 第 21 条：程序化交易报告义务与不得影响系统安全、正常交易秩序；
* 第 22 条：标准化期权卖方保证金、买方权利金，以及保证金形式的适格性；
* 第 23 条：持仓限额与套期保值豁免；
* 第 24 条：实际控制关系报备；
* 第 28 条：不得违规使用信贷资金、财政资金进行期货交易。

各项均以布尔事实表示“是否具备该条件”，未知事实由外部核定后代入；
限额以合约手数为最小计量单位，不对合约乘数或价格作假设。
-/

namespace CnLaw.Semantics.FuturesDerivatives.TradingRules

open CnLaw

@[legal_source] def art18p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 18, "1"⟩
  quotation := "期货交易实行账户实名制。交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户。"

@[legal_source] def art18p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 18, "2"⟩
  quotation := "任何单位和个人不得违反规定，出借自己的期货账户或者借用他人的期货账户从事期货交易。"

@[legal_model] structure AccountFacts where
  identityDoc : Bool
  realName : Bool
  lendOut : Bool
  borrow : Bool
  violatesRules : Bool
  deriving DecidableEq

/-- 返回（账户开立合规，出借违规，借用违规）。 -/
@[legal_model] def moduleJudgments (a : AccountFacts) : Bool × Bool × Bool :=
  (a.identityDoc && a.realName && !(a.violatesRules && (a.lendOut || a.borrow)),
   a.violatesRules && a.lendOut,
   a.violatesRules && a.borrow)

@[legal_model] def statuteModel : LegalModel (AccountFacts → Bool × Bool × Bool) :=
  ⟨{ source := art18p1, methods := [.literal],
     supporting := [⟨art18p2, .relatedProvision, "第二款禁止违反规定出借或借用账户，违反规定是违规的前提。"⟩],
     conclusion := "开户以本人名义并持合法身份证件为要件；只有违反规定出借或借用他人账户才构成第二款违规。",
     scopeNote := "只判断账户实名与出借、借用行为，不判断开户机构审核程序和其他法律责任。",
     externalFacts := ["是否持合法身份证件、是否以本人名义开户、是否违反规定出借或借用账户。"] },
   moduleJudgments⟩

theorem account_lawful_iff (a : AccountFacts) :
    (statuteModel.expected a).1 = true ↔
      a.identityDoc = true ∧ a.realName = true ∧
        (a.violatesRules = false ∨ (a.lendOut = false ∧ a.borrow = false)) := by
  simp [statuteModel, moduleJudgments]
  grind

theorem lending_violation_iff (a : AccountFacts) :
    (statuteModel.expected a).2.1 = true ↔ a.violatesRules = true ∧ a.lendOut = true := by
  simp [statuteModel, moduleJudgments]

theorem borrowing_violation_iff (a : AccountFacts) :
    (statuteModel.expected a).2.2 = true ↔ a.violatesRules = true ∧ a.borrow = true := by
  simp [statuteModel, moduleJudgments]

theorem identity_doc_required (a : AccountFacts) (h : a.identityDoc = false) :
    (statuteModel.expected a).1 = false := by
  simp [statuteModel, moduleJudgments, h]

theorem compliant_lending_not_violation (a : AccountFacts) (h : a.violatesRules = false) :
    (statuteModel.expected a).2.1 = false ∧ (statuteModel.expected a).2.2 = false := by
  simp [statuteModel, moduleJudgments, h]

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 20, "1"⟩
  quotation := "交易者委托期货经营机构进行交易的，可以通过书面、电话、自助终端、网络等方式下达交易指令。交易指令应当明确、具体、全面。"

@[legal_model] structure OrderFacts where
  clear : Bool
  specific : Bool
  comprehensive : Bool
  deriving DecidableEq

@[legal_model] def orderJudgments (o : OrderFacts) : Bool :=
  o.clear && o.specific && o.comprehensive

@[legal_model] def orderModel : LegalModel (OrderFacts → Bool) :=
  ⟨{ source := art20, methods := [.literal],
     conclusion := "交易指令应当同时明确、具体、全面，三项缺一即不满足本条的指令要求。",
     scopeNote := "只判断指令内容的三项品质要求，不判断下单渠道形式是否有效，也不判断指令是否已经执行。",
     externalFacts := ["指令内容是否明确、具体、全面。"] },
   orderJudgments⟩

theorem order_iff (o : OrderFacts) :
    orderModel.expected o = true ↔
      o.clear = true ∧ o.specific = true ∧ o.comprehensive = true := by
  simp [orderModel, orderJudgments]
  grind

theorem ambiguous_order_rejected (o : OrderFacts) (h : o.clear = false) :
    orderModel.expected o = false := by
  simp [orderModel, orderJudgments, h]

theorem incomplete_order_rejected (o : OrderFacts) (h : o.comprehensive = false) :
    orderModel.expected o = false := by
  simp [orderModel, orderJudgments, h]

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 21, "1"⟩
  quotation := "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院期货监督管理机构的规定，并向期货交易场所报告，不得影响期货交易场所系统安全或者正常交易秩序。"

@[legal_model] structure ProgramFacts where
  reported : Bool
  systemSafe : Bool
  normalOrder : Bool
  deriving DecidableEq

@[legal_model] def programJudgments (p : ProgramFacts) : Bool :=
  p.reported && p.systemSafe && p.normalOrder

@[legal_model] def programModel : LegalModel (ProgramFacts → Bool) :=
  ⟨{ source := art21, methods := [.literal],
     conclusion := "程序化交易须向期货交易场所报告，且不得影响交易场所系统安全或者正常交易秩序。",
     scopeNote := "只判断报告与两类不得影响的后果，不判断程序算法内容与是否符合证监会具体规定。",
     externalFacts := ["是否通过计算机程序自动生成或下达指令、是否已向期货交易场所报告、是否影响系统安全或正常交易秩序。"] },
   programJudgments⟩

theorem program_iff (p : ProgramFacts) :
    programModel.expected p = true ↔
      p.reported = true ∧ p.systemSafe = true ∧ p.normalOrder = true := by
  simp [programModel, programJudgments]
  grind

theorem unreported_program_violation (p : ProgramFacts) (h : p.reported = false) :
    programModel.expected p = false := by
  simp [programModel, programJudgments, h]

theorem system_harm_violation (p : ProgramFacts) (h : p.systemSafe = false) :
    programModel.expected p = false := by
  simp [programModel, programJudgments, h]

@[legal_source] def art22p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 22, "4"⟩
  quotation := "交易者进行标准化期权合约交易的，卖方应当缴纳保证金，买方应当支付权利金。"

@[legal_source] def art22p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 22, "5"⟩
  quotation := "前款所称权利金是指买方支付的用于购买标准化期权合约的资金。"

@[legal_model] structure OptionDuty where
  isSeller : Bool
  isBuyer : Bool
  marginPosted : Bool
  premiumPaid : Bool
  deriving DecidableEq

/-- 标准化期权交易中，卖方缴纳保证金、买方支付权利金。 -/
@[legal_model] def optionJudgments (o : OptionDuty) : Bool :=
  (!o.isSeller || o.marginPosted) && (!o.isBuyer || o.premiumPaid)

@[legal_model] def optionModel : LegalModel (OptionDuty → Bool) :=
  ⟨{ source := art22p4, methods := [.literal],
     supporting := [⟨art22p5, .relatedProvision, "第五款把权利金界定为买方为购买标准化期权合约支付的资金。"⟩],
     conclusion := "标准化期权合约交易中，卖方缴纳保证金，买方支付权利金；两项义务按交易者在交易中的方向分别适用。",
     scopeNote := "只核验两项金钱义务的方向，不判断保证金比例、权利金金额及结算机构、结算参与人的收取关系。",
     externalFacts := ["交易者属于卖方还是买方、是否已缴纳保证金或支付权利金。"] },
   optionJudgments⟩

theorem option_duty_iff (o : OptionDuty) :
    optionModel.expected o = true ↔
      (o.isSeller = false ∨ o.marginPosted = true) ∧
        (o.isBuyer = false ∨ o.premiumPaid = true) := by
  simp [optionModel, optionJudgments]

theorem seller_margin_duty (o : OptionDuty) (h : o.isSeller = true) :
    optionModel.expected o = true ↔ o.marginPosted = true ∧
      (o.isBuyer = false ∨ o.premiumPaid = true) := by
  simp [optionModel, optionJudgments, h]

theorem buyer_premium_duty (o : OptionDuty) (h : o.isBuyer = true) :
    optionModel.expected o = true ↔ o.premiumPaid = true ∧
      (o.isSeller = false ∨ o.marginPosted = true) := by
  simp [optionModel, optionJudgments, h]
  grind

theorem seller_without_margin_fails (o : OptionDuty) (hs : o.isSeller = true)
    (hm : o.marginPosted = false) : optionModel.expected o = false := by
  simp [optionModel, optionJudgments, hs, hm]

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 22, "2"⟩
  quotation := "保证金的形式包括现金，国债、股票、基金份额、标准仓单等流动性强的有价证券，以及国务院期货监督管理机构规定的其他财产。以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行。"

@[legal_model] structure MarginForm where
  cash : Bool
  treasuryBond : Bool
  stock : Bool
  fundShare : Bool
  standardWarrant : Bool
  otherApproved : Bool
  deriving DecidableEq

@[legal_model] def marginFormJudgments (m : MarginForm) : Bool :=
  m.cash || m.treasuryBond || m.stock || m.fundShare || m.standardWarrant || m.otherApproved

@[legal_model] def marginFormModel : LegalModel (MarginForm → Bool) :=
  ⟨{ source := art22p2, methods := [.literal],
     conclusion := "现金、国债、股票、基金份额、标准仓单以及其他经证监会规定的财产均可作为保证金形式，满足其一即属适格形式。",
     scopeNote := "只判断保证金形式是否在列举范围内，不判断有价证券质押是否已经依法设立，也不规定保证金比例。",
     externalFacts := ["保证金的实际财产形式；其他财产是否经证监会规定。"] },
   marginFormJudgments⟩

theorem margin_form_iff (m : MarginForm) :
    marginFormModel.expected m = true ↔
      m.cash = true ∨ m.treasuryBond = true ∨ m.stock = true ∨ m.fundShare = true ∨
        m.standardWarrant = true ∨ m.otherApproved = true := by
  simp [marginFormModel, marginFormJudgments]
  grind

theorem cash_margin_eligible (m : MarginForm) (h : m.cash = true) :
    marginFormModel.expected m = true := by
  rw [margin_form_iff]; exact Or.inl h

theorem nonlisted_margin_ineligible (m : MarginForm)
    (h1 : m.cash = false) (h2 : m.treasuryBond = false) (h3 : m.stock = false)
    (h4 : m.fundShare = false) (h5 : m.standardWarrant = false) (h6 : m.otherApproved = false) :
    marginFormModel.expected m = false := by
  simp [marginFormModel, marginFormJudgments, h1, h2, h3, h4, h5, h6]

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 23, "1"⟩
  quotation := "期货交易实行持仓限额制度，防范合约持仓过度集中的风险。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 23, "2"⟩
  quotation := "从事套期保值等风险管理活动的，可以申请持仓限额豁免。"

@[legal_model] structure PositionFacts where
  position : Nat
  limit : Nat
  hedgingExempt : Bool
  deriving DecidableEq

/-- 持仓在限额内，或者已获得套期保值持仓限额豁免，即不受限额违反判断。 -/
@[legal_model] def positionJudgments (p : PositionFacts) : Bool :=
  decide (p.position ≤ p.limit) || p.hedgingExempt

@[legal_model] def positionModel : LegalModel (PositionFacts → Bool) :=
  ⟨{ source := art23p1, methods := [.literal],
     supporting := [⟨art23p2, .relatedProvision, "第二款允许从事套期保值等风险管理活动的主体申请持仓限额豁免。"⟩],
     conclusion := "持仓数量不超过限额即合规；从事套期保值等风险管理活动并获豁免的，不因超过一般限额而违反本条。",
     scopeNote := "只核验数量上限与豁免两项，不判断套期保值是否成立，也不规定具体限额标准与豁免审批程序。",
     externalFacts := ["持仓手数、适用限额、是否获批持仓限额豁免。"] },
   positionJudgments⟩

theorem position_lawful_iff (p : PositionFacts) :
    positionModel.expected p = true ↔ p.position ≤ p.limit ∨ p.hedgingExempt = true := by
  simp [positionModel, positionJudgments]

theorem at_limit_ok (p : PositionFacts) (h : p.position = p.limit) :
    positionModel.expected p = true := by
  simp [positionModel, positionJudgments, h]

theorem exempt_always_lawful (p : PositionFacts) (h : p.hedgingExempt = true) :
    positionModel.expected p = true := by
  simp [positionModel, positionJudgments, h]

theorem over_limit_without_exemption_fails (p : PositionFacts)
    (h : p.limit < p.position) (he : p.hedgingExempt = false) :
    positionModel.expected p = false := by
  simp [positionModel, positionJudgments, he]
  omega

theorem limit_plus_one_fails (p : PositionFacts) (h : p.position = p.limit + 1)
    (he : p.hedgingExempt = false) : positionModel.expected p = false := by
  simp [positionModel, positionJudgments, he]
  omega

@[legal_source] def art24 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 24, "1"⟩
  quotation := "期货交易实行交易者实际控制关系报备管理制度。交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系。"

@[legal_model] structure ControlFacts where
  actualControl : Bool
  reported : Bool
  deriving DecidableEq

@[legal_model] def controlJudgments (c : ControlFacts) : Bool :=
  c.actualControl && !c.reported

@[legal_model] def controlModel : LegalModel (ControlFacts → Bool) :=
  ⟨{ source := art24, methods := [.literal],
     conclusion := "存在实际控制关系而未报备的，构成报备义务违反；不存在实际控制关系时本条的报备义务不触发。",
     scopeNote := "只判断是否存在实际控制关系与是否报备，不判断实际控制关系的认定标准。",
     externalFacts := ["是否存在实际控制关系、是否已向期货经营机构或期货交易场所报备。"] },
   controlJudgments⟩

theorem control_violation_iff (c : ControlFacts) :
    controlModel.expected c = true ↔ c.actualControl = true ∧ c.reported = false := by
  simp [controlModel, controlJudgments]

theorem reported_control_ok (c : ControlFacts) (h : c.reported = true) :
    controlModel.expected c = false := by
  simp [controlModel, controlJudgments, h]

theorem no_control_no_report_duty (c : ControlFacts) (h : c.actualControl = false) :
    controlModel.expected c = false := by
  simp [controlModel, controlJudgments, h]

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 28, "1"⟩
  quotation := "任何单位和个人不得违规使用信贷资金、财政资金进行期货交易。"

@[legal_model] structure FundFacts where
  credit : Bool
  fiscal : Bool
  violatesRules : Bool
  deriving DecidableEq

@[legal_model] def fundJudgments (f : FundFacts) : Bool :=
  f.violatesRules && (f.credit || f.fiscal)

@[legal_model] def fundModel : LegalModel (FundFacts → Bool) :=
  ⟨{ source := art28, methods := [.literal],
     conclusion := "违反规定使用信贷资金或财政资金进行期货交易即构成违规；合规使用不在本条禁止范围。",
     scopeNote := "只判断资金性质与违规性两项，不判断“违规”的具体规范来源，也不判断资金数额。",
     externalFacts := ["资金是否属于信贷资金或财政资金、使用行为是否违反规定。"] },
   fundJudgments⟩

theorem fund_violation_iff (f : FundFacts) :
    fundModel.expected f = true ↔ f.violatesRules = true ∧
      (f.credit = true ∨ f.fiscal = true) := by
  simp [fundModel, fundJudgments]

theorem credit_violation (f : FundFacts) (hc : f.credit = true) (hv : f.violatesRules = true) :
    fundModel.expected f = true := by
  rw [fund_violation_iff]; exact ⟨hv, Or.inl hc⟩

theorem fiscal_violation (f : FundFacts) (hf : f.fiscal = true) (hv : f.violatesRules = true) :
    fundModel.expected f = true := by
  rw [fund_violation_iff]; exact ⟨hv, Or.inr hf⟩

theorem compliant_fund_use_ok (f : FundFacts) (h : f.violatesRules = false) :
    fundModel.expected f = false := by
  simp [fundModel, fundJudgments, h]

end CnLaw.Semantics.FuturesDerivatives.TradingRules
