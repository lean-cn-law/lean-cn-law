import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》市场结构与交易方式

2022 年 4 月 20 日通过，2022 年 8 月 1 日施行。本文件核验：

* 第 3 条：期货交易与衍生品交易的标的分类；
* 第 4 条第 4 款：套期保值的构成；
* 第 11 条：期货交易场所与衍生品交易方式；
* 第 30 条：衍生品交易场所的审批与交易规则批准；
* 第 32 条：主协议项下文件的单一协议性；
* 第 35 条：终止净额结算及其破产隔离；
* 第 37 条：中央对手方集中结算财产的优先性与破产隔离。

模型以布尔事实判定“是否落入某项法定范畴或是否满足某项规定”，
不把市场价格、合约经济实质等开放判断写死；这些事实作为外部输入保持。
金额不入本文件；期限与金额见 `InstitutionPrudential` 与 `LiabilityBands`。
-/

namespace CnLaw.Semantics.FuturesDerivatives

open CnLaw

@[legal_source] def art3p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 3, "1"⟩
  quotation := "本法所称期货交易，是指以期货合约或者标准化期权合约为交易标的的交易活动。"

@[legal_source] def art3p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 3, "2"⟩
  quotation := "本法所称衍生品交易，是指期货交易以外的，以互换合约、远期合约和非标准化期权合约及其组合为交易标的的交易活动。"

/-- 一项交易按第 3 条两款所用的合约类型核对其标的是否落入各自定义。 -/
@[legal_model] structure Instrument where
  futuresContract : Bool
  standardizedOption : Bool
  swap : Bool
  forward : Bool
  nonStandardizedOption : Bool
  combination : Bool
  deriving DecidableEq

/-- 第 3 条前两款的分类判断，返回（期货交易，衍生品交易）。 -/
@[legal_model] def moduleJudgments (i : Instrument) : Bool × Bool :=
  let futures := i.futuresContract || i.standardizedOption
  let derivatives := !futures && (i.swap || i.forward || i.nonStandardizedOption || i.combination)
  (futures, derivatives)

@[legal_model] def statuteModel : LegalModel (Instrument → Bool × Bool) :=
  ⟨{ source := art3p1, methods := [.literal],
     supporting := [⟨art3p2, .relatedProvision, "第二款把衍生品交易限定为期货交易以外的交易，两类判据在同一个分类函数中依次使用。"⟩],
     conclusion := "期货交易以期货合约或标准化期权合约为标的；衍生品交易限于前项以外、以互换、远期、非标准化期权及其组合为标的的交易。",
     scopeNote := "只做品种标的的归类，不判断交易实际是否在合法场所进行，也不判断合约有效性与监管审批。",
     externalFacts := ["合同文本所载标的类型；是否属于标准化合约；是否以组合为标的。"] },
   moduleJudgments⟩

theorem futures_iff (i : Instrument) :
    (statuteModel.expected i).1 = true ↔ i.futuresContract = true ∨ i.standardizedOption = true := by
  simp [statuteModel, moduleJudgments]

theorem derivatives_iff (i : Instrument) :
    (statuteModel.expected i).2 = true ↔
      (i.futuresContract = false ∧ i.standardizedOption = false) ∧
        (i.swap = true ∨ i.forward = true ∨ i.nonStandardizedOption = true ∨ i.combination = true) := by
  simp [statuteModel, moduleJudgments]
  grind

theorem never_both (i : Instrument) :
    ¬((statuteModel.expected i).1 = true ∧ (statuteModel.expected i).2 = true) := by
  simp [statuteModel, moduleJudgments]
  grind

theorem standardized_option_is_futures (i : Instrument) (h : i.standardizedOption = true) :
    (statuteModel.expected i).1 = true := by
  rw [futures_iff]; exact Or.inr h

theorem forward_alone_is_derivatives (i : Instrument) (h : i.forward = true)
    (hf : i.futuresContract = false) (ho : i.standardizedOption = false) :
    (statuteModel.expected i).2 = true := by
  rw [derivatives_iff]; exact ⟨⟨hf, ho⟩, Or.inr (Or.inl h)⟩

theorem futures_contract_alone_is_futures (i : Instrument) (h : i.futuresContract = true) :
    (statuteModel.expected i).1 = true := by
  rw [futures_iff]; exact Or.inl h

theorem nonstandard_option_alone_is_derivatives (i : Instrument)
    (h : i.nonStandardizedOption = true)
    (hf : i.futuresContract = false) (ho : i.standardizedOption = false) :
    (statuteModel.expected i).2 = true := by
  rw [derivatives_iff]; exact ⟨⟨hf, ho⟩, Or.inr (Or.inr (Or.inl h))⟩

theorem futures_contract_excludes_derivatives (i : Instrument) (h : i.futuresContract = true) :
    (statuteModel.expected i).2 = false := by
  simp [statuteModel, moduleJudgments, h]

theorem no_underlying_is_unclassified (i : Instrument)
    (hf : i.futuresContract = false) (ho : i.standardizedOption = false)
    (hs : i.swap = false) (hfw : i.forward = false)
    (hn : i.nonStandardizedOption = false) (hc : i.combination = false) :
    (statuteModel.expected i).1 = false ∧ (statuteModel.expected i).2 = false := by
  simp [statuteModel, moduleJudgments, hf, ho, hs, hfw, hn, hc]

@[legal_source] def art4p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 4, "4"⟩
  quotation := "本法所称套期保值，是指交易者为管理因其资产、负债等价值变化产生的风险而达成与上述资产、负债等基本吻合的期货交易和衍生品交易的活动。"

@[legal_model] structure HedgeFacts where
  forValueRisk : Bool
  matchesUnderlying : Bool
  isFuturesOrDerivativesTrade : Bool
  deriving DecidableEq

@[legal_model] def hedgeJudgments (h : HedgeFacts) : Bool :=
  h.forValueRisk && h.matchesUnderlying && h.isFuturesOrDerivativesTrade

@[legal_model] def hedgeModel : LegalModel (HedgeFacts → Bool) :=
  ⟨{ source := art4p4, methods := [.literal],
     conclusion := "套期保值须同时满足：为管理资产、负债等价值变化风险，交易与标的资产、负债基本吻合，且属于期货或衍生品交易。",
     scopeNote := "不判断交易是否实际降低风险，也不判断会计上的套期有效性。",
     externalFacts := ["交易目的、标的吻合程度、是否属于期货或衍生品交易。"] },
   hedgeJudgments⟩

theorem hedge_iff (h : HedgeFacts) :
    hedgeModel.expected h = true ↔
      h.forValueRisk = true ∧ h.matchesUnderlying = true ∧ h.isFuturesOrDerivativesTrade = true := by
  simp [hedgeModel, hedgeJudgments]
  grind

theorem hedge_requires_match (h : HedgeFacts) (hh : hedgeModel.expected h = true) :
    h.matchesUnderlying = true := by
  have := (hedge_iff h).mp hh
  exact this.2.1

theorem hedge_mismatch_is_not_hedge (h : HedgeFacts) (hm : h.matchesUnderlying = false) :
    hedgeModel.expected h = false := by
  simp [hedgeModel, hedgeJudgments, hm]

theorem hedge_purpose_required (h : HedgeFacts) (hp : h.forValueRisk = false) :
    hedgeModel.expected h = false := by
  simp [hedgeModel, hedgeJudgments, hp]

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 11, "1"⟩
  quotation := "期货交易应当在依法设立的期货交易所或者国务院期货监督管理机构依法批准组织开展期货交易的其他期货交易场所（以下统称期货交易场所），采用公开的集中交易方式或者国务院期货监督管理机构批准的其他方式进行。"

@[legal_source] def art11p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 11, "2"⟩
  quotation := "禁止在期货交易场所之外进行期货交易。"

@[legal_source] def art11p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 11, "3"⟩
  quotation := "衍生品交易，可以采用协议交易或者国务院规定的其他交易方式进行。"

@[legal_model] structure VenueFacts where
  approvedVenue : Bool
  publicCentralized : Bool
  csrcApprovedMethod : Bool
  agreementTrade : Bool
  stateCouncilOtherMethod : Bool
  deriving DecidableEq

/-- 第 11 条：期货交易的场所与方式要求，以及衍生品交易方式。 -/
@[legal_model] def venueJudgments (v : VenueFacts) : Bool × Bool :=
  let futuresLawful := v.approvedVenue && (v.publicCentralized || v.csrcApprovedMethod)
  let derivativesLawful := v.agreementTrade || v.stateCouncilOtherMethod
  (futuresLawful, derivativesLawful)

@[legal_model] def venueModel : LegalModel (VenueFacts → Bool × Bool) :=
  ⟨{ source := art11p1, methods := [.literal],
     supporting := [⟨art11p2, .relatedProvision, "第二款绝对禁止场外期货交易，对应第一款场所要件的必要性。"⟩,
       ⟨art11p3, .relatedProvision, "第三款单独规定衍生品交易方式，不与期货交易方式混用。"⟩],
     conclusion := "期货交易须在依法设立的期货交易场所并以公开集中方式或证监会批准的其他方式进行；场所之外一律禁止。衍生品交易可采协议交易或国务院规定的其他方式。",
     scopeNote := "只核验场所与方式两项形式要件，不判断交易品种注册、参与者资格与实际成交结果。",
     externalFacts := ["交易场所是否依法设立并获批准；交易方式是否公开集中或经批准；衍生品是否属于协议交易或国务院规定的其他方式。"] },
   venueJudgments⟩

theorem futures_venue_iff (v : VenueFacts) :
    (venueModel.expected v).1 = true ↔
      v.approvedVenue = true ∧ (v.publicCentralized = true ∨ v.csrcApprovedMethod = true) := by
  simp [venueModel, venueJudgments, Bool.and_eq_true, Bool.or_eq_true]

theorem off_venue_prohibited_iff (v : VenueFacts) :
    (venueModel.expected v).1 = false ↔
      v.approvedVenue = false ∨ (v.publicCentralized = false ∧ v.csrcApprovedMethod = false) := by
  simp [venueModel, venueJudgments, Bool.or_eq_true, Bool.and_eq_true]
  grind

theorem approved_venue_required (v : VenueFacts) (hv : (venueModel.expected v).1 = true) :
    v.approvedVenue = true := by
  have := (futures_venue_iff v).mp hv
  exact this.1

theorem other_method_requires_approval (v : VenueFacts)
    (h : v.publicCentralized = false) (hv : (venueModel.expected v).1 = true) :
    v.csrcApprovedMethod = true := by
  have h1 := (futures_venue_iff v).mp hv
  have h2 := h1.2
  simp [h] at h2
  exact h2

theorem derivatives_method_iff (v : VenueFacts) :
    (venueModel.expected v).2 = true ↔
      v.agreementTrade = true ∨ v.stateCouncilOtherMethod = true := by
  simp [venueModel, venueJudgments]

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 30, "1"⟩
  quotation := "依法设立的场所，经国务院授权的部门或者国务院期货监督管理机构审批，可以组织开展衍生品交易。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 30, "2"⟩
  quotation := "组织开展衍生品交易的场所制定的交易规则，应当公平保护交易参与各方合法权益和防范市场风险，并报国务院授权的部门或者国务院期货监督管理机构批准。"

@[legal_model] structure OrganizeFacts where
  establishedVenue : Bool
  approvedByAuthorizedDept : Bool
  approvedByCSRC : Bool
  rulesFairAndProtect : Bool
  rulesRiskPrevent : Bool
  rulesApproved : Bool
  deriving DecidableEq

@[legal_model] def organizeJudgments (o : OrganizeFacts) : Bool × Bool :=
  let mayOrganize := o.establishedVenue ∧ (o.approvedByAuthorizedDept || o.approvedByCSRC)
  let rulesLawful := o.rulesFairAndProtect && o.rulesRiskPrevent && o.rulesApproved
  (mayOrganize, rulesLawful)

@[legal_model] def organizeModel : LegalModel (OrganizeFacts → Bool × Bool) :=
  ⟨{ source := art30p1, methods := [.literal],
     supporting := [⟨art30p2, .relatedProvision, "第二款对交易规则另设公平保护、防范风险与批准三项要求。"⟩],
     conclusion := "依法设立且经授权部门或证监会审批的场所方可组织衍生品交易；其交易规则须公平保护参与各方、防范市场风险并报批准。",
     scopeNote := "只判断组织衍生品交易的场所资格与交易规则批准，不判断具体交易品种与参与者适当性。",
     externalFacts := ["场所是否依法设立、审批机关、交易规则内容与批准情况。"] },
   organizeJudgments⟩

theorem organize_iff (o : OrganizeFacts) :
    (organizeModel.expected o).1 = true ↔
      o.establishedVenue = true ∧
        (o.approvedByAuthorizedDept = true ∨ o.approvedByCSRC = true) := by
  simp [organizeModel, organizeJudgments, Bool.and_eq_true, Bool.or_eq_true]

theorem rules_iff (o : OrganizeFacts) :
    (organizeModel.expected o).2 = true ↔
      o.rulesFairAndProtect = true ∧ o.rulesRiskPrevent = true ∧ o.rulesApproved = true := by
  simp [organizeModel, organizeJudgments]
  grind

theorem organize_requires_approval (o : OrganizeFacts)
    (h : (organizeModel.expected o).1 = true) :
    o.approvedByAuthorizedDept = true ∨ o.approvedByCSRC = true :=
  (organize_iff o).mp h |>.2

theorem rules_unapproved_not_lawful (o : OrganizeFacts) (h : o.rulesApproved = false) :
    (organizeModel.expected o).2 = false := by
  simp [organizeModel, organizeJudgments, h]

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 32, "1"⟩
  quotation := "衍生品交易采用主协议方式的，主协议、主协议项下的全部补充协议以及交易双方就各项具体交易作出的约定等，共同构成交易双方之间一个完整的单一协议，具有法律约束力。"

@[legal_model] structure MasterAgreement where
  masterUsed : Bool
  supplements : Nat
  specificTrades : Nat
  deriving DecidableEq

/-- 采用主协议方式时，补充协议和具体交易约定不另行拆分为独立合同。 -/
@[legal_model] def agreementJudgments (a : MasterAgreement) : Bool := a.masterUsed

@[legal_model] def agreementModel : LegalModel (MasterAgreement → Bool) :=
  ⟨{ source := art32, methods := [.literal],
     conclusion := "主协议、全部补充协议与各项具体交易约定共同构成一个单一协议；单一性不因补充协议或具体交易数量而改变。",
     scopeNote := "只判断是否构成单一协议，不判断主协议条款的可执行性与协议内容。",
     assumptions := ["主协议方式已由双方采用；补充协议和具体交易约定均在主协议项下。"],
     externalFacts := ["是否采用主协议方式。"] },
   agreementJudgments⟩

theorem single_agreement_iff (a : MasterAgreement) :
    agreementModel.expected a = true ↔ a.masterUsed = true := by
  simp [agreementModel, agreementJudgments]

theorem supplements_do_not_split (a : MasterAgreement) (n : Nat) :
    agreementModel.expected { a with supplements := n } = agreementModel.expected a := by
  simp [agreementModel, agreementJudgments]

theorem specific_trades_do_not_split (a : MasterAgreement) (n : Nat) :
    agreementModel.expected { a with specificTrades := n } = agreementModel.expected a := by
  simp [agreementModel, agreementJudgments]

theorem no_master_no_single_agreement (a : MasterAgreement) (h : a.masterUsed = false) :
    agreementModel.expected a = false := by
  simp [agreementModel, agreementJudgments, h]

@[legal_source] def art35p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 35, "1"⟩
  quotation := "依法采用主协议方式从事衍生品交易的，发生约定的情形时，可以依照协议约定终止交易，并按净额对协议项下的全部交易盈亏进行结算。"

@[legal_source] def art35p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 35, "2"⟩
  quotation := "依照前款规定进行的净额结算，不因交易任何一方依法进入破产程序而中止、无效或者撤销。"

@[legal_model] structure NettingFacts where
  masterUsed : Bool
  agreedEventOccurred : Bool
  inBankruptcy : Bool
  deriving DecidableEq

@[legal_model] def nettingJudgments (n : NettingFacts) : Bool :=
  n.masterUsed && n.agreedEventOccurred

@[legal_model] def nettingModel : LegalModel (NettingFacts → Bool) :=
  ⟨{ source := art35p1, methods := [.literal],
     supporting := [⟨art35p2, .relatedProvision, "第二款明确净额结算不因一方破产而中止、无效或撤销。"⟩],
     conclusion := "依法采用主协议方式的衍生品交易，在约定情形发生时可按约定终止并按净额结算全部交易盈亏；该净额结算不受一方破产影响。",
     scopeNote := "只判断终止净额结算的允许条件与破产隔离，不计算具体净额金额，也不判断破产撤销权等其他规则。",
     externalFacts := ["是否采用主协议方式、约定情形是否发生、是否进入破产程序。"] },
   nettingJudgments⟩

theorem netting_iff (n : NettingFacts) :
    nettingModel.expected n = true ↔
      n.masterUsed = true ∧ n.agreedEventOccurred = true := by
  simp [nettingModel, nettingJudgments, Bool.and_eq_true]

theorem netting_survives_bankruptcy (n : NettingFacts) :
    nettingModel.expected { n with inBankruptcy := true } = nettingModel.expected n := by
  simp [nettingModel, nettingJudgments]

theorem netting_requires_agreed_event (n : NettingFacts) (h : n.agreedEventOccurred = false) :
    nettingModel.expected n = false := by
  simp [nettingModel, nettingJudgments, h]

theorem netting_requires_master (n : NettingFacts) (h : n.masterUsed = false) :
    nettingModel.expected n = false := by
  simp [nettingModel, nettingJudgments, h]

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 37, "1"⟩
  quotation := "衍生品交易，由国务院授权的部门或者国务院期货监督管理机构批准的结算机构作为中央对手方进行集中结算的，可以依法进行终止净额结算；结算财产应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行；在结算和交割完成前，任何人不得动用。"

@[legal_source] def art37p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 37, "2"⟩
  quotation := "依法进行的集中结算，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。"

@[legal_model] structure CentralClearing where
  approvedClearingInstitution : Bool
  centralCounterparty : Bool
  terminationNettingPermitted : Bool
  settlementCompleted : Bool
  inBankruptcy : Bool
  deriving DecidableEq

/-- 返回（本条集中结算规则适用，可依法终止净额结算，结算财产优先且禁止查封等措施，完成前禁止动用）。
后两项为真表示相应保护生效，为假不授予查封或动用的权利。 -/
@[legal_model] def clearingJudgments (c : CentralClearing) : Bool × Bool × Bool × Bool :=
  let applies := c.approvedClearingInstitution && c.centralCounterparty
  (applies, applies && c.terminationNettingPermitted, applies, applies && !c.settlementCompleted)

@[legal_model] def clearingModel : LegalModel (CentralClearing → Bool × Bool × Bool × Bool) :=
  ⟨{ source := art37p1, methods := [.literal],
     supporting := [⟨art37p2, .relatedProvision, "第二款规定依法进行的集中结算不因参与方破产而中止、无效或撤销。"⟩],
     conclusion := "经批准结算机构作为中央对手方集中结算的，可依法终止净额结算，结算财产优先用于结算和交割、不得被查封冻结扣押或强制执行，完成前任何人不得动用；依法进行的集中结算不因参与方依法进入破产程序而中止、无效或撤销。",
     scopeNote := "只判断本条保护是否适用，不能从保护不适用推导查封或动用许可；破产不变性限于依法进行的集中结算。批准资格、中央对手方身份由外部核定。",
     externalFacts := ["结算机构是否经批准、是否作为中央对手方、是否依法进行终止净额结算、结算与交割是否完成、是否进入破产程序。"] },
   clearingJudgments⟩

theorem clearing_applies_iff (c : CentralClearing) :
    (clearingModel.expected c).1 = true ↔
      c.approvedClearingInstitution = true ∧ c.centralCounterparty = true := by
  simp [clearingModel, clearingJudgments, Bool.and_eq_true]

theorem termination_netting_iff (c : CentralClearing) :
    (clearingModel.expected c).2.1 = true ↔
      c.approvedClearingInstitution = true ∧ c.centralCounterparty = true ∧
        c.terminationNettingPermitted = true := by
  simp [clearingModel, clearingJudgments]
  grind

theorem seizure_barred_iff (c : CentralClearing) :
    (clearingModel.expected c).2.2.1 = true ↔
      c.approvedClearingInstitution = true ∧ c.centralCounterparty = true := by
  simp [clearingModel, clearingJudgments, Bool.and_eq_true]

theorem use_before_completion_barred_iff (c : CentralClearing) :
    (clearingModel.expected c).2.2.2 = true ↔
      c.approvedClearingInstitution = true ∧ c.centralCounterparty = true ∧
        c.settlementCompleted = false := by
  simp [clearingModel, clearingJudgments]
  grind

theorem clearing_survives_bankruptcy (c : CentralClearing) :
    clearingModel.expected { c with inBankruptcy := true } = clearingModel.expected c := by
  simp [clearingModel, clearingJudgments]

theorem no_clearing_no_priority (c : CentralClearing) (h : c.centralCounterparty = false) :
    (clearingModel.expected c).2.2 = (false, false) := by
  simp [clearingModel, clearingJudgments, h]

theorem completion_preserves_seizure_bar (c : CentralClearing)
    (ha : c.approvedClearingInstitution = true) (hc : c.centralCounterparty = true)
    (hd : c.settlementCompleted = true) :
    (clearingModel.expected c).2.2 = (true, false) := by
  simp [clearingModel, clearingJudgments, ha, hc, hd]

end CnLaw.Semantics.FuturesDerivatives
