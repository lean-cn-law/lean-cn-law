import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》期货交易者保护

本文件核验第 49、50、51、53、56、78 条：

* 第 49 条第 2 款：期货交易者应当委托期货经营机构进行交易，证监会另有规定的除外；
* 第 50 条：适当性（了解、说明、匹配）、信息提供义务与违反适当性致损的赔偿；
* 第 51 条第 2 款：普通交易者纠纷中的证明责任及举证不能后果，与交易致损事实分列；
* 第 53 条：特定禁止参与期货交易的人员不得交易，无论以本人、化名或借名；
* 第 56 条第 2 款：普通交易者提出调解请求，期货经营机构不得拒绝；
* 第 78 条：期货经营机构十一项损害交易者利益的禁止行为。

各项事实以布尔值输入；对“因果关系”“损失”“过错”等开放概念不作实体判断，
仅作为已核定的事实参与组合。
-/

namespace CnLaw.Semantics.FuturesDerivatives.InvestorProtection

open CnLaw

@[legal_source] def art49p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 49, "2"⟩
  quotation := "期货交易者从事期货交易，除国务院期货监督管理机构另有规定外，应当委托期货经营机构进行。"

@[legal_model] structure EntrustFacts where
  entrusted : Bool
  csrcOtherwise : Bool
  deriving DecidableEq

@[legal_model] def entrustJudgments (e : EntrustFacts) : Bool :=
  e.entrusted || e.csrcOtherwise

@[legal_model] def entrustModel : LegalModel (EntrustFacts → Bool) :=
  ⟨{ source := art49p2, methods := [.literal],
     conclusion := "期货交易者原则上应当委托期货经营机构进行交易；只有证监会另有规定时可以不适用该要求。",
     scopeNote := "只核验是否委托期货经营机构这一形式要件，不判断期货经营机构的资质与具体交易结果。",
     externalFacts := ["是否委托期货经营机构、是否存在证监会另有规定的情形。"] },
   entrustJudgments⟩

theorem entrust_iff (e : EntrustFacts) :
    entrustModel.expected e = true ↔ e.entrusted = true ∨ e.csrcOtherwise = true := by
  simp [entrustModel, entrustJudgments]

theorem direct_trading_violation (e : EntrustFacts) (h1 : e.entrusted = false)
    (h2 : e.csrcOtherwise = false) : entrustModel.expected e = false := by
  simp [entrustModel, entrustJudgments, h1, h2]

theorem entrusted_always_ok (e : EntrustFacts) (h : e.entrusted = true) :
    entrustModel.expected e = true := by
  simp [entrustModel, entrustJudgments, h]

@[legal_source] def art50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 50, "1"⟩
  quotation := "期货经营机构向交易者提供服务时，应当按照规定充分了解交易者的基本情况、财产状况、金融资产状况、交易知识和经验、专业能力等相关信息；如实说明服务的重要内容，充分揭示交易风险；提供与交易者上述状况相匹配的服务。"

@[legal_source] def art50p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 50, "3"⟩
  quotation := "期货经营机构违反第一款规定导致交易者损失的，应当承担相应的赔偿责任。"

@[legal_model] structure SuitabilityFacts where
  knowsTrader : Bool
  explainsService : Bool
  matchesService : Bool
  causesLoss : Bool
  deriving DecidableEq

/-- 返回（适当性义务已履行，违反适当性且致损的赔偿责任成立）。 -/
@[legal_model] def suitabilityJudgments (s : SuitabilityFacts) : Bool × Bool :=
  (s.knowsTrader && s.explainsService && s.matchesService,
   !(s.knowsTrader && s.explainsService && s.matchesService) && s.causesLoss)

@[legal_model] def suitabilityModel : LegalModel (SuitabilityFacts → Bool × Bool) :=
  ⟨{ source := art50p1, methods := [.literal],
     supporting := [⟨art50p3, .relatedProvision, "第三款将违反第一款的赔偿责任限定于导致交易者损失的情形。"⟩],
     conclusion := "适当性义务包括充分了解交易者、如实说明服务内容与揭示风险、提供相匹配的服务，三项同时满足；违反义务并导致损失的承担相应赔偿责任。",
     scopeNote := "只核验三项义务与致损赔偿的成立条件，不判断“充分”“相匹配”的具体量化标准，也不判断损失范围。",
     externalFacts := ["是否充分了解交易者、是否如实说明并揭示风险、服务是否匹配、违反义务是否导致交易者损失。"] },
   suitabilityJudgments⟩

theorem suitability_iff (s : SuitabilityFacts) :
    (suitabilityModel.expected s).1 = true ↔
      s.knowsTrader = true ∧ s.explainsService = true ∧ s.matchesService = true := by
  simp [suitabilityModel, suitabilityJudgments]
  grind

theorem suitability_liability_iff (s : SuitabilityFacts) :
    (suitabilityModel.expected s).2 = true ↔
      (s.knowsTrader = false ∨ s.explainsService = false ∨ s.matchesService = false) ∧
        s.causesLoss = true := by
  simp [suitabilityModel, suitabilityJudgments]
  grind

theorem breach_without_loss_no_liability (s : SuitabilityFacts) (h : s.causesLoss = false) :
    (suitabilityModel.expected s).2 = false := by
  simp [suitabilityModel, suitabilityJudgments, h]

theorem matching_service_required (s : SuitabilityFacts) (h : s.matchesService = false) :
    (suitabilityModel.expected s).1 = false := by
  simp [suitabilityModel, suitabilityJudgments, h]

@[legal_source] def art50p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 50, "2"⟩
  quotation := "交易者在参与期货交易和接受服务时，应当按照期货经营机构明示的要求提供前款所列真实信息。拒绝提供或者未按照要求提供信息的，期货经营机构应当告知其后果，并按照规定拒绝提供服务。"

@[legal_model] structure TraderInfoFacts where
  informationProvided : Bool
  consequencesTold : Bool
  serviceRefused : Bool
  deriving DecidableEq

/-- 交易者拒绝或未按要求提供信息时，经营机构告知后果并拒绝提供服务。 -/
@[legal_model] def traderInfoJudgments (t : TraderInfoFacts) : Bool :=
  if t.informationProvided then true
  else t.consequencesTold && t.serviceRefused

@[legal_model] def traderInfoModel : LegalModel (TraderInfoFacts → Bool) :=
  ⟨{ source := art50p2, methods := [.literal],
     conclusion := "交易者拒绝或未按要求提供信息时，经营机构负有告知后果并拒绝提供服务的两项义务；交易者已按要求提供的，不触发该拒绝义务。",
     scopeNote := "只核验信息未提供时经营机构的两项作为义务，不判断交易者提供的信息是否真实，也不判断拒绝服务后合同责任。",
     externalFacts := ["交易者是否按经营机构明示要求提供信息、经营机构是否告知后果并拒绝提供服务。"] },
   traderInfoJudgments⟩

theorem refusal_duty_iff (t : TraderInfoFacts) (h : t.informationProvided = false) :
    traderInfoModel.expected t = true ↔
      t.consequencesTold = true ∧ t.serviceRefused = true := by
  simp [traderInfoModel, traderInfoJudgments, h]

theorem provided_information_no_refusal_duty (t : TraderInfoFacts)
    (h : t.informationProvided = true) : traderInfoModel.expected t = true := by
  simp [traderInfoModel, traderInfoJudgments, h]

theorem no_consequence_notice_fails (t : TraderInfoFacts) (h1 : t.informationProvided = false)
    (h2 : t.consequencesTold = false) : traderInfoModel.expected t = false := by
  simp [traderInfoModel, traderInfoJudgments, h1, h2]

@[legal_source] def art51p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 51, "2"⟩
  quotation := "普通交易者与期货经营机构发生纠纷的，期货经营机构应当证明其行为符合法律、行政法规以及国务院期货监督管理机构的规定，不存在误导、欺诈等情形。期货经营机构不能证明的，应当承担相应的赔偿责任。"

@[legal_model] structure OrdinaryDispute where
  ordinaryTrader : Bool
  institutionProvedCompliant : Bool
  /-- 以下三项均指纠纷所涉交易或服务，因果关系的起点为机构的实际行为。 -/
  institutionConduct : Bool
  traderLoss : Bool
  conductCausedLoss : Bool
  deriving DecidableEq

/-- 返回（机构负证明责任，触发举证不能的法定赔偿后果，交易行为致损事实齐备）。
第三项是单列的事实核对，不以事后举证行为为损失原因，也不直接裁判给付。 -/
@[legal_model] def disputeJudgments (d : OrdinaryDispute) : Bool × Bool × Bool :=
  (d.ordinaryTrader, d.ordinaryTrader && !d.institutionProvedCompliant,
   d.institutionConduct && d.traderLoss && d.conductCausedLoss)

@[legal_model] def disputeModel : LegalModel (OrdinaryDispute → Bool × Bool × Bool) :=
  ⟨{ source := art51p2, methods := [.literal],
     conclusion := "普通交易者与期货经营机构发生纠纷时，由经营机构证明其行为符合法律、行政法规和证监会规定、不存在误导与欺诈；不能证明的承担相应赔偿责任。",
     scopeNote := "以交易者与期货经营机构已发生纠纷为前提。第二项只判断第 51 条第 2 款的举证不能后果；另列实际行为、损失和因果关系的核定结果，不据此确定具体给付义务或金额。",
     externalFacts := ["是否为普通交易者、经营机构是否已证明合规且不存在误导、欺诈等情形。",
                       "经营机构是否实施所涉交易或服务行为、交易者是否受损、该行为与损失之间是否有因果关系。"] },
   disputeJudgments⟩

theorem burden_on_institution_iff (d : OrdinaryDispute) :
    (disputeModel.expected d).1 = true ↔ d.ordinaryTrader = true := by
  simp [disputeModel, disputeJudgments]

theorem proof_failure_consequence_iff (d : OrdinaryDispute) :
    (disputeModel.expected d).2.1 = true ↔
      d.ordinaryTrader = true ∧ d.institutionProvedCompliant = false := by
  simp [disputeModel, disputeJudgments]

theorem trading_harm_iff (d : OrdinaryDispute) :
    (disputeModel.expected d).2.2 = true ↔
      d.institutionConduct = true ∧ d.traderLoss = true ∧ d.conductCausedLoss = true := by
  simp [disputeModel, disputeJudgments]
  grind

theorem proof_excludes_failure_consequence (d : OrdinaryDispute)
    (h : d.institutionProvedCompliant = true) : (disputeModel.expected d).2.1 = false := by
  simp [disputeModel, disputeJudgments, h]

theorem professional_trader_no_burden (d : OrdinaryDispute) (h : d.ordinaryTrader = false) :
    (disputeModel.expected d).1 = false ∧ (disputeModel.expected d).2.1 = false := by
  simp [disputeModel, disputeJudgments, h]

theorem no_loss_no_trading_harm (d : OrdinaryDispute) (h : d.traderLoss = false) :
    (disputeModel.expected d).2.2 = false := by
  simp [disputeModel, disputeJudgments, h]

/-- 同一笔交易已经致损，事后能否证明合规只改变第二项。 -/
theorem prior_trading_loss_proof_contrast (proved : Bool) :
    disputeModel.expected ⟨true, proved, true, true, true⟩ = (true, !proved, true) := by
  simp [disputeModel, disputeJudgments]

@[legal_source] def art53 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 53, "1"⟩
  quotation := "期货经营机构、期货交易场所、期货结算机构的从业人员，国务院期货监督管理机构、期货业协会的工作人员，以及法律、行政法规和国务院期货监督管理机构规定禁止参与期货交易的其他人员，不得进行期货交易。"

@[legal_model] structure ProhibitedTrader where
  listedPerson : Bool
  traded : Bool
  underAlias : Bool
  deriving DecidableEq

/-- 列举人员不得进行期货交易；以化名或借他人名义进行不改变违反结论。 -/
@[legal_model] def prohibitedTraderJudgments (p : ProhibitedTrader) : Bool :=
  p.listedPerson && p.traded

@[legal_model] def prohibitedTraderModel : LegalModel (ProhibitedTrader → Bool) :=
  ⟨{ source := art53, methods := [.literal],
     conclusion := "属于本条列举人员且实际进行期货交易的，即违反禁止规定；交易以化名或借他人名义进行不影响该结论。",
     scopeNote := "只判断主体是否属禁止人员与是否实际交易，不列举全部禁止人员类别，也不判断交易是否已经成交。",
     externalFacts := ["是否属于本条或相关规定的禁止参与期货交易人员、是否进行期货交易。"] },
   prohibitedTraderJudgments⟩

theorem prohibited_trade_iff (p : ProhibitedTrader) :
    prohibitedTraderModel.expected p = true ↔
      p.listedPerson = true ∧ p.traded = true := by
  simp [prohibitedTraderModel, prohibitedTraderJudgments]

theorem listed_person_trading_violates (p : ProhibitedTrader) (hl : p.listedPerson = true)
    (ht : p.traded = true) : prohibitedTraderModel.expected p = true := by
  simp [prohibitedTraderModel, prohibitedTraderJudgments, hl, ht]

theorem alias_does_not_matter (p : ProhibitedTrader) (a : Bool) :
    prohibitedTraderModel.expected { p with underAlias := a } = prohibitedTraderModel.expected p := by
  simp [prohibitedTraderModel, prohibitedTraderJudgments]

theorem unlisted_person_no_violation (p : ProhibitedTrader) (hl : p.listedPerson = false) :
    prohibitedTraderModel.expected p = false := by
  simp [prohibitedTraderModel, prohibitedTraderJudgments, hl]

@[legal_source] def art56 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 56, "1"⟩
  quotation := "交易者与期货经营机构等发生纠纷的，双方可以向行业协会等申请调解。普通交易者与期货经营机构发生期货业务纠纷并提出调解请求的，期货经营机构不得拒绝。"

@[legal_model] structure MediationFacts where
  ordinaryTrader : Bool
  requested : Bool
  refused : Bool
  deriving DecidableEq

@[legal_model] def mediationJudgments (m : MediationFacts) : Bool :=
  m.ordinaryTrader && m.requested && m.refused

@[legal_model] def mediationModel : LegalModel (MediationFacts → Bool) :=
  ⟨{ source := art56, methods := [.literal],
     conclusion := "普通交易者与期货经营机构发生期货业务纠纷并提出调解请求的，期货经营机构不得拒绝；是否属于普通交易者、是否提出请求均须核定。",
     scopeNote := "只判断拒绝调解的违规成立，不判断调解结果与调解协议的效力。",
     externalFacts := ["是否为普通交易者、是否发生期货业务纠纷、是否提出调解请求、经营机构是否拒绝。"] },
   mediationJudgments⟩

theorem mediation_refusal_iff (m : MediationFacts) :
    mediationModel.expected m = true ↔
      m.ordinaryTrader = true ∧ m.requested = true ∧ m.refused = true := by
  simp [mediationModel, mediationJudgments]
  grind

theorem ordinary_request_refusal_violates (m : MediationFacts) (ho : m.ordinaryTrader = true)
    (hr : m.requested = true) : mediationModel.expected { m with refused := true } = true := by
  simp [mediationModel, mediationJudgments, ho, hr]

theorem no_request_no_violation (m : MediationFacts) (h : m.requested = false) :
    mediationModel.expected m = false := by
  simp [mediationModel, mediationJudgments, h]

@[legal_source] def art78 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 78, "1"⟩
  quotation := "禁止期货经营机构从事下列损害交易者利益的行为：\n（一）向交易者作出保证其资产本金不受损失或者取得最低收益承诺；\n（二）与交易者约定分享利益、共担风险；\n（三）违背交易者委托进行期货交易；\n（四）隐瞒重要事项或者使用其他不正当手段，诱骗交易者交易；\n（五）以虚假或者不确定的重大信息为依据向交易者提供交易建议；\n（六）向交易者提供虚假成交回报；\n（七）未将交易者交易指令下达到期货交易场所；\n（八）挪用交易者保证金；\n（九）未依照规定在期货保证金存管机构开立保证金账户，或者违规划转交易者保证金；\n（十）利用为交易者提供服务的便利，获取不正当利益或者转嫁风险；\n（十一）其他损害交易者权益的行为。"

@[legal_model] structure Conduct where
  promisePrincipal : Bool
  profitSharing : Bool
  breachEntrust : Bool
  deceive : Bool
  falseAdvice : Bool
  falseReport : Bool
  failExecute : Bool
  misappropriateMargin : Bool
  illegalAccount : Bool
  selfDealing : Bool
  otherHarm : Bool
  deriving DecidableEq

/-- 第 78 条十一项禁止行为，任一项成立即违反。 -/
@[legal_model] def moduleJudgments (c : Conduct) : Bool :=
  c.promisePrincipal || c.profitSharing || c.breachEntrust || c.deceive || c.falseAdvice ||
    c.falseReport || c.failExecute || c.misappropriateMargin || c.illegalAccount ||
    c.selfDealing || c.otherHarm

@[legal_model] def statuteModel : LegalModel (Conduct → Bool) :=
  ⟨{ source := art78, methods := [.literal],
     conclusion := "十一项行为分别列举，任一成立即违反本条禁止；第十一项为其他损害交易者权益行为的开放兜底。",
     scopeNote := "只核验所列行为与开放兜底项的触发，不判断单项行为的具体构成与民事责任。",
     externalFacts := ["各项行为是否发生。"] },
   moduleJudgments⟩

theorem prohibited_iff (c : Conduct) :
    statuteModel.expected c = true ↔
      c.promisePrincipal = true ∨ c.profitSharing = true ∨ c.breachEntrust = true ∨
        c.deceive = true ∨ c.falseAdvice = true ∨ c.falseReport = true ∨
        c.failExecute = true ∨ c.misappropriateMargin = true ∨ c.illegalAccount = true ∨
        c.selfDealing = true ∨ c.otherHarm = true := by
  simp [statuteModel, moduleJudgments]
  grind

theorem promise_triggers (c : Conduct) (h : c.promisePrincipal = true) :
    statuteModel.expected c = true := by
  rw [prohibited_iff]; exact Or.inl h

theorem profit_sharing_triggers (c : Conduct) (h : c.profitSharing = true) :
    statuteModel.expected c = true := by
  rw [prohibited_iff]; exact Or.inr (Or.inl h)

theorem breach_entrust_triggers (c : Conduct) (h : c.breachEntrust = true) :
    statuteModel.expected c = true := by
  rw [prohibited_iff]; exact Or.inr (Or.inr (Or.inl h))

theorem deceive_triggers (c : Conduct) (h : c.deceive = true) :
    statuteModel.expected c = true := by
  rw [prohibited_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem false_advice_triggers (c : Conduct) (h : c.falseAdvice = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem false_report_triggers (c : Conduct) (h : c.falseReport = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem fail_execute_triggers (c : Conduct) (h : c.failExecute = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem misappropriate_triggers (c : Conduct) (h : c.misappropriateMargin = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem illegal_account_triggers (c : Conduct) (h : c.illegalAccount = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem self_dealing_triggers (c : Conduct) (h : c.selfDealing = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem other_harm_triggers (c : Conduct) (h : c.otherHarm = true) :
    statuteModel.expected c = true := by
  simp [statuteModel, moduleJudgments, h]

theorem clean_conduct_ok (c : Conduct)
    (h1 : c.promisePrincipal = false) (h2 : c.profitSharing = false)
    (h3 : c.breachEntrust = false) (h4 : c.deceive = false) (h5 : c.falseAdvice = false)
    (h6 : c.falseReport = false) (h7 : c.failExecute = false)
    (h8 : c.misappropriateMargin = false) (h9 : c.illegalAccount = false)
    (h10 : c.selfDealing = false) (h11 : c.otherHarm = false) :
    statuteModel.expected c = false := by
  simp [statuteModel, moduleJudgments, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end CnLaw.Semantics.FuturesDerivatives.InvestorProtection
