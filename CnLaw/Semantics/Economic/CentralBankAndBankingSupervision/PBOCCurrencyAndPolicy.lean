import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance

/-!
# 《中华人民共和国中国人民银行法》人民币管理、货币政策业务、金融监督与财务会计模型

- **正式法名**：《中华人民共和国中国人民银行法》（`cn_05_023`）
- **文本版别**：2003 年 12 月 27 日修正，2004 年 2 月 1 日起施行
- **本模块覆盖条款**：
  - 第三章（人民币）：第 16、17、19、21、22 条（第 18、20 条已见既有模块）
  - 第四章（业务）：第 23、24、25、27、29、31 条（第 26、28、30 条已见既有模块）
  - 第五章（金融监督管理）：第 35、36、37 条（第 32–34 条已见既有模块）
  - 第六章（财务会计）：第 38、39、40、41 条
- **核心边界与关键证明**：
  1. 第 17 条元/角/分精确整数分换算，第 19 条五类人民币禁令完整明列（与第七章罚则缺口衔接）；
  2. 第 23 条六类货币政策工具与再贴现开户前提，并证出第 23(1.4)/28 条“商业银行”贷款口径与第 52 条
     “银行业金融机构”（含政策性银行、信用社）及第 30(1) 条“非银行金融机构”例外之间的**对手方范围空隙**；
  3. 第 23(1.5) 条公开市场买卖、第 25 条代理发行兑付与第 29 条财政透支/直接认购/包销禁令的渠道边界划分，
     及发行日经由中介银行购债的**多解释分歧定理（`Interpretation.DisagreeOn`）**；
  4. 第 27 条清算服务及会同银监机构制定支付结算规则（与第 26 条账户透支禁令隔离）；
  5. 第 39 条年度收支、总准备金提取、净利润上缴与亏损财政拨款弥补的**精确整数分守恒定理**；
  6. 第 41 条会计年度结束后的“三个月内”采用 `CnLaw.Kernel.TimePeriod` 严格公历月计算，
     证出任意公历年均严格落在次年 3 月 31 日，并证出闰年硬编码 90 天近似将误把 3 月 31 日判为逾期。
-/

namespace CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCGovernance

/-! ## 第三章 人民币（第 16、17、19、21、22 条） -/

/-- 第 16 条：人民币法定货币地位与境内公共/私人债务不得拒收规则。
`inPrcTerritory` 为境内支付事实，`isDebt` 为公共或私人债务事实，`paidInRmb` 为以人民币支付，`refused` 为对方是否拒收。
返回拒收是否违反第 16 条禁令。 -/
@[legal_model] def legalTenderNonRefusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 16) "1"
        "中华人民共和国的法定货币是人民币。以人民币支付中华人民共和国境内的一切公共的和私人的债务，任何单位和个人不得拒收。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内以人民币支付一切公共或私人债务时，任何单位和个人拒收均构成违禁。"
     scopeNote := "限中华人民共和国境内债务清偿；境外支付或非人民币结算不落入本条强制受领范围。"
     externalFacts := ["支付地是否在中华人民共和国境内、是否属公共或私人债务、是否以人民币支付、对方是否拒收。"] },
   fun inPrcTerritory isDebt paidInRmb refused =>
     inScope (FactStatus.all [inPrcTerritory, isDebt, paidInRmb]) refused⟩

theorem art16_refusal_prohibited_for_domestic_debt (r : FactStatus) :
    legalTenderNonRefusal.expected .established .established .established r = r ∧
    legalTenderNonRefusal.expected .negated .established .established .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第 17 条：人民币主币单位（元）与辅币单位（角、分）的精确整数分换算。 -/
@[legal_model] def rmbUnitsToFen : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 17) "1"
        "人民币的单位为元，人民币辅币单位为角、分。"
     methods := [.literal]
     conclusion := "以十进制精确整数分计量：1 元 = 100 分，1 角 = 10 分，避免浮点舍入误差。"
     scopeNote := "仅作法定货币单位的整数分换算，不处理外汇牌价折算。" },
   fun yuan jiao fen => yuan * 100 + jiao * 10 + fen⟩

theorem art17_unit_conversion_exact (y j f : Nat) :
    rmbUnitsToFen.expected 1 0 0 = 100 ∧
    rmbUnitsToFen.expected 0 1 0 = 10 ∧
    rmbUnitsToFen.expected y (j + 10) f = rmbUnitsToFen.expected (y + 1) j f ∧
    rmbUnitsToFen.expected y j (f + 10) = rmbUnitsToFen.expected y (j + 1) f := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [rmbUnitsToFen] <;> omega

/-- 第 19 条明列的五类人民币禁止行为。 -/
@[legal_model, legal_non_action] inductive CurrencyProhibition where
  | counterfeitOrAlter
  | tradeCounterfeit
  | transportHoldUseCounterfeit
  | deliberateDestruction
  | illegalImageUse
  deriving DecidableEq, Repr

@[legal_model] def currencyProhibitions : LegalModel (List CurrencyProhibition) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
        "禁止伪造、变造人民币。禁止出售、购买伪造、变造的人民币。禁止运输、持有、使用伪造、变造的人民币。禁止故意毁损人民币。禁止在宣传品、出版物或者其他商品上非法使用人民币图样。"
     methods := [.literal]
     conclusion := "第 19 条明列五类禁止行为，其中第 3 句未加“明知”限定，第 4 句“故意毁损人民币”在本法第七章缺乏独立直接罚则条文。"
     scopeNote := "仅列明第 19 条实体行为禁令，具体行政与刑事责任边界见第七章第 42–44 条及配套《人民币管理条例》。" },
   [.counterfeitOrAlter, .tradeCounterfeit, .transportHoldUseCounterfeit,
    .deliberateDestruction, .illegalImageUse]⟩

@[legal_model] def currencyProhibitionsMapping :
    LegalModel.EnumerationMapping currencyProhibitions :=
  { entries := [
      ("伪造、变造人民币", [.counterfeitOrAlter]),
      ("出售、购买伪造、变造的人民币", [.tradeCounterfeit]),
      ("运输、持有、使用伪造、变造的人民币", [.transportHoldUseCounterfeit]),
      ("故意毁损人民币", [.deliberateDestruction]),
      ("在宣传品、出版物或者其他商品上非法使用人民币图样", [.illegalImageUse])
    ] }

/-- 第 19 条：任一明列禁止行为发生即命中第 19 条禁止规范。 -/
@[legal_model] def currencyConductBarred :
    LegalModel ((CurrencyProhibition → FactStatus) → FactStatus) :=
  ⟨{ source := currencyProhibitions.reading.source
     methods := [.literal]
     conclusion := "五类人民币禁止行为中任一行为成立即触发第 19 条实体禁止。"
     scopeNote := "仅判定是否违反第 19 条实体禁令，不以行为人主观“明知”削减第 19 条第 3 句的客观禁止范围。"
     externalFacts := ["五类禁止行为各自的发生事实。"] },
   fun occurs => (currencyProhibitions.expected.map occurs).foldr FactStatus.or .negated⟩

theorem art19_prohibition_iff (occurs : CurrencyProhibition → FactStatus) :
    (currencyConductBarred.expected occurs = .established ↔
      ∃ c : CurrencyProhibition, occurs c = .established) ∧
    (currencyConductBarred.expected occurs = .negated ↔
      ∀ c : CurrencyProhibition, occurs c = .negated) := by
  constructor
  · simp [currencyConductBarred, currencyProhibitions, FactStatus.or_eq_established_iff]
    constructor
    · rintro (h | h | h | h | h) <;> exact ⟨_, h⟩
    · rintro ⟨c, hc⟩
      cases c <;> simp [hc]
  · simp [currencyConductBarred, currencyProhibitions, FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ c
      cases c <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _, h _⟩

/-- 第 21 条：残缺、污损人民币的依规兑换及央行专责收回、销毁规则。 -/
@[legal_model] def damagedRmbHandling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 21) "1"
        "残缺、污损的人民币，按照中国人民银行的规定兑换，并由中国人民银行负责收回、销毁。"
     methods := [.literal]
     conclusion := "残缺或污损人民币按央行规定兑换；收回与销毁职责专属于中国人民银行。"
     scopeNote := "仅核对兑换依规性与收回销毁的央行专属权责，不替代具体兑换折算比例细则。"
     externalFacts := ["人民币是否残缺或污损、是否按央行规定办理兑换、收回与销毁主体是否为中国人民银行。"] },
   fun isDamaged followsPbocRules handledByPboc =>
     (inScope isDamaged followsPbocRules, inScope isDamaged handledByPboc)⟩

theorem art21_damaged_rmb_requires_pboc (r h : FactStatus) :
    (damagedRmbHandling.expected .established r h).1 = r ∧
    (damagedRmbHandling.expected .established r h).2 = h ∧
    damagedRmbHandling.expected .negated r h = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 22 条：人民币发行库与分支库调拨命令链及禁止违规动用发行基金。
返回 `(分支库调拨是否合规, 是否构成违禁动用发行基金)`。 -/
@[legal_model] def issuanceVaultControl :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 22) "1"
        "中国人民银行设立人民币发行库，在其分支机构设立分支库。分支库调拨人民币发行基金，应当按照上级库的调拨命令办理。任何单位和个人不得违反规定，动用发行基金。"
     methods := [.literal]
     conclusion := "分支库调拨发行基金须严格依据上级库调拨命令；任何单位或个人违反规定动用发行基金均受禁止。"
     scopeNote := "仅判定第 22 条调拨合规性与违禁动用，央行责任人员追责另依第 48 条第 1 款第 3 项处理。"
     externalFacts := ["是否属分支库调拨行为、是否按上级库调拨命令办理、是否存在违反规定动用发行基金事实。"] },
   fun isBranchTransfer hasSuperiorOrder unlawfulUse =>
     (inScope isBranchTransfer hasSuperiorOrder, unlawfulUse)⟩

theorem art22_branch_transfer_requires_superior_order (u : FactStatus) :
    (issuanceVaultControl.expected .established .negated u).1 = .negated ∧
    (issuanceVaultControl.expected .established .established u).1 = .established ∧
    (issuanceVaultControl.expected .established .established .established).2 = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第四章 业务（第 23、24、25、27、29、31 条） -/

/-- 第 23 条第 1 款明列的六项货币政策工具。 -/
@[legal_model, legal_non_action] inductive MonetaryPolicyTool where
  | reserveRequirement
  | centralBankBenchmarkRate
  | rediscountForAccountHolders
  | loanToCommercialBanks
  | openMarketOperations
  | otherStateCouncilTools
  deriving DecidableEq, Repr

@[legal_model] def monetaryPolicyTools : LegalModel (List MonetaryPolicyTool) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 23) "1"
        "中国人民银行为执行货币政策，可以运用下列货币政策工具：\n（一）要求银行业金融机构按照规定的比例交存存款准备金；\n（二）确定中央银行基准利率；\n（三）为在中国人民银行开立账户的银行业金融机构办理再贴现；\n（四）向商业银行提供贷款；\n（五）在公开市场上买卖国债、其他政府债券和金融债券及外汇；\n（六）国务院确定的其他货币政策工具。"
     methods := [.literal]
     conclusion := "第 23 条第 1 款列举六项工具，其中第 3 项再贴现限定为已在央行开户的银行业金融机构，第 4 项普通贷款仅限商业银行，第 6 项须由国务院确定。"
     scopeNote := "各工具运用仍须满足第 5 条报批或备案程序及第 28–30 条业务禁令。" },
   [.reserveRequirement, .centralBankBenchmarkRate, .rediscountForAccountHolders,
    .loanToCommercialBanks, .openMarketOperations, .otherStateCouncilTools]⟩

@[legal_model] def monetaryPolicyToolsMapping :
    LegalModel.EnumerationMapping monetaryPolicyTools :=
  { entries := [
      ("要求银行业金融机构按照规定的比例交存存款准备金", [.reserveRequirement]),
      ("确定中央银行基准利率", [.centralBankBenchmarkRate]),
      ("为在中国人民银行开立账户的银行业金融机构办理再贴现", [.rediscountForAccountHolders]),
      ("向商业银行提供贷款", [.loanToCommercialBanks]),
      ("在公开市场上买卖国债、其他政府债券和金融债券及外汇", [.openMarketOperations]),
      ("国务院确定的其他货币政策工具", [.otherStateCouncilTools])
    ] }

/-- 第 23 条第 1–2 款：货币政策工具运用权限、再贴现开户门槛与贷款对手方资格核验。
输入：执行货币政策目的、所选工具、是否属第 52 条境内银行业金融机构、是否为商业银行、是否在央行开立账户、国务院是否确定该其他工具。
返回 `(工具运用是否具备第 23 条第 1 款依据, 是否享有第 23 条第 2 款规定具体条件和程序权)`。 -/
@[legal_model] def monetaryToolAuthority :
    LegalModel (FactStatus → MonetaryPolicyTool → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 23) "2"
        "中国人民银行为执行货币政策，运用前款所列货币政策工具时，可以规定具体的条件和程序。"
     methods := [.literal, .systematic]
     supporting := [⟨monetaryPolicyTools.reading.source, .relatedProvision, "第 23 条第 1 款限定各项工具的适用前提与对手方范围。"⟩]
     conclusion := "运用任一工具均须以执行货币政策为目的；再贴现须同时具备银行业金融机构资格与央行开户事实；第 4 项普通贷款对手方限于商业银行；第 6 项须经国务院确定。"
     scopeNote := "第 2 款规定具体条件和程序的权限附随于第 1 款合法运用，不得突破第 28 条一年期上限及第 29–30 条禁令。"
     externalFacts := ["是否出于执行货币政策目的、交易对手是否属第 52 条范围及是否属商业银行、是否在央行开户、是否属国务院确定工具。"] },
   fun forPolicy tool isBankingCovered isCommercialBank hasPbocAccount stateCouncilDesignated =>
     let toolCond := match tool with
       | .reserveRequirement => isBankingCovered
       | .centralBankBenchmarkRate => .established
       | .rediscountForAccountHolders => isBankingCovered.and hasPbocAccount
       | .loanToCommercialBanks => isCommercialBank
       | .openMarketOperations => .established
       | .otherStateCouncilTools => stateCouncilDesignated
     let auth := forPolicy.and toolCond
     (auth, auth)⟩

theorem art23_rediscount_requires_pboc_account (c d : FactStatus) :
    (monetaryToolAuthority.expected .established .rediscountForAccountHolders
      .established c .negated d).1 = .negated ∧
    (monetaryToolAuthority.expected .established .rediscountForAccountHolders
      .established c .established d).1 = .established := by
  exact ⟨rfl, rfl⟩

/-- **核心跨条文发现（反隐藏冲突）**：按《中国人民银行法》第 52 条第 1 款，政策性银行与城乡信用合作社均属于“银行业金融机构”，
具备第 23(1.1) 条交存准备金及第 23(1.3) 条开户后申请再贴现的主体资格；
但第 23(1.4) 条与第 28 条普通央行贷款条文狭义写作“商业银行”，故在纯字面口径下，
政策性银行和信用合作社既不落入第 23(1.4) 条“商业银行”普通贷款通道，也不属于第 30(1) 条“非银行金融机构”例外表述，
除非另行经由第 23(1.6) 条“国务院确定的其他货币政策工具”或第 32(2) 条“特种贷款”取得授权。 -/
theorem art23_art52_policy_bank_ordinary_loan_gap (acc sc : FactStatus) :
    art52Coverage.expected .established (.inl .policyBank) .established = .established ∧
    (monetaryToolAuthority.expected .established .reserveRequirement
      .established .negated acc sc).1 = .established ∧
    (monetaryToolAuthority.expected .established .loanToCommercialBanks
      .established .negated acc sc).1 = .negated ∧
    (monetaryToolAuthority.expected .established .otherStateCouncilTools
      .established .negated acc .established).1 = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 24 条：中国人民银行依照法律、行政法规的规定经理国库。 -/
@[legal_model] def treasuryManagementDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 24) "1"
        "中国人民银行依照法律、行政法规的规定经理国库。"
     methods := [.literal]
     conclusion := "央行经理国库须严格依照法律、行政法规规定执行。"
     scopeNote := "仅核经理国库的依法依规前提，国库代理行为的检查监督见第 32 条第 1 款第 7 项。"
     externalFacts := ["是否属于经理国库业务、是否符合法律和行政法规规定。"] },
   fun isTreasuryBusiness compliesLawAndReg =>
     inScope isTreasuryBusiness compliesLawAndReg⟩

theorem art24_treasury_requires_statutory_compliance (c : FactStatus) :
    treasuryManagementDuty.expected .established c = c ∧
    treasuryManagementDuty.expected .negated c = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第 25 条与第 29 条及第 23(1.5) 条对照用的政府债券及财政资金操作渠道分类。 -/
@[legal_auxiliary "用于对照第 23(1.5)、25、29 条三类渠道边界及多解释分歧的纯模型场景枚举"]
inductive SovereignBondChannel where
  | fiscalOverdraft
  | directPrimarySubscription
  | underwriting
  | fiscalAgencyIssuanceOrRedemption
  | secondaryOpenMarketTrade
  | issuanceDayIntermediaryPurchase
  deriving DecidableEq, Repr

/-- 第 25 条：中国人民银行代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券。 -/
@[legal_model] def fiscalBondAgency :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 25) "1"
        "中国人民银行可以代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券。"
     methods := [.literal]
     conclusion := "须以代理国务院财政部门身份面向金融机构组织发行或兑付，而非以央行自有资产直接认购或包销。"
     scopeNote := "不授权向政府财政透支或承担包销余额义务（受第 29 条严格限制）。"
     externalFacts := ["是否系代理国务院财政部门、交易对象是否为金融机构、行为是否限于组织发行或兑付。"] },
   fun actingAsMofAgent toFinancialInstitutions organizeOrRedeem =>
     FactStatus.all [actingAsMofAgent, toFinancialInstitutions, organizeOrRedeem]⟩

theorem art25_agency_requires_all_three (a f o : FactStatus) :
    (fiscalBondAgency.expected a f o = .established ↔
      a = .established ∧ f = .established ∧ o = .established) ∧
    (fiscalBondAgency.expected a f o = .negated ↔
      a = .negated ∨ f = .negated ∨ o = .negated) := by
  simp [fiscalBondAgency, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 29 条：禁止对政府财政透支，禁止直接认购、包销国债和其他政府债券。
`substanceReading = false` 取形式渠道读法（发行日经由中介银行购入归入第 23(1.5) 条公开市场二级交易）；
`substanceReading = true` 取经济实质读法（预先安排发行日经由过桥银行承接视为变相直接认购而受第 29 条禁止）。
返回 `true` 表示该渠道为第 29 条禁止。 -/
@[legal_model] def fiscalFinancingProhibited :
    LegalModel (Bool → SovereignBondChannel → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 29) "1"
        "中国人民银行不得对政府财政透支，不得直接认购、包销国债和其他政府债券。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨fiscalBondAgency.reading.source, .relatedProvision, "第 25 条许可代理组织发行、兑付，不与第 29 条冲突。"⟩,
       ⟨monetaryPolicyTools.reading.source, .relatedProvision, "第 23 条第 1 款第 5 项许可在公开市场上买卖国债及其他政府债券。"⟩]
     conclusion := "财政透支、一级市场直接认购与包销均绝对禁止；单纯代理发行兑付（第 25 条）与常规二级市场公开市场买卖（第 23(1.5) 条）均不受禁；发行日经由过桥中介购入存在形式渠道与经济实质两种候选读法。"
     scopeNote := "并列保留两种读法供法学复核，不预断特别国债发行日操作在现行实务中的最终定性。"
     assumptions := ["`substanceReading` 参数仅在 `issuanceDayIntermediaryPurchase` 场景区分形式渠道读法与经济实质读法。"] },
   fun substanceReading ch =>
     match ch with
     | .fiscalOverdraft => true
     | .directPrimarySubscription => true
     | .underwriting => true
     | .fiscalAgencyIssuanceOrRedemption => false
     | .secondaryOpenMarketTrade => false
     | .issuanceDayIntermediaryPurchase => substanceReading⟩

/-- 第 23(1.5)、25、29 条渠道清晰划分：常规代理发行兑付和公开市场买卖不触发第 29 条禁令，
而财政透支、直接认购与包销在两种读法下均严格受禁（化解自动初筛中的字面张力候选）。 -/
theorem art25_art23_art29_channel_partition (s : Bool) :
    fiscalFinancingProhibited.expected s .fiscalOverdraft = true ∧
    fiscalFinancingProhibited.expected s .directPrimarySubscription = true ∧
    fiscalFinancingProhibited.expected s .underwriting = true ∧
    fiscalFinancingProhibited.expected s .fiscalAgencyIssuanceOrRedemption = false ∧
    fiscalFinancingProhibited.expected s .secondaryOpenMarketTrade = false := by
  cases s <;> decide

/-- **多解释分歧定理（反隐藏冲突）**：当央行在国债发行当日通过过桥商业银行买入新发国债时，
形式渠道读法（依第 23(1.5) 条公开市场买卖许可）与经济实质读法（依第 29 条视为变相直接认购禁止）给出相反真值结论。 -/
theorem art29_issuance_day_intermediary_divergence :
    Interpretation.DisagreeOn
      (fun ch : SovereignBondChannel => ch = .issuanceDayIntermediaryPurchase)
      (fun ch => fiscalFinancingProhibited.expected true ch = true)
      (fun ch => fiscalFinancingProhibited.expected false ch = true) := by
  exact ⟨.issuanceDayIntermediaryPurchase, rfl, Or.inl ⟨rfl, by decide⟩⟩

/-- 第 27 条第 1–2 款：银行业金融机构清算系统服务及会同国务院银行业监督管理机构制定支付结算规则。
返回 `(第 1 款清算服务履职是否成立, 第 2 款支付结算规则制定权限是否合规, 是否严守第 26 条不透支底线)`。 -/
@[legal_model] def clearingAndPaymentRules :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "2"
        "中国人民银行会同国务院银行业监督管理机构制定支付结算规则。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "1"
          "中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务。具体办法由中国人民银行制定。",
          .relatedProvision, "第 27 条第 1 款规定央行单独制定清算具体办法并履行清算服务义务。"⟩,
       ⟨.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 26) "1"
          "中国人民银行可以根据需要，为银行业金融机构开立账户，但不得对银行业金融机构的账户透支。",
          .relatedProvision, "清算服务不得突破第 26 条账户透支禁令。"⟩]
     conclusion := "清算具体办法可由央行单独制定，但支付结算规则须由央行会同国务院银行业监督管理机构共同制定；清算履职不构成对第 26 条禁止账户透支的豁免。"
     scopeNote := "仅区分单方清算办法与联合支付结算规则的权限边界及无透支底线。"
     externalFacts := ["是否履行清算组织与服务职责、央行是否参与制定、国务院银行业监督管理机构是否会同制定、是否未发生账户透支。"] },
   fun clearingService pbocDrafted bankingRegulatorJoint noOverdraft =>
     (clearingService, pbocDrafted.and bankingRegulatorJoint, clearingService.and noOverdraft)⟩

theorem art27_payment_rules_require_joint_issuance (c o : FactStatus) :
    (clearingAndPaymentRules.expected c .established .negated o).2.1 = .negated ∧
    (clearingAndPaymentRules.expected c .established .established o).2.1 = .established ∧
    (clearingAndPaymentRules.expected .established .established .established .negated).2.2 = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 31 条：中国人民银行依法监测金融市场运行并实施宏观调控。 -/
@[legal_model] def financialMarketMonitoring : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 31) "1"
        "中国人民银行依法监测金融市场的运行情况，对金融市场实施宏观调控，促进其协调发展。"
     methods := [.literal]
     conclusion := "监测金融市场运行与实施宏观调控均须依法进行。"
     scopeNote := "宏观监测调控职权不替代针对单个机构的审慎行政处罚权限。"
     externalFacts := ["是否依法开展金融市场监测、是否依法实施宏观调控。"] },
   fun lawfulMonitoring lawfulMacroControl => lawfulMonitoring.and lawfulMacroControl⟩

theorem art31_monitoring_iff (m c : FactStatus) :
    (financialMarketMonitoring.expected m c = .established ↔
      m = .established ∧ c = .established) ∧
    (financialMarketMonitoring.expected m c = .negated ↔
      m = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff m c, FactStatus.and_eq_negated_iff m c⟩

/-! ## 第五章 金融监督管理（第 35–37 条） -/

/-- 第 35 条第 1–2 款：要求适格机构报送必要财务会计统计资料，及建立跨金融监管机构信息共享机制。
返回 `(第 1 款要求报送是否具法定依据, 第 2 款信息共享机制是否完整覆盖三方主体)`。 -/
@[legal_model] def reportingAndInfoSharing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 35) "1"
        "中国人民银行根据履行职责的需要，有权要求银行业金融机构报送必要的资产负债表、利润表以及其他财务会计、统计报表和资料。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 35) "2"
        "中国人民银行应当和国务院银行业监督管理机构、国务院其他金融监督管理机构建立监督管理信息共享机制。",
        .relatedProvision, "第 35 条第 2 款确立与银监机构及其他金融监管机构的信息共享义务。"⟩]
     conclusion := "第 1 款要求报送须满足第 52 条对象资格、履职需要且限于必要报表资料；第 2 款共享机制须同时涵盖国务院银行业监督管理机构与国务院其他金融监督管理机构。"
     scopeNote := "第 2 款与《银行业监督管理法》第 6 条互为对称义务；具体机构名称随 2023 年机构改革按案核实。"
     externalFacts := ["对象是否属第 52 条范围、是否系履职需要且属必要资料、是否与银监机构及其他金融监管机构建立共享机制。"] },
   fun covered needAndNecessary withBankingReg withOtherFinRegs =>
     (inScope covered needAndNecessary, withBankingReg.and withOtherFinRegs)⟩

theorem art35_reporting_and_sharing_bounds (n b o : FactStatus) :
    (reportingAndInfoSharing.expected .negated n b o).1 = .undetermined ∧
    (reportingAndInfoSharing.expected .established n b o).1 = n ∧
    ((reportingAndInfoSharing.expected .established n b o).2 = .established ↔
      b = .established ∧ o = .established) ∧
    ((reportingAndInfoSharing.expected .established n b o).2 = .negated ↔
      b = .negated ∨ o = .negated) := by
  exact ⟨rfl, rfl, FactStatus.and_eq_established_iff b o, FactStatus.and_eq_negated_iff b o⟩

/-- 第 36 条：统一编制全国金融统计数据、报表并按国家有关规定公布。 -/
@[legal_model] def nationalFinancialStatistics : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 36) "1"
        "中国人民银行负责统一编制全国金融统计数据、报表，并按照国家有关规定予以公布。"
     methods := [.literal]
     conclusion := "全国金融统计数据与报表由央行统一编制，公布须遵循国家有关规定。"
     scopeNote := "不排除《银行业监督管理法》第 30 条对银行业专项统计数据的平行编制职责。"
     externalFacts := ["是否由央行统一编制、是否按国家有关规定公布。"] },
   fun unifiedCompilation publishedPerRules => unifiedCompilation.and publishedPerRules⟩

theorem art36_statistics_iff (u p : FactStatus) :
    (nationalFinancialStatistics.expected u p = .established ↔
      u = .established ∧ p = .established) ∧
    (nationalFinancialStatistics.expected u p = .negated ↔
      u = .negated ∨ p = .negated) :=
  ⟨FactStatus.and_eq_established_iff u p, FactStatus.and_eq_negated_iff u p⟩

/-- 第 37 条：建立、健全本系统稽核、检查制度，加强内部监督管理。 -/
@[legal_model] def internalAuditSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 37) "1"
        "中国人民银行应当建立、健全本系统的稽核、检查制度，加强内部的监督管理。"
     methods := [.literal]
     conclusion := "本系统内部须建立健全稽核与检查制度并强化内部监督管理。"
     scopeNote := "仅涉央行内部稽核检查义务，外部行政审计监督见第 40 条。"
     externalFacts := ["是否建立健全本系统稽核检查制度、是否有效开展内部监督管理。"] },
   fun systemEstablished internalSupervision => systemEstablished.and internalSupervision⟩

theorem art37_internal_audit_iff (e s : FactStatus) :
    (internalAuditSystem.expected e s = .established ↔
      e = .established ∧ s = .established) ∧
    (internalAuditSystem.expected e s = .negated ↔
      e = .negated ∨ s = .negated) :=
  ⟨FactStatus.and_eq_established_iff e s, FactStatus.and_eq_negated_iff e s⟩

/-! ## 第六章 财务会计（第 38–41 条） -/

/-- 第 38 条第 1–2 款：独立财务预算管理、国务院财政部门审核、纳入中央预算及执行监督。 -/
@[legal_model] def budgetGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 38) "2"
        "中国人民银行的预算经国务院财政部门审核后，纳入中央预算，接受国务院财政部门的预算执行监督。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 38) "1"
        "中国人民银行实行独立的财务预算管理制度。", .relatedProvision, "第 38 条第 1 款确立独立财务预算管理制度。"⟩]
     conclusion := "独立预算制度与财政部门事前审核、纳入中央预算及事中事后执行监督共同构成法定预算闭环。"
     scopeNote := "不涵盖具体年度预算科目编制细则。"
     externalFacts := ["是否实行独立财务预算管理、是否经国务院财政部门审核、是否纳入中央预算、是否接受执行监督。"] },
   fun independentSystem mofReviewed inCentralBudget mofSupervised =>
     FactStatus.all [independentSystem, mofReviewed, inCentralBudget, mofSupervised]⟩

theorem art38_budget_requires_mof_review_and_supervision (i r c s : FactStatus) :
    (budgetGovernance.expected i r c s = .established ↔
      i = .established ∧ r = .established ∧ c = .established ∧ s = .established) ∧
    (budgetGovernance.expected i r c s = .negated ↔
      i = .negated ∨ r = .negated ∨ c = .negated ∨ s = .negated) := by
  simp [budgetGovernance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 39 条年度财务结算结果（单位均为精确整数“分”）。 -/
@[legal_auxiliary "第 39 条精确整数分结算结果记录类型"]
structure AnnualFinancialSettlement where
  grossSurplusFen : Nat
  generalReserveFen : Nat
  netRemittanceFen : Nat
  centralSubsidyFen : Nat
  deriving DecidableEq, Repr

/-- 第 39 条第 1–2 款：年度收支、按财政部门核定比例提取总准备金后的净利润全部上缴中央财政，亏损由中央财政拨款弥补。
收入与支出采用精确整数“分”，核定提取比例采用有理数 `reserveNum / reserveDen`（`reserveDen > 0` 且 `reserveNum ≤ reserveDen`）。
比例无效时 fail-closed 返回 `none`。 -/
@[legal_model] def annualSurplusOrLossSettlement :
    LegalModel (Nat → Nat → Nat → Nat → Option AnnualFinancialSettlement) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 39) "1"
        "中国人民银行每一会计年度的收入减除该年度支出，并按照国务院财政部门核定的比例提取总准备金后的净利润，全部上缴中央财政。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 39) "2"
        "中国人民银行的亏损由中央财政拨款弥补。", .relatedProvision, "第 39 条第 2 款规定亏损弥补机制。"⟩]
     conclusion := "收入大于支出时按核定比例提取总准备金后剩余净利润全额上缴中央财政，且不触发财政弥补；收入小于支出时上缴额为零，由中央财政全额拨款弥补差额；提取比例分母为零或分子大于分母时拒绝计算。"
     scopeNote := "所有金额均以整数分精确核算；总准备金按整数除法向下取整、余数并入上缴净利润，保证资金严格守恒无舍入泄漏。"
     assumptions := ["核定比例以 `reserveNum / reserveDen` 表示，`0 ≤ reserveNum ≤ reserveDen` 且 `0 < reserveDen`。"] },
   fun incomeFen expenditureFen reserveNum reserveDen =>
     if reserveDen == 0 || reserveDen < reserveNum then none
     else if expenditureFen < incomeFen then
       let gross := incomeFen - expenditureFen
       let reserve := (gross * reserveNum) / reserveDen
       some {
         grossSurplusFen := gross
         generalReserveFen := reserve
         netRemittanceFen := gross - reserve
         centralSubsidyFen := 0
       }
     else if incomeFen < expenditureFen then
       some {
         grossSurplusFen := 0
         generalReserveFen := 0
         netRemittanceFen := 0
         centralSubsidyFen := expenditureFen - incomeFen
       }
     else
       some {
         grossSurplusFen := 0
         generalReserveFen := 0
         netRemittanceFen := 0
         centralSubsidyFen := 0
       }⟩

theorem art39_surplus_conservation (inc exp num den : Nat)
    (hden : 0 < den) (hnum : num ≤ den) (hsurp : exp < inc) :
    ∃ st, annualSurplusOrLossSettlement.expected inc exp num den = some st ∧
      st.generalReserveFen + st.netRemittanceFen = inc - exp ∧
      st.centralSubsidyFen = 0 := by
  have hmul : (inc - exp) * num ≤ (inc - exp) * den := Nat.mul_le_mul_left _ hnum
  have hdiv : ((inc - exp) * num) / den ≤ inc - exp := by
    have hle : ((inc - exp) * num) / den ≤ ((inc - exp) * den) / den :=
      Nat.div_le_div_right hmul
    rw [Nat.mul_div_cancel _ hden] at hle
    exact hle
  refine ⟨{ grossSurplusFen := inc - exp
            generalReserveFen := ((inc - exp) * num) / den
            netRemittanceFen := (inc - exp) - ((inc - exp) * num) / den
            centralSubsidyFen := 0 }, ?_, ?_, rfl⟩
  · simp [annualSurplusOrLossSettlement, hsurp]; omega
  · simp only
    omega

theorem art39_deficit_covered (inc exp num den : Nat)
    (hden : 0 < den) (hnum : num ≤ den) (hdef : inc < exp) :
    ∃ st, annualSurplusOrLossSettlement.expected inc exp num den = some st ∧
      st.centralSubsidyFen = exp - inc ∧
      st.generalReserveFen = 0 ∧
      st.netRemittanceFen = 0 := by
  have hns : ¬ exp < inc := by omega
  refine ⟨{ grossSurplusFen := 0
            generalReserveFen := 0
            netRemittanceFen := 0
            centralSubsidyFen := exp - inc }, ?_, rfl, rfl, rfl⟩
  simp [annualSurplusOrLossSettlement, hns, hdef]; omega

theorem art39_invalid_ratio_fails_closed (inc exp num den : Nat)
    (hbad : den = 0 ∨ den < num) :
    annualSurplusOrLossSettlement.expected inc exp num den = none := by
  rcases hbad with rfl | hlt
  · simp [annualSurplusOrLossSettlement]
  · simp only [annualSurplusOrLossSettlement]
    have h1 : (den == 0 || decide (den < num)) = true := by simp [hlt]
    simp [h1]

/-- 第 40 条：财务收支与会计事务执行统一制度，并分别接受国务院审计机关和财政部门依法审计与监督。 -/
@[legal_model] def dualFinancialOversight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 40) "1"
        "中国人民银行的财务收支和会计事务，应当执行法律、行政法规和国家统一的财务、会计制度，接受国务院审计机关和财政部门依法分别进行的审计和监督。"
     methods := [.literal]
     conclusion := "须同时遵守国家统一财会制度、接受国务院审计机关依法审计及接受财政部门依法监督，两项外部监督不能相互替代。"
     scopeNote := "仅核定三项法定合规要件，不涵盖具体审计报告披露格式。"
     externalFacts := ["是否执行法律行政法规和国家统一财会制度、是否接受审计机关审计、是否接受财政部门监督。"] },
   fun unifiedAccounting auditOrganOversight financeDeptOversight =>
     FactStatus.all [unifiedAccounting, auditOrganOversight, financeDeptOversight]⟩

theorem art40_oversight_requires_both_organs (a b c : FactStatus) :
    (dualFinancialOversight.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (dualFinancialOversight.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp [dualFinancialOversight, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 41 条第 2 款：中国人民银行会计年度（公历 1 月 1 日至 12 月 31 日）。
对给定有效公历年份 `y ≥ 1`，返回 `(会计年度起日, 会计年度止日)`。 -/
@[legal_model] def pbocFiscalYearBounds : LegalModel (Nat → Option (Ymd × Ymd)) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 41) "2"
        "中国人民银行的会计年度自公历1月1日起至12月31日止。"
     methods := [.literal]
     conclusion := "每个会计年度严格对应公历 1 月 1 日至 12 月 31 日；年份为 0 时 fail-closed 返回空。"
     scopeNote := "仅计算法定会计年度起止公历日期。" },
   fun y =>
     if y == 0 then none
     else some ({ year := y, month := 1, day := 1 }, { year := y, month := 12, day := 31 })⟩

/-- 第 41 条第 1 款：每一会计年度结束后的三个月内编制报表与年度报告并公布。
严格调用 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 按公历 3 个月（起算日 12 月 31 日不计入）计算法定截止日，
杜绝 90 天硬编码近似误差。 -/
@[legal_model] def annualReportDeadline : LegalModel (Nat → TimeOutcome Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 41) "1"
        "中国人民银行应当于每一会计年度结束后的三个月内，编制资产负债表、损益表和相关的财务会计报表，并编制年度报告，按照国家有关规定予以公布。"
     methods := [.literal, .systematic]
     supporting := [⟨pbocFiscalYearBounds.reading.source, .relatedProvision, "会计年度结束日为公历 12 月 31 日。"⟩]
     conclusion := "自每一会计年度结束日（12 月 31 日）次日起计三个自然月，未经节假日顺延时法定截止日恒为次年 3 月 31 日。"
     scopeNote := "使用不顺延基线刻画自然月截止日；法定节假日是否顺延可结合外部假日表另行判定。"
     externalFacts := ["年度报表、年报是否齐备及是否按国家规定公布须另行核定。"] },
   fun fiscalYear =>
     match pbocFiscalYearBounds.expected fiscalYear with
     | none => .unknown .invalidDate
     | some (_, yearEnd) =>
       computePeriodEnd yearEnd (.months 3) .excludeStartDay .noRollover (fun _ => .workday)⟩

/-- 对任意公历会计年度 `y ≥ 1`（无论平年或闰年），第 41 条“每一会计年度结束后的三个月内”的公历截止日恒为次年 3 月 31 日。 -/
theorem art41_deadline_always_march31 (y : Nat) (hy : 1 ≤ y) :
    annualReportDeadline.expected y = .determined { year := y + 1, month := 3, day := 31 } := by
  have hy0 : (y == 0) = false := by simp; omega
  have hvalid : ({ year := y, month := 12, day := 31 } : Ymd).valid = true := by
    simp [Ymd.valid, daysInMonth]
    omega
  unfold annualReportDeadline pbocFiscalYearBounds
  simp only [hy0, Bool.false_eq_true, ↓reduceIte, computePeriodEnd, computeRawPeriodEnd,
    hvalid, Bool.not_true, Ymd.addMonthsClamped?]
  have h1 : ((y - 1) * 12 + (12 - 1) + 3) / 12 + 1 = y + 1 := by omega
  have h2 : ((y - 1) * 12 + (12 - 1) + 3) % 12 + 1 = 3 := by omega
  simp [h1, h2, daysInMonth]

/-- **公历月与固定天数近似的反例证明**：2023 会计年度结束后，2024 年为闰年（2 月有 29 天），
精确三个公历月截止日为 `2024-03-31`（跨 91 天），而按 90 天粗略近似会落到 `2024-03-30`，
把 2024-03-31 当日合法公布误判为超期。 -/
theorem art41_leap_year_day_approx_mismatch :
    annualReportDeadline.expected 2023 = .determined { year := 2024, month := 3, day := 31 } ∧
    ({ year := 2023, month := 12, day := 31 } : Ymd).addDays? 90 =
      some { year := 2024, month := 3, day := 30 } ∧
    annualReportDeadline.expected 2024 = .determined { year := 2025, month := 3, day := 31 } ∧
    ({ year := 2024, month := 12, day := 31 } : Ymd).addDays? 90 =
      some { year := 2025, month := 3, day := 31 } := by
  decide

example :
    [legalTenderNonRefusal.reading.source, rmbUnitsToFen.reading.source,
     currencyProhibitions.reading.source, damagedRmbHandling.reading.source,
     issuanceVaultControl.reading.source, monetaryPolicyTools.reading.source,
     treasuryManagementDuty.reading.source, fiscalBondAgency.reading.source,
     fiscalFinancingProhibited.reading.source, clearingAndPaymentRules.reading.source,
     financialMarketMonitoring.reading.source, reportingAndInfoSharing.reading.source,
     nationalFinancialStatistics.reading.source, internalAuditSystem.reading.source,
     budgetGovernance.reading.source, annualSurplusOrLossSettlement.reading.source,
     dualFinancialOversight.reading.source, pbocFiscalYearBounds.reading.source,
     annualReportDeadline.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(.ordinary 16, "1"), (.ordinary 17, "1"), (.ordinary 19, "1"), (.ordinary 21, "1"),
     (.ordinary 22, "1"), (.ordinary 23, "1"), (.ordinary 24, "1"), (.ordinary 25, "1"),
     (.ordinary 29, "1"), (.ordinary 27, "2"), (.ordinary 31, "1"), (.ordinary 35, "1"),
     (.ordinary 36, "1"), (.ordinary 37, "1"), (.ordinary 38, "2"), (.ordinary 39, "1"),
     (.ordinary 40, "1"), (.ordinary 41, "2"), (.ordinary 41, "1")] := by decide

/-! ## 第28条商业银行贷款一年期限模型及第16–17、19、21–25、27–29、31、35–41条机器核验投影 -/

/-- 第28条：央行根据执行货币政策需要对商业银行贷款，且贷款期限不得超过1年（12个月，含12个月）。 -/
@[legal_model] def pbocCurArt28CommercialLoan :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 28) "1"
        "中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式，但贷款的期限不得超过一年。"
     methods := [.literal]
     conclusion := "向商业银行贷款须基于执行货币政策需要且贷款期限不超过一年（以整月计 ≤ 12 个月）；超期即违反第28条禁令。"
     scopeNote := "仅核第28条授权与一年期上限，不替代既有跨法模型 `MarketDuties.Supervision`。"
     externalFacts := ["是否基于执行货币政策需要、借款人是否为商业银行、贷款期限（整月）。"] },
   fun policyNeed isCommercialBank months =>
     (policyNeed.and isCommercialBank).and (FactStatus.ofBool (decide (months ≤ 12)))⟩

theorem pbocCur_art28_loan_limit_iff (need bank : FactStatus) (months : Nat) :
    (pbocCurArt28CommercialLoan.expected need bank months = .established ↔
      need = .established ∧ bank = .established ∧ months ≤ 12) ∧
    (pbocCurArt28CommercialLoan.expected need bank months = .negated ↔
      need = .negated ∨ bank = .negated ∨ 12 < months) := by
  by_cases hm : months ≤ 12
  · have hnot : ¬ 12 < months := Nat.not_lt.mpr hm
    simp [pbocCurArt28CommercialLoan, hm, hnot, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · have hgt : 12 < months := Nat.lt_of_not_ge hm
    simp [pbocCurArt28CommercialLoan, hm, hgt, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model, legal_non_action] inductive PbocCurNormClause where
  | art16p1LegalTenderPrefix
  | art16p1NoRefusalBan
  | art17p1CurrencyUnits
  | art19p1Sent1Counterfeit
  | art19p1Sent2Trade
  | art19p1Sent3TransportHoldUse
  | art19p1Sent4Destroy
  | art19p1Sent5IllegalImage
  | art21p1DamagedRmb
  | art22p1VaultSetup
  | art22p1BranchTransferProc
  | art22p1NoUnlawfulUseBan
  | art23p1ToolsLead
  | art23p2ToolConditions
  | art24p1TreasuryPower
  | art25p1BondAgencyPower
  | art27p1ClearingDuty
  | art27p1ClearingRulesPower
  | art27p2PaymentRulesDuty
  | art28p1LoanDiscretionPower
  | art28p1LoanTermCapBan
  | art29p1NoFiscalOverdraftBan
  | art29p1NoDirectSubBan
  | art31p1MarketMonitoring
  | art35p1ReportingPower
  | art35p2InfoSharingDuty
  | art36p1FinancialStats
  | art37p1InternalAudit
  | art38p1IndependentBudget
  | art38p2BudgetProcedure
  | art39p1NetProfitRemit
  | art39p2DeficitSubsidy
  | art40p1AuditAndFinance
  | art41p1AnnualReport
  | art41p2FiscalYearDef
  deriving DecidableEq, Repr

-- 第16条：上游 `i_21[0]` 引文仅截取末句“任何单位和个人不得拒收。”（省略法定货币定义与境内债务支付前提），
-- 保留前句未投影逐字映射并仅对末句建立投影。
@[legal_model] def pbocCurArt16p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 16) "1"
    "中华人民共和国的法定货币是人民币。以人民币支付中华人民共和国境内的一切公共的和私人的债务，任何单位和个人不得拒收。").literalModel
    "第16条整款法定货币界定与不得拒收逐字映射。"
    "保留上游省略的法定货币首句与境内支付前提映射。"
    [.art16p1LegalTenderPrefix, .art16p1NoRefusalBan]

@[legal_model] def pbocCurArt16p1FullMapping : LegalModel.EnumerationMapping pbocCurArt16p1FullModel :=
  pbocCurArt16p1FullModel.mapAtoms
    [ ("中华人民共和国的法定货币是人民币。以人民币支付中华人民共和国境内的一切公共的和私人的债务，", .art16p1LegalTenderPrefix)
    , ("任何单位和个人不得拒收。", .art16p1NoRefusalBan) ]

@[legal_model] def pbocCurArt16p1BanModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 16) "1"
    "任何单位和个人不得拒收。").literalModel
    "第16条末句禁止拒收人民币。"
    "仅核对第16条上游截取引文记录。"
    [.art16p1NoRefusalBan]

@[legal_model] def pbocCurArt16p1BanMapping : LegalModel.EnumerationMapping pbocCurArt16p1BanModel :=
  pbocCurArt16p1BanModel.mapSingleExplicit "任何单位和个人不得拒收" [.art16p1NoRefusalBan]

@[norm_projection] def pbocCurArt16p1BanProjection : LegalModel.EnumerationProjection pbocCurArt16p1BanModel :=
  pbocCurArt16p1BanMapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt16p1BanMapping.decodeExact
      "拒收以人民币支付中华人民共和国境内的一切公共的和私人的债务"
      "任何单位和个人不得拒收")
    (prerequisites := ["以人民币支付中华人民共和国境内的一切公共的和私人的债务"])
    (territorialScope := some "中华人民共和国境内")

@[legal_model] def pbocCurArt17p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 17) "1"
    "人民币的单位为元，人民币辅币单位为角、分。").literalModel
    "第17条界定人民币单位为元、辅币单位为角、分。"
    "仅核对第17条第1款。"
    [.art17p1CurrencyUnits]

@[legal_model] def pbocCurArt17p1Mapping : LegalModel.EnumerationMapping pbocCurArt17p1Model :=
  pbocCurArt17p1Model.mapSingleExplicit "人民币的单位为元，人民币辅币单位为角、分" [.art17p1CurrencyUnits]

@[norm_projection] def pbocCurArt17p1Projection : LegalModel.EnumerationProjection pbocCurArt17p1Model :=
  pbocCurArt17p1Mapping.statement .composition "人民币"
    (decode := pbocCurArt17p1Mapping.decodeExact
      "人民币的单位为元，人民币辅币单位为角、分"
      "人民币的单位为元，人民币辅币单位为角、分")

@[legal_model] def pbocCurArt19p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止伪造、变造人民币。禁止出售、购买伪造、变造的人民币。禁止运输、持有、使用伪造、变造的人民币。禁止故意毁损人民币。禁止在宣传品、出版物或者其他商品上非法使用人民币图样。").literalModel
    "第19条五句人民币禁令整款逐字映射。"
    "覆盖第19条全部五句禁令。"
    [ .art19p1Sent1Counterfeit, .art19p1Sent2Trade, .art19p1Sent3TransportHoldUse
    , .art19p1Sent4Destroy, .art19p1Sent5IllegalImage ]

@[legal_model] def pbocCurArt19p1FullMapping : LegalModel.EnumerationMapping pbocCurArt19p1FullModel :=
  pbocCurArt19p1FullModel.mapAtoms
    [ ("禁止伪造、变造人民币。", .art19p1Sent1Counterfeit)
    , ("禁止出售、购买伪造、变造的人民币。", .art19p1Sent2Trade)
    , ("禁止运输、持有、使用伪造、变造的人民币。", .art19p1Sent3TransportHoldUse)
    , ("禁止故意毁损人民币。", .art19p1Sent4Destroy)
    , ("禁止在宣传品、出版物或者其他商品上非法使用人民币图样。", .art19p1Sent5IllegalImage) ]

@[legal_model] def pbocCurArt19p1S1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止伪造、变造人民币。").literalModel
    "第19条第1句禁止伪造、变造人民币。"
    "仅核对第19条第1句。"
    [.art19p1Sent1Counterfeit]

@[legal_model] def pbocCurArt19p1S1Mapping : LegalModel.EnumerationMapping pbocCurArt19p1S1Model :=
  pbocCurArt19p1S1Model.mapSingleExplicit "禁止伪造、变造人民币" [.art19p1Sent1Counterfeit]

@[norm_projection] def pbocCurArt19p1S1Projection : LegalModel.EnumerationProjection pbocCurArt19p1S1Model :=
  pbocCurArt19p1S1Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt19p1S1Mapping.decodeExact "伪造、变造人民币" "禁止伪造、变造人民币")

@[legal_model] def pbocCurArt19p1S2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止出售、购买伪造、变造的人民币。").literalModel
    "第19条第2句禁止出售、购买伪造、变造的人民币。"
    "仅核对第19条第2句。"
    [.art19p1Sent2Trade]

@[legal_model] def pbocCurArt19p1S2Mapping : LegalModel.EnumerationMapping pbocCurArt19p1S2Model :=
  pbocCurArt19p1S2Model.mapSingleExplicit "禁止出售、购买伪造、变造的人民币" [.art19p1Sent2Trade]

@[norm_projection] def pbocCurArt19p1S2Projection : LegalModel.EnumerationProjection pbocCurArt19p1S2Model :=
  pbocCurArt19p1S2Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt19p1S2Mapping.decodeExact "出售、购买伪造、变造的人民币" "禁止出售、购买伪造、变造的人民币")

@[legal_model] def pbocCurArt19p1S3Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止运输、持有、使用伪造、变造的人民币。").literalModel
    "第19条第3句禁止运输、持有、使用伪造、变造的人民币。"
    "仅核对第19条第3句。"
    [.art19p1Sent3TransportHoldUse]

@[legal_model] def pbocCurArt19p1S3Mapping : LegalModel.EnumerationMapping pbocCurArt19p1S3Model :=
  pbocCurArt19p1S3Model.mapSingleExplicit "禁止运输、持有、使用伪造、变造的人民币" [.art19p1Sent3TransportHoldUse]

@[norm_projection] def pbocCurArt19p1S3Projection : LegalModel.EnumerationProjection pbocCurArt19p1S3Model :=
  pbocCurArt19p1S3Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt19p1S3Mapping.decodeExact "运输、持有、使用伪造、变造的人民币" "禁止运输、持有、使用伪造、变造的人民币")

@[legal_model] def pbocCurArt19p1S4Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止故意毁损人民币。").literalModel
    "第19条第4句禁止故意毁损人民币。"
    "仅核对第19条第4句。"
    [.art19p1Sent4Destroy]

@[legal_model] def pbocCurArt19p1S4Mapping : LegalModel.EnumerationMapping pbocCurArt19p1S4Model :=
  pbocCurArt19p1S4Model.mapSingleExplicit "禁止故意毁损人民币" [.art19p1Sent4Destroy]

@[norm_projection] def pbocCurArt19p1S4Projection : LegalModel.EnumerationProjection pbocCurArt19p1S4Model :=
  pbocCurArt19p1S4Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt19p1S4Mapping.decodeExact "故意毁损人民币" "禁止故意毁损人民币")

@[legal_model] def pbocCurArt19p1S5Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 19) "1"
    "禁止在宣传品、出版物或者其他商品上非法使用人民币图样。").literalModel
    "第19条第5句禁止在宣传品、出版物或者其他商品上非法使用人民币图样。"
    "仅核对第19条第5句。"
    [.art19p1Sent5IllegalImage]

@[legal_model] def pbocCurArt19p1S5Mapping : LegalModel.EnumerationMapping pbocCurArt19p1S5Model :=
  pbocCurArt19p1S5Model.mapSingleExplicit "禁止在宣传品、出版物或者其他商品上非法使用人民币图样" [.art19p1Sent5IllegalImage]

@[norm_projection] def pbocCurArt19p1S5Projection : LegalModel.EnumerationProjection pbocCurArt19p1S5Model :=
  pbocCurArt19p1S5Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt19p1S5Mapping.decodeExact
      "在宣传品、出版物或者其他商品上非法使用人民币图样"
      "禁止在宣传品、出版物或者其他商品上非法使用人民币图样")

@[legal_model] def pbocCurArt21p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 21) "1"
    "残缺、污损的人民币，按照中国人民银行的规定兑换，并由中国人民银行负责收回、销毁。").literalModel
    "第21条规定残缺、污损人民币依规兑换并由央行负责收回、销毁。"
    "仅核对第21条第1款。"
    [.art21p1DamagedRmb]

@[legal_model] def pbocCurArt21p1Mapping : LegalModel.EnumerationMapping pbocCurArt21p1Model :=
  pbocCurArt21p1Model.mapSingleExplicit
    "残缺、污损的人民币，按照中国人民银行的规定兑换，并由中国人民银行负责收回、销毁"
    [.art21p1DamagedRmb]

@[norm_projection] def pbocCurArt21p1Projection : LegalModel.EnumerationProjection pbocCurArt21p1Model :=
  pbocCurArt21p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt21p1Mapping.decodeExact
      "按照中国人民银行的规定兑换残缺、污损的人民币，并负责收回、销毁"
      "残缺、污损的人民币，按照中国人民银行的规定兑换，并由中国人民银行负责收回、销毁")
    (prerequisites := ["残缺、污损的人民币"])

@[legal_model] def pbocCurArt22p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 22) "1"
    "中国人民银行设立人民币发行库，在其分支机构设立分支库。分支库调拨人民币发行基金，应当按照上级库的调拨命令办理。任何单位和个人不得违反规定，动用发行基金。").literalModel
    "第22条整款发行库设立、调拨程序与禁动发行基金逐字映射。"
    "覆盖第22条全部三句。"
    [.art22p1VaultSetup, .art22p1BranchTransferProc, .art22p1NoUnlawfulUseBan]

@[legal_model] def pbocCurArt22p1FullMapping : LegalModel.EnumerationMapping pbocCurArt22p1FullModel :=
  pbocCurArt22p1FullModel.mapAtoms
    [ ("中国人民银行设立人民币发行库，在其分支机构设立分支库。", .art22p1VaultSetup)
    , ("分支库调拨人民币发行基金，应当按照上级库的调拨命令办理。", .art22p1BranchTransferProc)
    , ("任何单位和个人不得违反规定，动用发行基金。", .art22p1NoUnlawfulUseBan) ]

@[legal_model] def pbocCurArt22p1S1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 22) "1"
    "中国人民银行设立人民币发行库，在其分支机构设立分支库。").literalModel
    "第22条第1句规定设立人民币发行库与分支库。"
    "仅核对第22条第1句。"
    [.art22p1VaultSetup]

@[legal_model] def pbocCurArt22p1S1Mapping : LegalModel.EnumerationMapping pbocCurArt22p1S1Model :=
  pbocCurArt22p1S1Model.mapSingleExplicit "中国人民银行设立人民币发行库，在其分支机构设立分支库" [.art22p1VaultSetup]

@[norm_projection] def pbocCurArt22p1S1Projection : LegalModel.EnumerationProjection pbocCurArt22p1S1Model :=
  pbocCurArt22p1S1Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt22p1S1Mapping.decodeExact
      "设立人民币发行库，在其分支机构设立分支库"
      "中国人民银行设立人民币发行库，在其分支机构设立分支库")

@[legal_model] def pbocCurArt22p1S2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 22) "1"
    "分支库调拨人民币发行基金，应当按照上级库的调拨命令办理。").literalModel
    "第22条第2句规定分支库调拨发行基金须按上级库调拨命令办理。"
    "仅核对第22条第2句。"
    [.art22p1BranchTransferProc]

@[legal_model] def pbocCurArt22p1S2Mapping : LegalModel.EnumerationMapping pbocCurArt22p1S2Model :=
  pbocCurArt22p1S2Model.mapSingleExplicit "分支库调拨人民币发行基金，应当按照上级库的调拨命令办理" [.art22p1BranchTransferProc]

@[norm_projection] def pbocCurArt22p1S2Projection : LegalModel.EnumerationProjection pbocCurArt22p1S2Model :=
  pbocCurArt22p1S2Mapping.statement .procedure "分支库"
    (decode := pbocCurArt22p1S2Mapping.decodeExact
      "调拨人民币发行基金应当按照上级库的调拨命令办理"
      "分支库调拨人民币发行基金，应当按照上级库的调拨命令办理")
    (prerequisites := ["调拨人民币发行基金"])

@[legal_model] def pbocCurArt22p1S3Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 22) "1"
    "任何单位和个人不得违反规定，动用发行基金。").literalModel
    "第22条第3句禁止违反规定动用发行基金。"
    "仅核对第22条第3句。"
    [.art22p1NoUnlawfulUseBan]

@[legal_model] def pbocCurArt22p1S3Mapping : LegalModel.EnumerationMapping pbocCurArt22p1S3Model :=
  pbocCurArt22p1S3Model.mapSingleExplicit "任何单位和个人不得违反规定，动用发行基金" [.art22p1NoUnlawfulUseBan]

@[norm_projection] def pbocCurArt22p1S3Projection : LegalModel.EnumerationProjection pbocCurArt22p1S3Model :=
  pbocCurArt22p1S3Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocCurArt22p1S3Mapping.decodeExact
      "违反规定动用发行基金"
      "任何单位和个人不得违反规定，动用发行基金")

-- 第23条第1款：上游 `i_29[0]` 截断分项（一）至（六）原文，仅投影统领句并补全整款统领句映射。
@[legal_model] def pbocCurArt23p1LeadFullModel : LegalModel (List PbocCurNormClause) :=
  monetaryPolicyTools.reading.source.literalModel
    "第23条第1款统领句逐字补齐映射（与六项列举映射合并实现整款无漏项）。"
    "仅补全整款统领句跨度。"
    [.art23p1ToolsLead]

@[legal_model] def pbocCurArt23p1LeadFullMapping : LegalModel.EnumerationMapping pbocCurArt23p1LeadFullModel :=
  pbocCurArt23p1LeadFullModel.mapSingleExplicit "中国人民银行为执行货币政策，可以运用下列货币政策工具：" [.art23p1ToolsLead]

@[legal_model] def pbocCurArt23p1LeadModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 23) "1"
    "中国人民银行为执行货币政策，可以运用下列货币政策工具：").literalModel
    "第23条第1款统领句授权央行运用六类货币政策工具。"
    "仅核对第23条第1款上游统领句记录。"
    [.art23p1ToolsLead]

@[legal_model] def pbocCurArt23p1LeadMapping : LegalModel.EnumerationMapping pbocCurArt23p1LeadModel :=
  pbocCurArt23p1LeadModel.mapSingleExplicit "中国人民银行为执行货币政策，可以运用下列货币政策工具：" [.art23p1ToolsLead]

@[norm_projection] def pbocCurArt23p1LeadProjection : LegalModel.EnumerationProjection pbocCurArt23p1LeadModel :=
  pbocCurArt23p1LeadMapping.statement .authority "中国人民银行"
    (decode := pbocCurArt23p1LeadMapping.decodeExact
      "为执行货币政策，运用下列货币政策工具：要求银行业金融机构按照规定的比例交存存款准备金；确定中央银行基准利率；为在中国人民银行开立账户的银行业金融机构办理再贴现；向商业银行提供贷款；在公开市场上买卖国债、其他政府债券和金融债券及外汇；国务院确定的其他货币政策工具"
      "中国人民银行为执行货币政策，可以运用下列货币政策工具：")
    (prerequisites := ["为执行货币政策"])

@[legal_model] def pbocCurArt23p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 23) "2"
    "中国人民银行为执行货币政策，运用前款所列货币政策工具时，可以规定具体的条件和程序。").literalModel
    "第23条第2款授权央行规定货币政策工具的具体条件和程序。"
    "仅核对第23条第2款。"
    [.art23p2ToolConditions]

@[legal_model] def pbocCurArt23p2Mapping : LegalModel.EnumerationMapping pbocCurArt23p2Model :=
  pbocCurArt23p2Model.mapSingleExplicit
    "中国人民银行为执行货币政策，运用前款所列货币政策工具时，可以规定具体的条件和程序"
    [.art23p2ToolConditions]

@[norm_projection] def pbocCurArt23p2Projection : LegalModel.EnumerationProjection pbocCurArt23p2Model :=
  pbocCurArt23p2Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt23p2Mapping.decodeExact
      "规定具体的条件和程序"
      "中国人民银行为执行货币政策，运用前款所列货币政策工具时，可以规定具体的条件和程序")
    (prerequisites := ["为执行货币政策，运用前款所列货币政策工具时"])

@[legal_model] def pbocCurArt24p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 24) "1"
    "中国人民银行依照法律、行政法规的规定经理国库。").literalModel
    "第24条规定央行依法经理国库。"
    "仅核对第24条第1款。"
    [.art24p1TreasuryPower]

@[legal_model] def pbocCurArt24p1Mapping : LegalModel.EnumerationMapping pbocCurArt24p1Model :=
  pbocCurArt24p1Model.mapSingleExplicit "中国人民银行依照法律、行政法规的规定经理国库" [.art24p1TreasuryPower]

@[norm_projection] def pbocCurArt24p1Projection : LegalModel.EnumerationProjection pbocCurArt24p1Model :=
  pbocCurArt24p1Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt24p1Mapping.decodeExact
      "依照法律、行政法规的规定经理国库"
      "中国人民银行依照法律、行政法规的规定经理国库")
    (prerequisites := ["依照法律、行政法规的规定"])

@[legal_model] def pbocCurArt25p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 25) "1"
    "中国人民银行可以代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券。").literalModel
    "第25条授权央行代理财政部门组织发行、兑付国债和其他政府债券。"
    "仅核对第25条第1款。"
    [.art25p1BondAgencyPower]

@[legal_model] def pbocCurArt25p1Mapping : LegalModel.EnumerationMapping pbocCurArt25p1Model :=
  pbocCurArt25p1Model.mapSingleExplicit
    "中国人民银行可以代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券"
    [.art25p1BondAgencyPower]

@[norm_projection] def pbocCurArt25p1Projection : LegalModel.EnumerationProjection pbocCurArt25p1Model :=
  pbocCurArt25p1Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt25p1Mapping.decodeExact
      "代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券"
      "中国人民银行可以代理国务院财政部门向各金融机构组织发行、兑付国债和其他政府债券")

@[legal_model] def pbocCurArt27p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "1"
    "中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务。具体办法由中国人民银行制定。").literalModel
    "第27条第1款整款清算服务义务与制定具体办法职权逐字映射。"
    "覆盖第27条第1款两句。"
    [.art27p1ClearingDuty, .art27p1ClearingRulesPower]

@[legal_model] def pbocCurArt27p1FullMapping : LegalModel.EnumerationMapping pbocCurArt27p1FullModel :=
  pbocCurArt27p1FullModel.mapAtoms
    [ ("中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务。", .art27p1ClearingDuty)
    , ("具体办法由中国人民银行制定。", .art27p1ClearingRulesPower) ]

@[legal_model] def pbocCurArt27p1S1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "1"
    "中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务。").literalModel
    "第27条第1款第1句规定央行组织清算系统并提供清算服务义务。"
    "仅核对第27条第1款第1句。"
    [.art27p1ClearingDuty]

@[legal_model] def pbocCurArt27p1S1Mapping : LegalModel.EnumerationMapping pbocCurArt27p1S1Model :=
  pbocCurArt27p1S1Model.mapSingleExplicit
    "中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务"
    [.art27p1ClearingDuty]

@[norm_projection] def pbocCurArt27p1S1Projection : LegalModel.EnumerationProjection pbocCurArt27p1S1Model :=
  pbocCurArt27p1S1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt27p1S1Mapping.decodeExact
      "组织或者协助组织银行业金融机构相互之间的清算系统，协调清算事项，提供清算服务"
      "中国人民银行应当组织或者协助组织银行业金融机构相互之间的清算系统，协调银行业金融机构相互之间的清算事项，提供清算服务")

@[legal_model] def pbocCurArt27p1S2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "1"
    "具体办法由中国人民银行制定。").literalModel
    "第27条第1款第2句授权央行制定清算服务具体办法。"
    "仅核对第27条第1款第2句。"
    [.art27p1ClearingRulesPower]

@[legal_model] def pbocCurArt27p1S2Mapping : LegalModel.EnumerationMapping pbocCurArt27p1S2Model :=
  pbocCurArt27p1S2Model.mapSingleExplicit "具体办法由中国人民银行制定" [.art27p1ClearingRulesPower]

@[norm_projection] def pbocCurArt27p1S2Projection : LegalModel.EnumerationProjection pbocCurArt27p1S2Model :=
  pbocCurArt27p1S2Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt27p1S2Mapping.decodeExact
      "制定清算服务的具体办法"
      "具体办法由中国人民银行制定")

@[legal_model] def pbocCurArt27p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 27) "2"
    "中国人民银行会同国务院银行业监督管理机构制定支付结算规则。").literalModel
    "第27条第2款规定会同国务院银行业监督管理机构制定支付结算规则。"
    "仅核对第27条第2款。"
    [.art27p2PaymentRulesDuty]

@[legal_model] def pbocCurArt27p2Mapping : LegalModel.EnumerationMapping pbocCurArt27p2Model :=
  pbocCurArt27p2Model.mapSingleExplicit
    "中国人民银行会同国务院银行业监督管理机构制定支付结算规则"
    [.art27p2PaymentRulesDuty]

@[norm_projection] def pbocCurArt27p2Projection : LegalModel.EnumerationProjection pbocCurArt27p2Model :=
  pbocCurArt27p2Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt27p2Mapping.decodeExact
      "会同国务院银行业监督管理机构制定支付结算规则"
      "中国人民银行会同国务院银行业监督管理机构制定支付结算规则")

@[legal_model] def pbocCurArt28p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 28) "1"
    "中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式，但贷款的期限不得超过一年。").literalModel
    "第28条整款商业银行贷款决定权与一年期上限逐字映射。"
    "覆盖第28条两分句。"
    [.art28p1LoanDiscretionPower, .art28p1LoanTermCapBan]

@[legal_model] def pbocCurArt28p1FullMapping : LegalModel.EnumerationMapping pbocCurArt28p1FullModel :=
  pbocCurArt28p1FullModel.mapAtoms
    [ ("中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式，", .art28p1LoanDiscretionPower)
    , ("但贷款的期限不得超过一年。", .art28p1LoanTermCapBan) ]

@[legal_model] def pbocCurArt28p1PowerModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 28) "1"
    "中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式").literalModel
    "第28条前半句授权央行决定对商业银行贷款的数额、期限、利率和方式。"
    "仅核对第28条前半句。"
    [.art28p1LoanDiscretionPower]

@[legal_model] def pbocCurArt28p1PowerMapping : LegalModel.EnumerationMapping pbocCurArt28p1PowerModel :=
  pbocCurArt28p1PowerModel.mapSingleExplicit
    "中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式"
    [.art28p1LoanDiscretionPower]

@[norm_projection] def pbocCurArt28p1PowerProjection : LegalModel.EnumerationProjection pbocCurArt28p1PowerModel :=
  pbocCurArt28p1PowerMapping.statement .authority "中国人民银行"
    (decode := pbocCurArt28p1PowerMapping.decodeExact
      "决定对商业银行贷款的数额、期限、利率和方式"
      "中国人民银行根据执行货币政策的需要，可以决定对商业银行贷款的数额、期限、利率和方式")
    (prerequisites := ["根据执行货币政策的需要"])

@[legal_model] def pbocCurArt28p1BanModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 28) "1"
    "但贷款的期限不得超过一年。").literalModel
    "第28条后半句禁止对商业银行贷款期限超过一年。"
    "仅核对第28条后半句。"
    [.art28p1LoanTermCapBan]

@[legal_model] def pbocCurArt28p1BanMapping : LegalModel.EnumerationMapping pbocCurArt28p1BanModel :=
  pbocCurArt28p1BanModel.mapSingleExplicit "但贷款的期限不得超过一年" [.art28p1LoanTermCapBan]

@[norm_projection] def pbocCurArt28p1BanProjection : LegalModel.EnumerationProjection pbocCurArt28p1BanModel :=
  pbocCurArt28p1BanMapping.statement .prohibition "中国人民银行"
    (decode := pbocCurArt28p1BanMapping.decodeExact
      "贷款期限超过一年"
      "但贷款的期限不得超过一年")
    (quantityConstraint := some "一年")

@[legal_model] def pbocCurArt29p1FullModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 29) "1"
    "中国人民银行不得对政府财政透支，不得直接认购、包销国债和其他政府债券。").literalModel
    "第29条整款财政透支与直接认购包销禁令逐字映射。"
    "覆盖第29条两分句。"
    [.art29p1NoFiscalOverdraftBan, .art29p1NoDirectSubBan]

@[legal_model] def pbocCurArt29p1FullMapping : LegalModel.EnumerationMapping pbocCurArt29p1FullModel :=
  pbocCurArt29p1FullModel.mapAtoms
    [ ("中国人民银行不得对政府财政透支，", .art29p1NoFiscalOverdraftBan)
    , ("不得直接认购、包销国债和其他政府债券。", .art29p1NoDirectSubBan) ]

@[legal_model] def pbocCurArt29p1OverdraftModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 29) "1"
    "中国人民银行不得对政府财政透支").literalModel
    "第29条前半句禁止对政府财政透支。"
    "仅核对第29条前半句。"
    [.art29p1NoFiscalOverdraftBan]

@[legal_model] def pbocCurArt29p1OverdraftMapping : LegalModel.EnumerationMapping pbocCurArt29p1OverdraftModel :=
  pbocCurArt29p1OverdraftModel.mapSingleExplicit "中国人民银行不得对政府财政透支" [.art29p1NoFiscalOverdraftBan]

@[norm_projection] def pbocCurArt29p1OverdraftProjection : LegalModel.EnumerationProjection pbocCurArt29p1OverdraftModel :=
  pbocCurArt29p1OverdraftMapping.statement .prohibition "中国人民银行"
    (decode := pbocCurArt29p1OverdraftMapping.decodeExact
      "对政府财政透支"
      "中国人民银行不得对政府财政透支")

@[legal_model] def pbocCurArt29p1SubModel : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 29) "1"
    "不得直接认购、包销国债和其他政府债券。").literalModel
    "第29条后半句禁止直接认购、包销国债和其他政府债券。"
    "仅核对第29条后半句。"
    [.art29p1NoDirectSubBan]

@[legal_model] def pbocCurArt29p1SubMapping : LegalModel.EnumerationMapping pbocCurArt29p1SubModel :=
  pbocCurArt29p1SubModel.mapSingleExplicit "不得直接认购、包销国债和其他政府债券" [.art29p1NoDirectSubBan]

@[norm_projection] def pbocCurArt29p1SubProjection : LegalModel.EnumerationProjection pbocCurArt29p1SubModel :=
  pbocCurArt29p1SubMapping.statement .prohibition "中国人民银行"
    (decode := pbocCurArt29p1SubMapping.decodeExact
      "直接认购、包销国债和其他政府债券"
      "不得直接认购、包销国债和其他政府债券")

@[legal_model] def pbocCurArt31p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 31) "1"
    "中国人民银行依法监测金融市场的运行情况，对金融市场实施宏观调控，促进其协调发展。").literalModel
    "第31条规定金融市场监测与宏观调控职责。"
    "仅核对第31条第1款。"
    [.art31p1MarketMonitoring]

@[legal_model] def pbocCurArt31p1Mapping : LegalModel.EnumerationMapping pbocCurArt31p1Model :=
  pbocCurArt31p1Model.mapSingleExplicit
    "中国人民银行依法监测金融市场的运行情况，对金融市场实施宏观调控，促进其协调发展"
    [.art31p1MarketMonitoring]

@[norm_projection] def pbocCurArt31p1Projection : LegalModel.EnumerationProjection pbocCurArt31p1Model :=
  pbocCurArt31p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt31p1Mapping.decodeExact
      "依法监测金融市场的运行情况，对金融市场实施宏观调控，促进其协调发展"
      "中国人民银行依法监测金融市场的运行情况，对金融市场实施宏观调控，促进其协调发展")

@[legal_model] def pbocCurArt35p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 35) "1"
    "中国人民银行根据履行职责的需要，有权要求银行业金融机构报送必要的资产负债表、利润表以及其他财务会计、统计报表和资料。").literalModel
    "第35条第1款授权央行要求银行业金融机构报送必要报表资料。"
    "仅核对第35条第1款。"
    [.art35p1ReportingPower]

@[legal_model] def pbocCurArt35p1Mapping : LegalModel.EnumerationMapping pbocCurArt35p1Model :=
  pbocCurArt35p1Model.mapSingleExplicit
    "中国人民银行根据履行职责的需要，有权要求银行业金融机构报送必要的资产负债表、利润表以及其他财务会计、统计报表和资料"
    [.art35p1ReportingPower]

@[norm_projection] def pbocCurArt35p1Projection : LegalModel.EnumerationProjection pbocCurArt35p1Model :=
  pbocCurArt35p1Mapping.statement .authority "中国人民银行"
    (decode := pbocCurArt35p1Mapping.decodeExact
      "要求银行业金融机构报送必要的资产负债表、利润表以及其他财务会计、统计报表和资料"
      "中国人民银行根据履行职责的需要，有权要求银行业金融机构报送必要的资产负债表、利润表以及其他财务会计、统计报表和资料")
    (prerequisites := ["根据履行职责的需要"])

@[legal_model] def pbocCurArt35p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 35) "2"
    "中国人民银行应当和国务院银行业监督管理机构、国务院其他金融监督管理机构建立监督管理信息共享机制。").literalModel
    "第35条第2款规定建立跨金融监管信息共享机制。"
    "仅核对第35条第2款。"
    [.art35p2InfoSharingDuty]

@[legal_model] def pbocCurArt35p2Mapping : LegalModel.EnumerationMapping pbocCurArt35p2Model :=
  pbocCurArt35p2Model.mapSingleExplicit
    "中国人民银行应当和国务院银行业监督管理机构、国务院其他金融监督管理机构建立监督管理信息共享机制"
    [.art35p2InfoSharingDuty]

@[norm_projection] def pbocCurArt35p2Projection : LegalModel.EnumerationProjection pbocCurArt35p2Model :=
  pbocCurArt35p2Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt35p2Mapping.decodeExact
      "和国务院银行业监督管理机构、国务院其他金融监督管理机构建立监督管理信息共享机制"
      "中国人民银行应当和国务院银行业监督管理机构、国务院其他金融监督管理机构建立监督管理信息共享机制")

@[legal_model] def pbocCurArt36p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 36) "1"
    "中国人民银行负责统一编制全国金融统计数据、报表，并按照国家有关规定予以公布。").literalModel
    "第36条规定统一编制并公布全国金融统计数据报表。"
    "仅核对第36条第1款。"
    [.art36p1FinancialStats]

@[legal_model] def pbocCurArt36p1Mapping : LegalModel.EnumerationMapping pbocCurArt36p1Model :=
  pbocCurArt36p1Model.mapSingleExplicit
    "中国人民银行负责统一编制全国金融统计数据、报表，并按照国家有关规定予以公布"
    [.art36p1FinancialStats]

@[norm_projection] def pbocCurArt36p1Projection : LegalModel.EnumerationProjection pbocCurArt36p1Model :=
  pbocCurArt36p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt36p1Mapping.decodeExact
      "负责统一编制全国金融统计数据、报表，并按照国家有关规定予以公布"
      "中国人民银行负责统一编制全国金融统计数据、报表，并按照国家有关规定予以公布")

@[legal_model] def pbocCurArt37p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 37) "1"
    "中国人民银行应当建立、健全本系统的稽核、检查制度，加强内部的监督管理。").literalModel
    "第37条规定建立健全本系统稽核检查制度。"
    "仅核对第37条第1款。"
    [.art37p1InternalAudit]

@[legal_model] def pbocCurArt37p1Mapping : LegalModel.EnumerationMapping pbocCurArt37p1Model :=
  pbocCurArt37p1Model.mapSingleExplicit
    "中国人民银行应当建立、健全本系统的稽核、检查制度，加强内部的监督管理"
    [.art37p1InternalAudit]

@[norm_projection] def pbocCurArt37p1Projection : LegalModel.EnumerationProjection pbocCurArt37p1Model :=
  pbocCurArt37p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt37p1Mapping.decodeExact
      "建立、健全本系统的稽核、检查制度，加强内部的监督管理"
      "中国人民银行应当建立、健全本系统的稽核、检查制度，加强内部的监督管理")

@[legal_model] def pbocCurArt38p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 38) "1"
    "中国人民银行实行独立的财务预算管理制度。").literalModel
    "第38条第1款规定央行实行独立财务预算管理制度。"
    "仅核对第38条第1款。"
    [.art38p1IndependentBudget]

@[legal_model] def pbocCurArt38p1Mapping : LegalModel.EnumerationMapping pbocCurArt38p1Model :=
  pbocCurArt38p1Model.mapSingleExplicit "中国人民银行实行独立的财务预算管理制度" [.art38p1IndependentBudget]

@[norm_projection] def pbocCurArt38p1Projection : LegalModel.EnumerationProjection pbocCurArt38p1Model :=
  pbocCurArt38p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt38p1Mapping.decodeExact
      "实行独立的财务预算管理制度"
      "中国人民银行实行独立的财务预算管理制度")

@[legal_model] def pbocCurArt38p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 38) "2"
    "中国人民银行的预算经国务院财政部门审核后，纳入中央预算，接受国务院财政部门的预算执行监督。").literalModel
    "第38条第2款规定央行预算审核、纳入中央预算及执行监督程序。"
    "仅核对第38条第2款。"
    [.art38p2BudgetProcedure]

@[legal_model] def pbocCurArt38p2Mapping : LegalModel.EnumerationMapping pbocCurArt38p2Model :=
  pbocCurArt38p2Model.mapSingleExplicit
    "中国人民银行的预算经国务院财政部门审核后，纳入中央预算，接受国务院财政部门的预算执行监督"
    [.art38p2BudgetProcedure]

@[norm_projection] def pbocCurArt38p2Projection : LegalModel.EnumerationProjection pbocCurArt38p2Model :=
  pbocCurArt38p2Mapping.statement .procedure "中国人民银行"
    (decode := pbocCurArt38p2Mapping.decodeExact
      "预算经国务院财政部门审核后纳入中央预算，接受国务院财政部门的预算执行监督"
      "中国人民银行的预算经国务院财政部门审核后，纳入中央预算，接受国务院财政部门的预算执行监督")

@[legal_model] def pbocCurArt39p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 39) "1"
    "中国人民银行每一会计年度的收入减除该年度支出，并按照国务院财政部门核定的比例提取总准备金后的净利润，全部上缴中央财政。").literalModel
    "第39条第1款规定净利润全部上缴中央财政。"
    "仅核对第39条第1款。"
    [.art39p1NetProfitRemit]

@[legal_model] def pbocCurArt39p1Mapping : LegalModel.EnumerationMapping pbocCurArt39p1Model :=
  pbocCurArt39p1Model.mapSingleExplicit
    "中国人民银行每一会计年度的收入减除该年度支出，并按照国务院财政部门核定的比例提取总准备金后的净利润，全部上缴中央财政"
    [.art39p1NetProfitRemit]

@[norm_projection] def pbocCurArt39p1Projection : LegalModel.EnumerationProjection pbocCurArt39p1Model :=
  pbocCurArt39p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt39p1Mapping.decodeExact
      "每一会计年度的收入减除该年度支出，并按照国务院财政部门核定的比例提取总准备金后的净利润，全部上缴中央财政"
      "中国人民银行每一会计年度的收入减除该年度支出，并按照国务院财政部门核定的比例提取总准备金后的净利润，全部上缴中央财政")
    (proceduralTiming := some "每一会计年度")
    (quantityConstraint := some "全部净利润")

@[legal_model] def pbocCurArt39p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 39) "2"
    "中国人民银行的亏损由中央财政拨款弥补。").literalModel
    "第39条第2款规定央行亏损由中央财政拨款弥补。"
    "仅核对第39条第2款。"
    [.art39p2DeficitSubsidy]

@[legal_model] def pbocCurArt39p2Mapping : LegalModel.EnumerationMapping pbocCurArt39p2Model :=
  pbocCurArt39p2Model.mapSingleExplicit "中国人民银行的亏损由中央财政拨款弥补" [.art39p2DeficitSubsidy]

@[norm_projection] def pbocCurArt39p2Projection : LegalModel.EnumerationProjection pbocCurArt39p2Model :=
  pbocCurArt39p2Mapping.statement .other "中央财政"
    (decode := pbocCurArt39p2Mapping.decodeExact
      "弥补中国人民银行的亏损"
      "中国人民银行的亏损由中央财政拨款弥补")
    (prerequisites := ["中国人民银行出现亏损"])

@[legal_model] def pbocCurArt40p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 40) "1"
    "中国人民银行的财务收支和会计事务，应当执行法律、行政法规和国家统一的财务、会计制度，接受国务院审计机关和财政部门依法分别进行的审计和监督。").literalModel
    "第40条规定财会制度执行与审计、财政双监督。"
    "仅核对第40条第1款。"
    [.art40p1AuditAndFinance]

@[legal_model] def pbocCurArt40p1Mapping : LegalModel.EnumerationMapping pbocCurArt40p1Model :=
  pbocCurArt40p1Model.mapSingleExplicit
    "中国人民银行的财务收支和会计事务，应当执行法律、行政法规和国家统一的财务、会计制度，接受国务院审计机关和财政部门依法分别进行的审计和监督"
    [.art40p1AuditAndFinance]

@[norm_projection] def pbocCurArt40p1Projection : LegalModel.EnumerationProjection pbocCurArt40p1Model :=
  pbocCurArt40p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt40p1Mapping.decodeExact
      "财务收支和会计事务应当执行法律、行政法规和国家统一的财务、会计制度，接受国务院审计机关和财政部门依法分别进行的审计和监督"
      "中国人民银行的财务收支和会计事务，应当执行法律、行政法规和国家统一的财务、会计制度，接受国务院审计机关和财政部门依法分别进行的审计和监督")

@[legal_model] def pbocCurArt41p1Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 41) "1"
    "中国人民银行应当于每一会计年度结束后的三个月内，编制资产负债表、损益表和相关的财务会计报表，并编制年度报告，按照国家有关规定予以公布。").literalModel
    "第41条第1款规定会计年度结束后三个月内编制并公布报表与年报。"
    "仅核对第41条第1款。"
    [.art41p1AnnualReport]

@[legal_model] def pbocCurArt41p1Mapping : LegalModel.EnumerationMapping pbocCurArt41p1Model :=
  pbocCurArt41p1Model.mapSingleExplicit
    "中国人民银行应当于每一会计年度结束后的三个月内，编制资产负债表、损益表和相关的财务会计报表，并编制年度报告，按照国家有关规定予以公布"
    [.art41p1AnnualReport]

@[norm_projection] def pbocCurArt41p1Projection : LegalModel.EnumerationProjection pbocCurArt41p1Model :=
  pbocCurArt41p1Mapping.statement .duty "中国人民银行"
    (decode := pbocCurArt41p1Mapping.decodeExact
      "编制资产负债表、损益表和相关的财务会计报表，并编制年度报告，按照国家有关规定予以公布"
      "中国人民银行应当于每一会计年度结束后的三个月内，编制资产负债表、损益表和相关的财务会计报表，并编制年度报告，按照国家有关规定予以公布")
    (proceduralTiming := some "每一会计年度结束后的三个月内")

@[legal_model] def pbocCurArt41p2Model : LegalModel (List PbocCurNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 41) "2"
    "中国人民银行的会计年度自公历1月1日起至12月31日止。").literalModel
    "第41条第2款界定央行会计年度起止。"
    "仅核对第41条第2款。"
    [.art41p2FiscalYearDef]

@[legal_model] def pbocCurArt41p2Mapping : LegalModel.EnumerationMapping pbocCurArt41p2Model :=
  pbocCurArt41p2Model.mapSingleExplicit "中国人民银行的会计年度自公历1月1日起至12月31日止" [.art41p2FiscalYearDef]

@[norm_projection] def pbocCurArt41p2Projection : LegalModel.EnumerationProjection pbocCurArt41p2Model :=
  pbocCurArt41p2Mapping.statement .composition "中国人民银行"
    (decode := pbocCurArt41p2Mapping.decodeExact
      "会计年度自公历1月1日起至12月31日止"
      "中国人民银行的会计年度自公历1月1日起至12月31日止")

end CnLaw.Semantics.Economic.CentralBankAndBankingSupervision.PBOCCurrencyAndPolicy
