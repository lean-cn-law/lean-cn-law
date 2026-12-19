import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第25条：支付结算监测义务主体衔接

2022年9月2日通过，2022年12月1日起施行（现行有效，`cn_08_004`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第25条全部两款，并对照第6条第5款、第15条第1款、第18条第1款及第43条，
核查统一缺陷账本线索 `9ad71f0b593d`：第25条第2款将「提供支付结算服务」的监测识别处置
义务配置给电信业务经营者、互联网服务提供者，而第15条列明支付结算由银行业金融机构、
非银行支付机构提供，可能形成义务主体空集。此处只作防误报核验；候选解释全部 `unverified`，
不进入现行规则集，不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 第25条第2款四项列举业务（含第（四）项支付结算服务）按官方现行文本逐项保留原文与项号；
- 第2款主体与第（一）至（三）项业务按文义建模；第（四）项支付结算业务的实际提供主体
  是否应纳入该款主体范围，仅作为候选对照并列，不当作已核实结论；
- 金额统一以整数「分」表示；罚款区间端点均计入本数，情节轻重为外部裁量事实；
- 不建模第25条之外的电信、互联网、金融具体监管程序，也不评价行政处罚裁量基准。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PaymentMonitoring

open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_eq_established_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_and_decide_iff (p q : Prop) [Decidable p] [Decidable q] :
    FactStatus.ofBool (decide p && decide q) = .established ↔ p ∧ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [FactStatus.ofBool, hp, hq]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all2_eq_established_iff (a b : FactStatus) :
    FactStatus.all [a, b] = .established ↔
      a = .established ∧ b = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all3_eq_established_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第6条第5款、第15条第1款：四类风险防控主体与支付结算服务主体 -/

@[legal_source] def art6p5Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 6, "5"⟩
  quotation := "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。"

@[legal_source] def art15p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 15, "1"⟩
  quotation := "银行业金融机构、非银行支付机构为客户开立银行账户、支付账户及提供支付结算服务，和与客户业务关系存续期间，应当建立客户尽职调查制度，依法识别受益所有人，采取相应风险管理措施，防范银行账户、支付账户等被用于电信网络诈骗活动。"

/-- 第6条第5款并列的四类主体；各项可同时成立，未核定为未定。 -/
@[legal_model] structure ProviderKind where
  telecomOperator : FactStatus
  bankingInstitution : FactStatus
  nonBankPaymentInstitution : FactStatus
  internetServiceProvider : FactStatus

/-- 第6条第5款风险防控主体：四类主体择一成立即可。 -/
@[legal_model] def riskControlSubject (k : ProviderKind) : FactStatus :=
  k.telecomOperator.or (k.bankingInstitution.or
    (k.nonBankPaymentInstitution.or k.internetServiceProvider))

@[legal_model] def providerModel : LegalModel (ProviderKind → FactStatus) :=
  ⟨{ source := art6p5Source
     methods := [.literal]
     conclusion := "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者四类并列承担风险防控责任。"
     scopeNote := "本条仅确认四类主体并列，不据此推定任一主体承担其他条款的专门监测义务。"
     externalFacts := ["主体是否属于四类机构之一。"] },
   riskControlSubject⟩

/-- 第15条支付结算服务提供主体：银行业金融机构或者非银行支付机构。 -/
@[legal_model] def paymentSettlementProvider (k : ProviderKind) : FactStatus :=
  k.bankingInstitution.or k.nonBankPaymentInstitution

@[legal_model] def paymentProviderModel : LegalModel (ProviderKind → FactStatus) :=
  ⟨{ source := art15p1Source
     methods := [.literal]
     conclusion := "第15条将开立银行账户、支付账户及提供支付结算服务的客户尽职调查等义务配置给银行业金融机构和非银行支付机构。"
     scopeNote := "仅提取第15条主体范围，不将第15条尽职调查义务等同于第25条第2款监测义务。"
     externalFacts := ["主体是否为银行业金融机构或非银行支付机构。"] },
   paymentSettlementProvider⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem riskControlSubject_iff (k : ProviderKind) :
    riskControlSubject k = .established ↔
      k.telecomOperator = .established ∨ k.bankingInstitution = .established ∨
      k.nonBankPaymentInstitution = .established ∨
      k.internetServiceProvider = .established := by
  unfold riskControlSubject
  simp [or_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem paymentSettlementProvider_iff (k : ProviderKind) :
    paymentSettlementProvider k = .established ↔
      k.bankingInstitution = .established ∨
      k.nonBankPaymentInstitution = .established := by
  unfold paymentSettlementProvider
  exact or_eq_established_iff _ _

/-! ## 第25条：禁止支持帮助与第二款监测识别处置义务 -/

@[legal_source] def art25p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "1"⟩
  quotation := "任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助："

@[legal_source] def art25p1Item1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "1.1"⟩
  quotation := "（一）出售、提供个人信息；"

@[legal_source] def art25p1Item2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "1.2"⟩
  quotation := "（二）帮助他人通过虚拟货币交易等方式洗钱；"

@[legal_source] def art25p1Item3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "1.3"⟩
  quotation := "（三）其他为电信网络诈骗活动提供支持或者帮助的行为。"

@[legal_source] def art25p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "2"⟩
  quotation := "电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置："

@[legal_source] def art25p2Item1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "2.1"⟩
  quotation := "（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；"

@[legal_source] def art25p2Item2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "2.2"⟩
  quotation := "（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；"

@[legal_source] def art25p2Item3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "2.3"⟩
  quotation := "（三）提供应用程序、网站等网络技术、产品的制作、维护服务；"

@[legal_source] def art25p2Item4Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 25, "2.4"⟩
  quotation := "（四）提供支付结算服务。"

@[legal_model] structure SupportHelpFacts where
  anyUnitOrIndividual : FactStatus
  providesSupportForFraud : FactStatus
  /-- 第（一）项：出售、提供个人信息。 -/
  itemPersonalInfo : FactStatus
  /-- 第（二）项：帮助他人通过虚拟货币交易等方式洗钱。 -/
  itemMoneyLaundering : FactStatus
  /-- 第（三）项：其他为电信网络诈骗活动提供支持或者帮助的行为。 -/
  itemOtherSupport : FactStatus

/-- 第25条第1款三项列举支持帮助行为择一成立。 -/
@[legal_model] def supportItemListed (f : SupportHelpFacts) : FactStatus :=
  f.itemPersonalInfo.or (f.itemMoneyLaundering.or f.itemOtherSupport)

@[legal_model] def art25p1Prohibited (f : SupportHelpFacts) : FactStatus :=
  FactStatus.all [f.anyUnitOrIndividual, f.providesSupportForFraud, supportItemListed f]

@[legal_model] def art25p1Model : LegalModel (SupportHelpFacts → FactStatus) :=
  ⟨{ source := art25p1Source
     methods := [.literal]
     supporting := [⟨art25p1Item1Source, .relatedProvision, "第（一）项出售、提供个人信息。"⟩,
       ⟨art25p1Item2Source, .relatedProvision, "第（二）项帮助他人通过虚拟货币交易等方式洗钱。"⟩,
       ⟨art25p1Item3Source, .relatedProvision, "第（三）项其他支持、帮助行为。"⟩]
     conclusion := "任何单位和个人不得为他人实施电信网络诈骗活动提供出售提供个人信息、帮助洗钱或者其他支持帮助行为。"
     scopeNote := "仅核对主体、帮助电信网络诈骗事实与三项列举行为；不判断情节、责任或竞合。"
     externalFacts := ["主体是否为任何单位或个人、是否提供支持帮助及三项列举行为是否成立。"] },
   art25p1Prohibited⟩

/-- 第25条第2款义务主体：仅列电信业务经营者和互联网服务提供者。 -/
@[legal_model] def art25p2DutySubject (k : ProviderKind) : FactStatus :=
  k.telecomOperator.or k.internetServiceProvider

/-- 第25条第2款案涉业务与主体；四项业务逐项登记。 -/
@[legal_model] structure MonitoringCase where
  provider : ProviderKind
  /-- 第（一）项：网络资源服务。 -/
  networkResources : FactStatus
  /-- 第（二）项：网络推广服务。 -/
  networkPromotion : FactStatus
  /-- 第（三）项：应用程序、网站等网络技术、产品的制作、维护服务。 -/
  applicationTech : FactStatus
  /-- 第（四）项：提供支付结算服务。 -/
  paymentSettlement : FactStatus

/-- 第25条第2款四项列举业务择一成立。 -/
@[legal_model] def listedBusiness (c : MonitoringCase) : FactStatus :=
  c.networkResources.or (c.networkPromotion.or
    (c.applicationTech.or c.paymentSettlement))

/-- 第25条第2款监测识别处置义务的适用状态：主体范围与列举业务范围均需成立。 -/
@[legal_model] def art25p2MonitoringDuty (c : MonitoringCase) : FactStatus :=
  FactStatus.all [art25p2DutySubject c.provider, listedBusiness c]

@[legal_model] def art25p2Model :
    LegalModel ((ProviderKind → FactStatus) × (MonitoringCase → FactStatus) ×
      (MonitoringCase → FactStatus)) :=
  ⟨{ source := art25p2Source
     methods := [.literal]
     supporting := [⟨art25p2Item1Source, .relatedProvision, "第（一）项网络资源服务。"⟩,
       ⟨art25p2Item2Source, .relatedProvision, "第（二）项网络推广服务。"⟩,
       ⟨art25p2Item3Source, .relatedProvision, "第（三）项应用程序、网站等网络技术、产品制作维护服务。"⟩,
       ⟨art25p2Item4Source, .relatedProvision, "第（四）项提供支付结算服务。"⟩,
       ⟨art15p1Source, .relatedProvision, "第15条列明支付结算服务由银行业金融机构、非银行支付机构提供。"⟩]
     conclusion := "第25条第2款监测识别处置义务的主体仅列电信业务经营者、互联网服务提供者；所列业务包括网络资源、网络推广、应用程序网站技术及第四项支付结算服务。"
     scopeNote := "第四项支付结算服务由第15条列明的银行业金融机构、非银行支付机构提供，但第25条第2款主体未列后者；是否扩张主体解释待法学复核，不自行填补。"
     externalFacts := ["主体类别是否属于电信业务经营者或互联网服务提供者。", "四项列举业务是否分别成立。"] },
   (art25p2DutySubject, listedBusiness, art25p2MonitoringDuty)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art25p1Prohibited_iff (f : SupportHelpFacts) :
    art25p1Prohibited f = .established ↔
      f.anyUnitOrIndividual = .established ∧
      f.providesSupportForFraud = .established ∧
      (f.itemPersonalInfo = .established ∨
        f.itemMoneyLaundering = .established ∨
        f.itemOtherSupport = .established) := by
  unfold art25p1Prohibited supportItemListed
  rw [all3_eq_established_iff]
  simp [or_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art25p2MonitoringDuty_iff (c : MonitoringCase) :
    art25p2MonitoringDuty c = .established ↔
      (c.provider.telecomOperator = .established ∨
        c.provider.internetServiceProvider = .established) ∧
      (c.networkResources = .established ∨
        c.networkPromotion = .established ∨
        c.applicationTech = .established ∨
        c.paymentSettlement = .established) := by
  unfold art25p2MonitoringDuty listedBusiness art25p2DutySubject
  rw [all2_eq_established_iff]
  simp [or_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art25p2DutySubject_iff (k : ProviderKind) :
    art25p2DutySubject k = .established ↔
      k.telecomOperator = .established ∨ k.internetServiceProvider = .established := by
  unfold art25p2DutySubject
  exact or_eq_established_iff _ _

/-! ## 第18条第1款：异常账户和可疑交易监测义务 -/

@[legal_source] def art18p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 18, "1"⟩
  quotation := "银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。"

@[legal_model] structure AccountServiceFacts where
  provider : ProviderKind
  accountOrPaymentSettlementService : FactStatus

@[legal_model] def art18MonitoringDuty (f : AccountServiceFacts) : FactStatus :=
  FactStatus.all
    [paymentSettlementProvider f.provider, f.accountOrPaymentSettlementService]

@[legal_model] def art18Model : LegalModel (AccountServiceFacts → FactStatus) :=
  ⟨{ source := art18p1Source
     methods := [.literal]
     conclusion := "第18条第1款异常账户和可疑交易监测义务的主体为银行业金融机构、非银行支付机构，对象为银行账户、支付账户及支付结算服务。"
     scopeNote := "第18条与第25条第2款是不同条款的独立义务；第18条不能当然填补第25条第2款主体范围。"
     externalFacts := ["主体是否为银行业金融机构或非银行支付机构，及是否涉及相关账户或支付结算服务。"] },
   art18MonitoringDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art18MonitoringDuty_iff (f : AccountServiceFacts) :
    art18MonitoringDuty f = .established ↔
      paymentSettlementProvider f.provider = .established ∧
      f.accountOrPaymentSettlementService = .established := by
  unfold art18MonitoringDuty
  exact all2_eq_established_iff _ _

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem art25p2DutySubject_bank_only_negated (k : ProviderKind)
    (ht : k.telecomOperator = .negated)
    (hi : k.internetServiceProvider = .negated) :
    art25p2DutySubject k = .negated := by
  unfold art25p2DutySubject
  simp [FactStatus.or, ht, hi]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem paymentSettlementProvider_bank_est (k : ProviderKind)
    (hb : k.bankingInstitution = .established) :
    paymentSettlementProvider k = .established := by
  unfold paymentSettlementProvider
  simp [FactStatus.or, hb]

/-- 对仅属银行业金融机构（或非银行支付机构）而不属电信/互联网主体的支付结算服务提供者，
第18条第1款监测义务可以成立，但第25条第2款监测义务因主体范围否定而不能成立；
第18条不填补第25条第2款的主体缺口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art18_does_not_fill_art25p2
    (k : ProviderKind) (business : FactStatus)
    (hb : k.bankingInstitution = .established)
    (ht : k.telecomOperator = .negated)
    (hi : k.internetServiceProvider = .negated)
    (hbiz : business = .established) :
    art18MonitoringDuty ⟨k, business⟩ = .established ∧
    art25p2MonitoringDuty ⟨k, .negated, .negated, .negated, business⟩ = .negated := by
  constructor
  · unfold art18MonitoringDuty
    simp [FactStatus.all, FactStatus.and, paymentSettlementProvider_bank_est k hb, hbiz]
  · unfold art25p2MonitoringDuty listedBusiness
    simp [FactStatus.all, FactStatus.and, FactStatus.or,
      art25p2DutySubject_bank_only_negated k ht hi, hbiz]

/-- 合成对照：同一银行类支付主体及同一支付结算业务，第15条主体、第18条义务成立，
第25条第2款义务主体与义务均不成立；同时展示电信业务经营者的正例。
防误报；不作为缺陷入库；待法学复核。 -/
theorem paymentSubjectExamples :
    let bankOnly : ProviderKind :=
      { telecomOperator := .negated, bankingInstitution := .established,
        nonBankPaymentInstitution := .negated, internetServiceProvider := .negated }
    let telecomOnly : ProviderKind :=
      { telecomOperator := .established, bankingInstitution := .negated,
        nonBankPaymentInstitution := .negated, internetServiceProvider := .negated }
    paymentSettlementProvider bankOnly = .established ∧
    art18MonitoringDuty ⟨bankOnly, .established⟩ = .established ∧
    art25p2DutySubject bankOnly = .negated ∧
    art25p2MonitoringDuty ⟨bankOnly, .negated, .negated, .negated, .established⟩ =
      .negated ∧
    riskControlSubject bankOnly = .established ∧
    art25p2MonitoringDuty ⟨telecomOnly, .established, .negated, .negated, .negated⟩ =
      .established ∧
    art25p2MonitoringDuty ⟨telecomOnly, .negated, .negated, .negated, .undetermined⟩ =
      .undetermined := by
  decide

/-! ## 第43条：违反第25条第2款的行政罚款幅度 -/

@[legal_source] def art43Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_004", "2022-12-01", 43, "1"⟩
  quotation := "违反本法第二十五条第二款规定，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、关闭网站或者应用程序，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款。"

/-- 第43条对单位的罚款区间校验（单位：分）。`violation` 表示违反第25条第2款，
`serious` 表示情节严重（否定即情节较轻，未定保留未定）。 -/
@[legal_model] def art43FineEligible (violation serious : FactStatus) (amountFen : Nat) :
    FactStatus :=
  FactStatus.all
    [violation,
     match serious with
     | .established => FactStatus.ofBool (decide (50000000 ≤ amountFen ∧ amountFen ≤ 500000000))
     | .negated => FactStatus.ofBool (decide (5000000 ≤ amountFen ∧ amountFen ≤ 50000000))
     | .undetermined => .undetermined]

@[legal_model] def art43Model : LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := art43Source
     methods := [.literal]
     conclusion := "违反第25条第2款时，单位罚款在情节较轻档为五万元至五十万元，情节严重档为五十万元至五百万元；上下限均含本数。"
     scopeNote := "仅核验单位罚款金额区间；警告、通报批评、责令改正、业务处置及直接责任人员罚款另计。"
     assumptions := ["金额以整数分计；情节轻重由外部裁量认定，未认定时保持未定。"]
     externalFacts := ["是否违反第25条第2款、情节轻重及拟处罚金额。"] },
   art43FineEligible⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art43FineEligible_iff (violation serious : FactStatus) (n : Nat) :
    art43FineEligible violation serious n = .established ↔
      violation = .established ∧
        ((serious = .established ∧ 50000000 ≤ n ∧ n ≤ 500000000) ∨
         (serious = .negated ∧ 5000000 ≤ n ∧ n ≤ 50000000)) := by
  unfold art43FineEligible
  rw [all2_eq_established_iff]
  cases violation <;> cases serious <;>
    simp [ofBool_and_decide_iff]

/-- 合成对照：轻档5万元与50万元端点计入，低于5万元否定；重档50万元与500万元计入，
超过500万元否定；情节未定保留未定；无违反时不成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art43BoundaryExamples :
    art43FineEligible .established .negated 5000000 = .established ∧
    art43FineEligible .established .negated 50000000 = .established ∧
    art43FineEligible .established .negated 4999999 = .negated ∧
    art43FineEligible .established .negated 50000001 = .negated ∧
    art43FineEligible .established .established 50000000 = .established ∧
    art43FineEligible .established .established 500000000 = .established ∧
    art43FineEligible .established .established 500000001 = .negated ∧
    art43FineEligible .established .undetermined 30000000 = .undetermined ∧
    art43FineEligible .negated .established 30000000 = .negated := by
  decide

/-! ## 候选解释：支付结算业务监测义务主体是否可扩张 -/

/-- 严格文义：第25条第2款义务主体仅列电信业务经营者、互联网服务提供者两类主体。 -/
@[legal_model] def literalMonitoringStatus (c : MonitoringCase) : FactStatus :=
  art25p2MonitoringDuty c

/-- 体系目的候选：仅就第（四）项支付结算业务，将实际提供该业务的银行业金融机构、
非银行支付机构纳入监测义务主体；第（一）至（三）项业务仍限于电信业务经营者、
互联网服务提供者。 -/
@[legal_model] def extendedMonitoringStatus (c : MonitoringCase) : FactStatus :=
  FactStatus.all
    [(art25p2DutySubject c.provider).or
       ((paymentSettlementProvider c.provider).and c.paymentSettlement),
     listedBusiness c]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem listedBusiness_iff (c : MonitoringCase) :
    listedBusiness c = .established ↔
      (c.networkResources = .established ∨
        c.networkPromotion = .established ∨
        c.applicationTech = .established ∨
        c.paymentSettlement = .established) := by
  unfold listedBusiness
  simp [or_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem literalStatus_iff (c : MonitoringCase) :
    literalMonitoringStatus c = .established ↔
      (c.provider.telecomOperator = .established ∨
        c.provider.internetServiceProvider = .established) ∧
      listedBusiness c = .established := by
  unfold literalMonitoringStatus
  rw [art25p2MonitoringDuty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (listedBusiness_iff c).mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (listedBusiness_iff c).mp h2⟩

@[legal_model] def monitoringCandidateModel :
    LegalModel ((MonitoringCase → FactStatus) × (MonitoringCase → FactStatus)) :=
  ⟨{ source := art25p2Source
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨art15p1Source, .relatedProvision,
       "第15条列明支付结算服务由银行业金融机构、非银行支付机构提供。"⟩,
       ⟨art18p1Source, .relatedProvision,
       "第18条另设异常账户和可疑交易监测义务，对象与第25条第2款不同。"⟩]
     conclusion := "第25条第2款文义主体仅列电信业务经营者、互联网服务提供者；第（四）项支付结算业务的实际提供主体是否应纳入该款主体范围属候选解释争点。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集；不将主体缺口直接定性为缺陷。"
     externalFacts := ["案涉业务是否属于第25条第2款所列范围及主体类别。"] },
   (literalMonitoringStatus, extendedMonitoringStatus)⟩

@[legal_auxiliary "第25条第2款监测义务主体缺口的候选解释记录，非现行法律判断"]
def literalMonitoringCandidate : Interpretation.Candidate MonitoringCase where
  id := "telecom-fraud-art25p2-literal-subject"
  provisionId := "cn_08_004#art25p2"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第25条第2款义务主体严格文义假设"
             effectiveDate := some 20221201
             scopeNote := "仅检验主体是否限于电信业务经营者、互联网服务提供者两类，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => literalMonitoringStatus c = .established

@[legal_auxiliary "第25条第2款监测义务主体缺口的候选解释记录，非现行法律判断"]
def extendedMonitoringCandidate : Interpretation.Candidate MonitoringCase where
  id := "telecom-fraud-art25p2-extended-subject"
  provisionId := "cn_08_004#art25p2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "支付结算实际提供主体纳入监测义务的候选假设"
             effectiveDate := some 20221201
             scopeNote := "仅检验银行业金融机构、非银行支付机构可否就第（四）项支付结算业务纳入第25条第2款主体，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => extendedMonitoringStatus c = .established

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem extendedMonitoringStatus_iff (c : MonitoringCase) :
    extendedMonitoringStatus c = .established ↔
      ((c.provider.telecomOperator = .established ∨
        c.provider.internetServiceProvider = .established) ∨
       ((c.provider.bankingInstitution = .established ∨
         c.provider.nonBankPaymentInstitution = .established) ∧
        c.paymentSettlement = .established)) ∧
      listedBusiness c = .established := by
  unfold extendedMonitoringStatus art25p2DutySubject paymentSettlementProvider
  rw [all2_eq_established_iff]
  constructor
  · rintro ⟨hsub, hbiz⟩
    refine ⟨?_, hbiz⟩
    rcases (or_eq_established_iff _ _).mp hsub with h12 | h34
    · exact Or.inl ((or_eq_established_iff _ _).mp h12)
    · obtain ⟨hbn, hp⟩ := (FactStatus.and_eq_established_iff _ _).mp h34
      exact Or.inr ⟨(or_eq_established_iff _ _).mp hbn, hp⟩
  · rintro ⟨hsub, hbiz⟩
    refine ⟨?_, hbiz⟩
    rcases hsub with h12 | ⟨hbn, hp⟩
    · exact (or_eq_established_iff _ _).mpr
        (Or.inl ((or_eq_established_iff _ _).mpr h12))
    · exact (or_eq_established_iff _ _).mpr
        (Or.inr ((FactStatus.and_eq_established_iff _ _).mpr
          ⟨(or_eq_established_iff _ _).mpr hbn, hp⟩))

/-- 逐案充要条件：对任一具体案件，两候选解释在该案上发生分歧，当且仅当
案涉业务包含第（四）项支付结算、银行业金融机构或非银行支付机构实际提供该业务，
且电信业务经营者与互联网服务提供者均未认定成立。两候选均不进入现行规则集，
且对全部案件适用（`applies` 恒真），故分歧只取决于两候选的逐案取值。
防误报；不作为缺陷入库；待法学复核。 -/
theorem monitoring_candidates_disagree_iff (c : MonitoringCase) :
    literalMonitoringCandidate.isCurrent = false ∧
    extendedMonitoringCandidate.isCurrent = false ∧
    literalMonitoringCandidate.applies c ∧ extendedMonitoringCandidate.applies c ∧
    (Interpretation.DisagreeOn (fun d => d = c)
      literalMonitoringCandidate.holds extendedMonitoringCandidate.holds ↔
      (c.provider.bankingInstitution = .established ∨
        c.provider.nonBankPaymentInstitution = .established) ∧
      c.paymentSettlement = .established ∧
      c.provider.telecomOperator ≠ .established ∧
      c.provider.internetServiceProvider ≠ .established) := by
  refine ⟨rfl, rfl, trivial, trivial, ?_⟩
  constructor
  · rintro ⟨d, hd, hdiff⟩
    rw [hd] at hdiff
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1l : literalMonitoringStatus c = .established := by
        simpa [literalMonitoringCandidate] using h1
      have h2e : ¬ extendedMonitoringStatus c = .established := by
        simpa [extendedMonitoringCandidate] using h2
      have hl := (literalStatus_iff c).mp h1l
      have he : extendedMonitoringStatus c = .established := by
        rw [extendedMonitoringStatus_iff]
        refine ⟨?_, hl.2⟩
        rcases hl.1 with ht | hi
        · exact Or.inl (Or.inl ht)
        · exact Or.inl (Or.inr hi)
      exact absurd he h2e
    · have h1e : extendedMonitoringStatus c = .established := by
        simpa [extendedMonitoringCandidate] using h1
      have h2l : ¬ literalMonitoringStatus c = .established := by
        simpa [literalMonitoringCandidate] using h2
      have he := (extendedMonitoringStatus_iff c).mp h1e
      have hbiz := he.2
      have hnotT : c.provider.telecomOperator ≠ .established := by
        intro ht
        apply h2l
        rw [literalStatus_iff]
        exact ⟨Or.inl ht, hbiz⟩
      have hnotI : c.provider.internetServiceProvider ≠ .established := by
        intro hi
        apply h2l
        rw [literalStatus_iff]
        exact ⟨Or.inr hi, hbiz⟩
      rcases he.1 with h12 | ⟨hbn, hp⟩
      · rcases h12 with ht | hi
        · exact absurd ht hnotT
        · exact absurd hi hnotI
      · exact ⟨hbn, hp, hnotT, hnotI⟩
  · rintro ⟨hbankOrNon, hp, hnotT, hnotI⟩
    refine ⟨c, rfl, Or.inr ⟨?_, ?_⟩⟩
    · have he : extendedMonitoringStatus c = .established := by
        rw [extendedMonitoringStatus_iff]
        refine ⟨Or.inr ⟨?_, hp⟩, ?_⟩
        · rcases hbankOrNon with hb | hn
          · exact Or.inl hb
          · exact Or.inr hn
        · rw [listedBusiness_iff]
          exact Or.inr (Or.inr (Or.inr hp))
      simpa [extendedMonitoringCandidate] using he
    · have hl : ¬ literalMonitoringStatus c = .established := by
        intro h
        have hsub := ((literalStatus_iff c).mp h).1
        rcases hsub with ht | hi
        · exact hnotT ht
        · exact hnotI hi
      simpa [literalMonitoringCandidate] using hl

/-- 合成对照：银行专营主体从事支付结算业务时，严格文义候选认为第25条第2款义务不成立，
扩张候选认为成立；加入电信身份后两候选一致成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem monitoringCandidateExamples :
    let bankOnly : ProviderKind :=
      { telecomOperator := .negated, bankingInstitution := .established,
        nonBankPaymentInstitution := .negated, internetServiceProvider := .negated }
    let c : MonitoringCase := ⟨bankOnly, .negated, .negated, .negated, .established⟩
    literalMonitoringStatus c = .negated ∧
    extendedMonitoringStatus c = .established ∧
    literalMonitoringStatus
      ⟨{ bankOnly with telecomOperator := .established }, .negated, .negated,
        .negated, .established⟩ = .established ∧
    extendedMonitoringStatus
      ⟨{ bankOnly with telecomOperator := .established }, .negated, .negated,
        .negated, .established⟩ = .established ∧
    let neither : ProviderKind :=
      { bankOnly with bankingInstitution := .negated, nonBankPaymentInstitution := .negated }
    extendedMonitoringStatus ⟨neither, .negated, .negated, .negated, .established⟩ =
      .negated := by
  decide

end CnLaw.Semantics.AntiTelecomFraud.PaymentMonitoring
