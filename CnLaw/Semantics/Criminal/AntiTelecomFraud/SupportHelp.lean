import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十五条：禁止为电信网络诈骗提供支持帮助与经营者监测处置义务

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十五条：

任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助：

（一）出售、提供个人信息；

（二）帮助他人通过虚拟货币交易等方式洗钱；

（三）其他为电信网络诈骗活动提供支持或者帮助的行为。

电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置：

（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；

（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；

（三）提供应用程序、网站等网络技术、产品的制作、维护服务；

（四）提供支付结算服务。

本模块核验第25条的四组要件：禁止支持帮助行为、第一款三类支持帮助范围、经营者合理注意与监测处置义务、第二款四类业务范围。
“出售、提供个人信息”“虚拟货币交易等方式洗钱”“合理注意义务”“网络资源服务”“网络推广服务”“网络技术、产品的制作、维护服务”“支付结算服务”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.SupportHelp

open CnLaw CnLaw.Organization

/-! ## 一、第25条第一款：禁止为他人诈骗提供支持或者帮助 -/

@[legal_model] structure ProhibitedSupportFacts where
  /-- 任何单位和个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 为他人实施电信网络诈骗活动提供支持或者帮助。 -/
  providesSupportOrHelp : FactStatus
  /-- 属于第25条第一款所列支持、帮助之一。 -/
  belongsToListedSupportCategories : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25ProhibitedSupport :
    LegalModel (ProhibitedSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 25 "1"
       "任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助："
     methods := [.literal]
     conclusion := "任何单位和个人 ∧ 为他人实施电信网络诈骗活动提供支持或者帮助 ∧ 属于所列支持帮助之一的，第25条第一款禁止要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第25条第一款禁止行为的三要件：“任何单位和个人”“为他人实施电信网络诈骗活动提供支持或者帮助”“下列支持或者帮助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否任何单位和个人，是否为他人实施电信网络诈骗活动提供支持或者帮助，是否属于第25条第一款所列支持帮助之一。"] },
   fun f =>
     (f.isUnitOrIndividual.and f.providesSupportOrHelp).and
       f.belongsToListedSupportCategories⟩

theorem art25_prohibited_support_iff (f : ProhibitedSupportFacts) :
    art25ProhibitedSupport.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        f.providesSupportOrHelp = .established ∧
        f.belongsToListedSupportCategories = .established) := by
  unfold art25ProhibitedSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_prohibited_support_negated_iff (f : ProhibitedSupportFacts) :
    art25ProhibitedSupport.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        f.providesSupportOrHelp = .negated ∨
        f.belongsToListedSupportCategories = .negated) := by
  unfold art25ProhibitedSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_prohibited_support_edges :
    art25ProhibitedSupport.expected ⟨.established, .established, .established⟩ = .established ∧
    art25ProhibitedSupport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art25ProhibitedSupport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art25ProhibitedSupport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art25ProhibitedSupport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第25条第一款：（一）至（三）支持帮助范围 -/

@[legal_model] structure SupportCategoriesFacts where
  /-- （一）出售、提供个人信息。 -/
  category1SellingOrProvidingPersonalInfo : FactStatus
  /-- （二）帮助他人通过虚拟货币交易等方式洗钱。 -/
  category2HelpingMoneyLaunderingThroughVirtualCurrencyEtc : FactStatus
  /-- （三）其他为电信网络诈骗活动提供支持或者帮助的行为。 -/
  category3OtherSupportOrHelpBehaviors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25SupportCategories :
    LegalModel (SupportCategoriesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 25 "1"
       "任何单位和个人不得为他人实施电信网络诈骗活动提供下列支持或者帮助："
     methods := [.literal]
     conclusion := "第25条第一款（一）至（三）任一成立的，属于所列支持、帮助；三类均不成立的不属于。"
     scopeNote := "只核第25条第一款（一）至（三）三类支持帮助的择一：各类认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第25条第一款（一）至（三）中任一类支持、帮助。"] },
   fun f =>
     (f.category1SellingOrProvidingPersonalInfo.or
        f.category2HelpingMoneyLaunderingThroughVirtualCurrencyEtc).or
       f.category3OtherSupportOrHelpBehaviors⟩

theorem art25_support_categories_iff (f : SupportCategoriesFacts) :
    art25SupportCategories.expected f = .established ↔
      (f.category1SellingOrProvidingPersonalInfo = .established ∨
        f.category2HelpingMoneyLaunderingThroughVirtualCurrencyEtc = .established ∨
        f.category3OtherSupportOrHelpBehaviors = .established) := by
  unfold art25SupportCategories
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art25_support_categories_negated_iff (f : SupportCategoriesFacts) :
    art25SupportCategories.expected f = .negated ↔
      (f.category1SellingOrProvidingPersonalInfo = .negated ∧
        f.category2HelpingMoneyLaunderingThroughVirtualCurrencyEtc = .negated ∧
        f.category3OtherSupportOrHelpBehaviors = .negated) := by
  unfold art25SupportCategories
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art25_support_categories_edges :
    art25SupportCategories.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art25SupportCategories.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art25SupportCategories.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art25SupportCategories.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art25SupportCategories.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第25条第二款：经营者合理注意与监测识别处置 -/

@[legal_model] structure ReasonableCareFacts where
  /-- 电信业务经营者、互联网服务提供者。 -/
  isTelecomOperatorOrInternetServiceProvider : FactStatus
  /-- 依照国家有关规定履行合理注意义务。 -/
  performsReasonableDutyOfCare : FactStatus
  /-- 对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置。 -/
  monitorsIdentifiesAndDisposes : FactStatus
  /-- 属于第25条第二款所列业务之一。 -/
  businessBelongsToCoveredCategories : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25ReasonableCare :
    LegalModel (ReasonableCareFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 25 "5"
       "电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置："
     methods := [.literal]
     conclusion := "电信业务经营者或互联网服务提供者 ∧ 依照国家有关规定履行合理注意义务 ∧ 对利用下列业务从事涉诈支持帮助活动进行监测识别处置 ∧ 业务属于所列类别的，第25条第二款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第25条第二款经营者义务的四要件：“合理注意义务”“监测识别和处置”“下列业务”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、互联网服务提供者，是否依照国家有关规定履行合理注意义务，是否对从事涉诈支持帮助活动进行监测识别和处置，业务是否属于第25条第二款所列类别。"] },
   fun f =>
     (((f.isTelecomOperatorOrInternetServiceProvider.and
        f.performsReasonableDutyOfCare).and
       f.monitorsIdentifiesAndDisposes).and
      f.businessBelongsToCoveredCategories)⟩

theorem art25_reasonable_care_iff (f : ReasonableCareFacts) :
    art25ReasonableCare.expected f = .established ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .established ∧
        f.performsReasonableDutyOfCare = .established ∧
        f.monitorsIdentifiesAndDisposes = .established ∧
        f.businessBelongsToCoveredCategories = .established) := by
  unfold art25ReasonableCare
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_reasonable_care_negated_iff (f : ReasonableCareFacts) :
    art25ReasonableCare.expected f = .negated ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .negated ∨
        f.performsReasonableDutyOfCare = .negated ∨
        f.monitorsIdentifiesAndDisposes = .negated ∨
        f.businessBelongsToCoveredCategories = .negated) := by
  unfold art25ReasonableCare
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_reasonable_care_edges :
    art25ReasonableCare.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art25ReasonableCare.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art25ReasonableCare.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art25ReasonableCare.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art25ReasonableCare.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art25ReasonableCare.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第25条第二款：（一）至（四）业务范围 -/

@[legal_model] structure CoveredBusinessFacts where
  /-- （一）互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务。 -/
  category1NetworkResourceServices : FactStatus
  /-- （二）信息发布或者搜索、广告推广、引流推广等网络推广服务。 -/
  category2NetworkPromotionServices : FactStatus
  /-- （三）应用程序、网站等网络技术、产品的制作、维护服务。 -/
  category3NetworkTechnologyProductServices : FactStatus
  /-- （四）支付结算服务。 -/
  category4PaymentSettlementServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25CoveredBusinessCategories :
    LegalModel (CoveredBusinessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 25 "5"
       "电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置："
     methods := [.literal]
     conclusion := "第25条第二款（一）至（四）任一成立的，属于所列业务；四类均不成立的不属于。"
     scopeNote := "只核第25条第二款（一）至（四）四类业务的择一：各类业务认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第25条第二款（一）至（四）中任一类业务。"] },
   fun f =>
     ((f.category1NetworkResourceServices.or
        f.category2NetworkPromotionServices).or
       f.category3NetworkTechnologyProductServices).or
      f.category4PaymentSettlementServices⟩

theorem art25_covered_business_categories_iff (f : CoveredBusinessFacts) :
    art25CoveredBusinessCategories.expected f = .established ↔
      (f.category1NetworkResourceServices = .established ∨
        f.category2NetworkPromotionServices = .established ∨
        f.category3NetworkTechnologyProductServices = .established ∨
        f.category4PaymentSettlementServices = .established) := by
  unfold art25CoveredBusinessCategories
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art25_covered_business_categories_negated_iff (f : CoveredBusinessFacts) :
    art25CoveredBusinessCategories.expected f = .negated ↔
      (f.category1NetworkResourceServices = .negated ∧
        f.category2NetworkPromotionServices = .negated ∧
        f.category3NetworkTechnologyProductServices = .negated ∧
        f.category4PaymentSettlementServices = .negated) := by
  unfold art25CoveredBusinessCategories
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art25_covered_business_categories_edges :
    art25CoveredBusinessCategories.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art25CoveredBusinessCategories.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art25CoveredBusinessCategories.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art25CoveredBusinessCategories.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art25CoveredBusinessCategories.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art25CoveredBusinessCategories.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25ProhibitedSupport.reading.source.provision.article.base,
        art25ProhibitedSupport.reading.source.provision.paragraph),
      (art25SupportCategories.reading.source.provision.article.base,
        art25SupportCategories.reading.source.provision.paragraph),
      (art25ReasonableCare.reading.source.provision.article.base,
        art25ReasonableCare.reading.source.provision.paragraph),
      (art25CoveredBusinessCategories.reading.source.provision.article.base,
        art25CoveredBusinessCategories.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1"), (25, "1"), (25, "5"), (25, "5")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.SupportHelp
