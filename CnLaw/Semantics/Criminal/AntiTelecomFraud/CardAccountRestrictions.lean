import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十一条：禁止非法买卖出租出借卡账户账号、信用记录限制措施与申诉救济

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十一条：

任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。

对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。

本模块核验第31条的三组要件：
禁止行为：任何单位和个人 ∧ （非法买卖、出租、出借卡账户账号等 ∨ 提供实名核验帮助 ∨ 假冒他人身份或者虚构代理关系开立卡账户账号等） → 第31条第一款禁止要求成立；
信用记录与限制措施：经设区的市级以上公安机关认定 ∧ 实施前款行为或者因诈骗及关联犯罪受过刑事处罚 ∧ 记入信用记录并采取限制措施 → 第31条第二款第一句要求成立；
异议申诉与救济：对认定和措施有异议 ∧ 提出申诉 ∧ 有关部门建立健全申诉渠道、信用修复和救济制度 → 第31条第二款第二句要求成立。
“电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等”“实名核验帮助”“假冒他人身份或者虚构代理关系”“设区的市级以上公安机关”“信用记录”“申诉渠道、信用修复和救济制度”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions

open CnLaw CnLaw.Organization

/-! ## 一、第31条第一款：禁止非法买卖出租出借卡账户账号等 -/

@[legal_model] structure ProhibitedCardAccountActsFacts where
  /-- 任何单位和个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等。 -/
  illegalTradingRentingLendingCardsOrAccounts : FactStatus
  /-- 提供实名核验帮助。 -/
  providesRealNameVerificationHelp : FactStatus
  /-- 假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。 -/
  impersonatesOrFabricatesAgency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31ProhibitedCardAccountActs :
    LegalModel (ProhibitedCardAccountActsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "1"
       "任何单位和个人不得非法买卖、出租、出借电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等，不得提供实名核验帮助；不得假冒他人身份或者虚构代理关系开立上述卡、账户、账号等。"
     methods := [.literal]
     conclusion := "任何单位和个人 ∧ （非法买卖出租出借卡账户账号等 ∨ 提供实名核验帮助 ∨ 假冒他人身份或者虚构代理关系开立）的，第31条第一款禁止要求成立；否则不成立。"
     scopeNote := "只核第31条第一款禁止行为的三类择一：“电话卡、物联网卡、电信线路、短信端口、银行账户、支付账户、互联网账号等”“实名核验帮助”“假冒他人身份或者虚构代理关系”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否任何单位和个人，是否非法买卖、出租、出借相关卡、线路、端口、账户、账号等，是否提供实名核验帮助，是否假冒他人身份或者虚构代理关系开立。"] },
   fun f =>
     f.isUnitOrIndividual.and
       ((f.illegalTradingRentingLendingCardsOrAccounts.or
         f.providesRealNameVerificationHelp).or f.impersonatesOrFabricatesAgency)⟩

theorem art31_prohibited_card_account_acts_iff (f : ProhibitedCardAccountActsFacts) :
    art31ProhibitedCardAccountActs.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        (f.illegalTradingRentingLendingCardsOrAccounts = .established ∨
          f.providesRealNameVerificationHelp = .established ∨
          f.impersonatesOrFabricatesAgency = .established)) := by
  unfold art31ProhibitedCardAccountActs
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art31_prohibited_card_account_acts_negated_iff (f : ProhibitedCardAccountActsFacts) :
    art31ProhibitedCardAccountActs.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        (f.illegalTradingRentingLendingCardsOrAccounts = .negated ∧
          f.providesRealNameVerificationHelp = .negated ∧
          f.impersonatesOrFabricatesAgency = .negated)) := by
  unfold art31ProhibitedCardAccountActs
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art31_prohibited_card_account_acts_edges :
    art31ProhibitedCardAccountActs.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art31ProhibitedCardAccountActs.expected ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art31ProhibitedCardAccountActs.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第31条第二款第一句：信用记录与功能限制等措施 -/

@[legal_model] structure CreditRecordMeasuresFacts where
  /-- 经设区的市级以上公安机关认定。 -/
  identifiedByPrefectureOrAbovePublicSecurity : FactStatus
  /-- 实施前款行为，或者因从事电信网络诈骗活动或者关联犯罪受过刑事处罚。 -/
  committedPara1ActOrPunishedForFraudRelatedCrime : FactStatus
  /-- 记入信用记录，采取限制卡账户账号等功能、停止非柜面业务、暂停新业务、限制入网等措施。 -/
  recordsCreditAndTakesRestrictiveMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31CreditRecordAndMeasures :
    LegalModel (CreditRecordMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对经设区的市级以上公安机关认定的实施前款行为的单位、个人和相关组织者，以及因从事电信网络诈骗活动或者关联犯罪受过刑事处罚的人员，可以按照国家有关规定记入信用记录，采取限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施。"
     methods := [.literal]
     conclusion := "经设区的市级以上公安机关认定 ∧ 实施前款行为或者因诈骗及关联犯罪受过刑事处罚 ∧ 记入信用记录并采取限制措施的，第31条第二款第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第31条第二款第一句信用记录措施的三要件：“设区的市级以上公安机关认定”“因从事电信网络诈骗活动或者关联犯罪受过刑事处罚”“限制其有关卡、账户、账号等功能和停止非柜面业务、暂停新业务、限制入网等措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否经设区的市级以上公安机关认定，是否实施前款行为或者因从事电信网络诈骗活动或者关联犯罪受过刑事处罚，是否按照国家有关规定记入信用记录并采取限制措施。"] },
   fun f =>
     (f.identifiedByPrefectureOrAbovePublicSecurity.and
        f.committedPara1ActOrPunishedForFraudRelatedCrime).and
       f.recordsCreditAndTakesRestrictiveMeasures⟩

theorem art31_credit_record_and_measures_iff (f : CreditRecordMeasuresFacts) :
    art31CreditRecordAndMeasures.expected f = .established ↔
      (f.identifiedByPrefectureOrAbovePublicSecurity = .established ∧
        f.committedPara1ActOrPunishedForFraudRelatedCrime = .established ∧
        f.recordsCreditAndTakesRestrictiveMeasures = .established) := by
  unfold art31CreditRecordAndMeasures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art31_credit_record_and_measures_negated_iff (f : CreditRecordMeasuresFacts) :
    art31CreditRecordAndMeasures.expected f = .negated ↔
      (f.identifiedByPrefectureOrAbovePublicSecurity = .negated ∨
        f.committedPara1ActOrPunishedForFraudRelatedCrime = .negated ∨
        f.recordsCreditAndTakesRestrictiveMeasures = .negated) := by
  unfold art31CreditRecordAndMeasures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art31_credit_record_and_measures_edges :
    art31CreditRecordAndMeasures.expected ⟨.established, .established, .established⟩ = .established ∧
    art31CreditRecordAndMeasures.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art31CreditRecordAndMeasures.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art31CreditRecordAndMeasures.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art31CreditRecordAndMeasures.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第31条第二款第二句：异议申诉、渠道、信用修复与救济 -/

@[legal_model] structure AppealAndRemediesFacts where
  /-- 对上述认定和措施有异议。 -/
  hasObjectionToIdentificationOrMeasures : FactStatus
  /-- 可以提出申诉。 -/
  mayFileAppeal : FactStatus
  /-- 有关部门建立健全申诉渠道、信用修复和救济制度。 -/
  departmentsEstablishChannelsCreditRepairAndRemedies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31AppealAndRemedies :
    LegalModel (AppealAndRemediesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 31 "2"
       "对上述认定和措施有异议的，可以提出申诉，有关部门应当建立健全申诉渠道、信用修复和救济制度。具体办法由国务院公安部门会同有关主管部门规定。"
     methods := [.literal]
     conclusion := "对认定和措施有异议 ∧ 提出申诉 ∧ 有关部门建立健全申诉渠道、信用修复和救济制度的，第31条第二款第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第31条第二款第二句申诉救济的三要件：“申诉渠道、信用修复和救济制度”的认定由外部事实或有权解释核定；具体办法由国务院公安部门会同有关主管部门规定。"
     externalFacts := ["是否对认定和措施有异议，是否提出申诉，是否有关部门建立健全申诉渠道、信用修复和救济制度。"] },
   fun f =>
     (f.hasObjectionToIdentificationOrMeasures.and f.mayFileAppeal).and
       f.departmentsEstablishChannelsCreditRepairAndRemedies⟩

theorem art31_appeal_and_remedies_iff (f : AppealAndRemediesFacts) :
    art31AppealAndRemedies.expected f = .established ↔
      (f.hasObjectionToIdentificationOrMeasures = .established ∧
        f.mayFileAppeal = .established ∧
        f.departmentsEstablishChannelsCreditRepairAndRemedies = .established) := by
  unfold art31AppealAndRemedies
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art31_appeal_and_remedies_negated_iff (f : AppealAndRemediesFacts) :
    art31AppealAndRemedies.expected f = .negated ↔
      (f.hasObjectionToIdentificationOrMeasures = .negated ∨
        f.mayFileAppeal = .negated ∨
        f.departmentsEstablishChannelsCreditRepairAndRemedies = .negated) := by
  unfold art31AppealAndRemedies
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art31_appeal_and_remedies_edges :
    art31AppealAndRemedies.expected ⟨.established, .established, .established⟩ = .established ∧
    art31AppealAndRemedies.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art31AppealAndRemedies.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art31AppealAndRemedies.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art31AppealAndRemedies.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31ProhibitedCardAccountActs.reading.source.provision.article.base,
        art31ProhibitedCardAccountActs.reading.source.provision.paragraph),
      (art31CreditRecordAndMeasures.reading.source.provision.article.base,
        art31CreditRecordAndMeasures.reading.source.provision.paragraph),
      (art31AppealAndRemedies.reading.source.provision.article.base,
        art31AppealAndRemedies.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(31, "1"), (31, "2"), (31, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.CardAccountRestrictions
