import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十九条：交易信息的完整准确传输与一致性

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十九条：

银行业金融机构、非银行支付机构应当按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息，保证交易信息的真实、完整和支付全流程中的一致性。

本模块核验第19条：银行业金融机构、非银行支付机构 ∧ 按照国家有关规定完整、准确传输商户名称、收付款客户名称及账号等交易信息 ∧ 保证交易信息的真实、完整和支付全流程中的一致性 → 第19条要求成立。
“国家有关规定”“商户名称、收付款客户名称及账号等交易信息”“支付全流程中的一致性”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.TransactionInfo

open CnLaw CnLaw.Organization

@[legal_model] structure TransactionInfoFacts where
  /-- 银行业金融机构、非银行支付机构。 -/
  isBankOrNonBankPaymentInstitution : FactStatus
  /-- 按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息。 -/
  transmitsTransactionInfoCompletelyAndAccurately : FactStatus
  /-- 保证交易信息的真实、完整和支付全流程中的一致性。 -/
  ensuresAuthenticityIntegrityAndConsistency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19TransactionInfo :
    LegalModel (TransactionInfoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 19 "1"
       "银行业金融机构、非银行支付机构应当按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息，保证交易信息的真实、完整和支付全流程中的一致性。"
     methods := [.literal]
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 按照国家有关规定完整、准确传输商户名称、收付款客户名称及账号等交易信息 ∧ 保证交易信息真实、完整和支付全流程一致性的，第19条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第19条交易信息传输的三要件：“国家有关规定”“商户名称、收付款客户名称及账号等交易信息”“支付全流程中的一致性”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否银行业金融机构、非银行支付机构，是否按照国家有关规定完整、准确传输交易信息，是否保证交易信息的真实、完整和支付全流程中的一致性。"] },
   fun f =>
     (f.isBankOrNonBankPaymentInstitution.and
        f.transmitsTransactionInfoCompletelyAndAccurately).and
       f.ensuresAuthenticityIntegrityAndConsistency⟩

theorem art19_transaction_info_iff (f : TransactionInfoFacts) :
    art19TransactionInfo.expected f = .established ↔
      (f.isBankOrNonBankPaymentInstitution = .established ∧
        f.transmitsTransactionInfoCompletelyAndAccurately = .established ∧
        f.ensuresAuthenticityIntegrityAndConsistency = .established) := by
  unfold art19TransactionInfo
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_transaction_info_negated_iff (f : TransactionInfoFacts) :
    art19TransactionInfo.expected f = .negated ↔
      (f.isBankOrNonBankPaymentInstitution = .negated ∨
        f.transmitsTransactionInfoCompletelyAndAccurately = .negated ∨
        f.ensuresAuthenticityIntegrityAndConsistency = .negated) := by
  unfold art19TransactionInfo
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_transaction_info_edges :
    art19TransactionInfo.expected ⟨.established, .established, .established⟩ = .established ∧
    art19TransactionInfo.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19TransactionInfo.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19TransactionInfo.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19TransactionInfo.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19TransactionInfo.reading.source.provision.article.base,
        art19TransactionInfo.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.TransactionInfo
