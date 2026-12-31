import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十九条：个人信息保护与涉诈信息重点保护、来源查证

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十九条：

个人信息处理者应当依照《中华人民共和国个人信息保护法》等法律规定，规范个人信息处理，加强个人信息保护，建立个人信息被用于电信网络诈骗的防范机制。

履行个人信息保护职责的部门、单位对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。公安机关办理电信网络诈骗案件，应当同时查证犯罪所利用的个人信息来源，依法追究相关人员和单位责任。

本模块核验第29条的三组要件：
个人信息处理者义务：个人信息处理者 ∧ 依照《中华人民共和国个人信息保护法》等法律规定规范个人信息处理 ∧ 加强个人信息保护 ∧ 建立防范机制 → 第29条第一款要求成立；
重点保护：履行个人信息保护职责的部门、单位 ∧ 对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护 → 第29条第二款第一句要求成立；
来源查证与追责：公安机关办理电信网络诈骗案件 ∧ 同时查证犯罪所利用的个人信息来源 ∧ 依法追究相关人员和单位责任 → 第29条第二款第二句要求成立。
“个人信息处理者”“《个人信息保护法》等法律规定”“物流信息、交易信息、贷款信息、医疗信息、婚介信息等”“防范机制”“个人信息来源”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PersonalInfo

open CnLaw CnLaw.Organization

/-! ## 一、第29条第一款：个人信息处理者规范处理与防范机制 -/

@[legal_model] structure ProcessorObligationsFacts where
  /-- 个人信息处理者。 -/
  isPersonalInfoProcessor : FactStatus
  /-- 依照《中华人民共和国个人信息保护法》等法律规定规范个人信息处理。 -/
  standardizesProcessingAccordingToLaw : FactStatus
  /-- 加强个人信息保护。 -/
  strengthensPersonalInfoProtection : FactStatus
  /-- 建立个人信息被用于电信网络诈骗的防范机制。 -/
  establishesPreventionMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29ProcessorObligations :
    LegalModel (ProcessorObligationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 29 "1"
       "个人信息处理者应当依照《中华人民共和国个人信息保护法》等法律规定，规范个人信息处理，加强个人信息保护，建立个人信息被用于电信网络诈骗的防范机制。"
     methods := [.literal]
     conclusion := "个人信息处理者 ∧ 依照《个人信息保护法》等法律规定规范个人信息处理 ∧ 加强个人信息保护 ∧ 建立防范机制的，第29条第一款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第29条第一款个人信息处理者义务的四要件：“个人信息处理者”“《个人信息保护法》等法律规定”“防范机制”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否个人信息处理者，是否依照《中华人民共和国个人信息保护法》等法律规定规范个人信息处理，是否加强个人信息保护，是否建立个人信息被用于电信网络诈骗的防范机制。"] },
   fun f =>
     ((f.isPersonalInfoProcessor.and f.standardizesProcessingAccordingToLaw).and
        f.strengthensPersonalInfoProtection).and
     f.establishesPreventionMechanism⟩

theorem art29_processor_obligations_iff (f : ProcessorObligationsFacts) :
    art29ProcessorObligations.expected f = .established ↔
      (f.isPersonalInfoProcessor = .established ∧
        f.standardizesProcessingAccordingToLaw = .established ∧
        f.strengthensPersonalInfoProtection = .established ∧
        f.establishesPreventionMechanism = .established) := by
  unfold art29ProcessorObligations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_processor_obligations_negated_iff (f : ProcessorObligationsFacts) :
    art29ProcessorObligations.expected f = .negated ↔
      (f.isPersonalInfoProcessor = .negated ∨
        f.standardizesProcessingAccordingToLaw = .negated ∨
        f.strengthensPersonalInfoProtection = .negated ∨
        f.establishesPreventionMechanism = .negated) := by
  unfold art29ProcessorObligations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_processor_obligations_edges :
    art29ProcessorObligations.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art29ProcessorObligations.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art29ProcessorObligations.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art29ProcessorObligations.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art29ProcessorObligations.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art29ProcessorObligations.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第29条第二款第一句：重点保护的个人信息范围 -/

@[legal_model] structure KeyProtectionFacts where
  /-- 履行个人信息保护职责的部门、单位。 -/
  isPersonalInfoProtectionAuthority : FactStatus
  /-- 对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。 -/
  implementsKeyProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29KeyProtection :
    LegalModel (KeyProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 29 "2"
       "履行个人信息保护职责的部门、单位对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。"
     methods := [.literal]
     conclusion := "履行个人信息保护职责的部门、单位 ∧ 对可能被电信网络诈骗利用的个人信息实施重点保护的，第29条第二款第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第29条第二款第一句重点保护的二要件：“履行个人信息保护职责的部门、单位”“物流信息、交易信息、贷款信息、医疗信息、婚介信息等”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否履行个人信息保护职责的部门、单位，是否对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。"] },
   fun f => f.isPersonalInfoProtectionAuthority.and f.implementsKeyProtection⟩

theorem art29_key_protection_iff (f : KeyProtectionFacts) :
    art29KeyProtection.expected f = .established ↔
      (f.isPersonalInfoProtectionAuthority = .established ∧
        f.implementsKeyProtection = .established) := by
  unfold art29KeyProtection
  simp only [FactStatus.and_eq_established_iff]

theorem art29_key_protection_negated_iff (f : KeyProtectionFacts) :
    art29KeyProtection.expected f = .negated ↔
      (f.isPersonalInfoProtectionAuthority = .negated ∨
        f.implementsKeyProtection = .negated) := by
  unfold art29KeyProtection
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_key_protection_edges :
    art29KeyProtection.expected ⟨.established, .established⟩ = .established ∧
    art29KeyProtection.expected ⟨.negated, .established⟩ = .negated ∧
    art29KeyProtection.expected ⟨.established, .negated⟩ = .negated ∧
    art29KeyProtection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第29条第二款第二句：查证个人信息来源与追责 -/

@[legal_model] structure SourceVerificationFacts where
  /-- 公安机关办理电信网络诈骗案件。 -/
  publicSecurityHandlesFraudCase : FactStatus
  /-- 应当同时查证犯罪所利用的个人信息来源。 -/
  concurrentlyVerifiesPersonalInfoSource : FactStatus
  /-- 依法追究相关人员和单位责任。 -/
  pursuesResponsibilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29SourceVerification :
    LegalModel (SourceVerificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 29 "2"
       "公安机关办理电信网络诈骗案件，应当同时查证犯罪所利用的个人信息来源，依法追究相关人员和单位责任。"
     methods := [.literal]
     conclusion := "公安机关办理电信网络诈骗案件 ∧ 同时查证犯罪所利用的个人信息来源 ∧ 依法追究相关人员和单位责任的，第29条第二款第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第29条第二款第二句来源查证的三个要件：“犯罪所利用的个人信息来源”“依法追究相关人员和单位责任”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公安机关办理电信网络诈骗案件，是否同时查证犯罪所利用的个人信息来源，是否依法追究相关人员和单位责任。"] },
   fun f =>
     (f.publicSecurityHandlesFraudCase.and f.concurrentlyVerifiesPersonalInfoSource).and
       f.pursuesResponsibilityAccordingToLaw⟩

theorem art29_source_verification_iff (f : SourceVerificationFacts) :
    art29SourceVerification.expected f = .established ↔
      (f.publicSecurityHandlesFraudCase = .established ∧
        f.concurrentlyVerifiesPersonalInfoSource = .established ∧
        f.pursuesResponsibilityAccordingToLaw = .established) := by
  unfold art29SourceVerification
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_source_verification_negated_iff (f : SourceVerificationFacts) :
    art29SourceVerification.expected f = .negated ↔
      (f.publicSecurityHandlesFraudCase = .negated ∨
        f.concurrentlyVerifiesPersonalInfoSource = .negated ∨
        f.pursuesResponsibilityAccordingToLaw = .negated) := by
  unfold art29SourceVerification
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_source_verification_edges :
    art29SourceVerification.expected ⟨.established, .established, .established⟩ = .established ∧
    art29SourceVerification.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art29SourceVerification.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art29SourceVerification.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29SourceVerification.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29ProcessorObligations.reading.source.provision.article.base,
        art29ProcessorObligations.reading.source.provision.paragraph),
      (art29KeyProtection.reading.source.provision.article.base,
        art29KeyProtection.reading.source.provision.paragraph),
      (art29SourceVerification.reading.source.provision.article.base,
        art29SourceVerification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(29, "1"), (29, "2"), (29, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PersonalInfo
