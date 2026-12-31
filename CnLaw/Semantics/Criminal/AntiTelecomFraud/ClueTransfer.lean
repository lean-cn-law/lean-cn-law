import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十六条：证据调取技术支持协助、涉诈线索移送与反馈机制

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十六条：

公安机关办理电信网络诈骗案件依法调取证据的，互联网服务提供者应当及时提供技术支持和协助。

互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测时，发现涉诈违法犯罪线索、风险信息的，应当依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。有关部门应当建立完善反馈机制，将相关情况及时告知移送单位。

本模块核验第26条的三组要件：
证据调取协助：公安机关办理电信网络诈骗案件依法调取证据 ∧ 互联网服务提供者及时提供技术支持和协助 → 第26条第一款要求成立；
线索移送：互联网服务提供者依法监测涉诈信息活动 ∧ 发现涉诈违法犯罪线索、风险信息 ∧ 依照国家有关规定根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门 → 第26条第二款第一句要求成立；
反馈机制：有关部门 ∧ 建立完善反馈机制 ∧ 将相关情况及时告知移送单位 → 第26条第二款第二句要求成立。
“依法调取证据”“技术支持和协助”“涉诈违法犯罪线索、风险信息”“涉诈风险类型、程度情况”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.ClueTransfer

open CnLaw CnLaw.Organization

/-! ## 一、第26条第一款：公安机关依法调取证据的技术支持协助 -/

@[legal_model] structure EvidenceAssistanceFacts where
  /-- 公安机关办理电信网络诈骗案件依法调取证据。 -/
  publicSecurityCollectsEvidenceAccordingToLaw : FactStatus
  /-- 互联网服务提供者及时提供技术支持和协助。 -/
  internetServiceProviderProvidesSupportAndAssistance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26EvidenceAssistance :
    LegalModel (EvidenceAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 26 "1"
       "公安机关办理电信网络诈骗案件依法调取证据的，互联网服务提供者应当及时提供技术支持和协助。"
     methods := [.literal]
     conclusion := "公安机关办理电信网络诈骗案件依法调取证据 ∧ 互联网服务提供者及时提供技术支持和协助的，第26条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第26条第一款证据调取协助的二要件：“依法调取证据”“及时提供技术支持和协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["公安机关是否办理电信网络诈骗案件依法调取证据，互联网服务提供者是否及时提供技术支持和协助。"] },
   fun f =>
     f.publicSecurityCollectsEvidenceAccordingToLaw.and
       f.internetServiceProviderProvidesSupportAndAssistance⟩

theorem art26_evidence_assistance_iff (f : EvidenceAssistanceFacts) :
    art26EvidenceAssistance.expected f = .established ↔
      (f.publicSecurityCollectsEvidenceAccordingToLaw = .established ∧
        f.internetServiceProviderProvidesSupportAndAssistance = .established) := by
  unfold art26EvidenceAssistance
  simp only [FactStatus.and_eq_established_iff]

theorem art26_evidence_assistance_negated_iff (f : EvidenceAssistanceFacts) :
    art26EvidenceAssistance.expected f = .negated ↔
      (f.publicSecurityCollectsEvidenceAccordingToLaw = .negated ∨
        f.internetServiceProviderProvidesSupportAndAssistance = .negated) := by
  unfold art26EvidenceAssistance
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_evidence_assistance_edges :
    art26EvidenceAssistance.expected ⟨.established, .established⟩ = .established ∧
    art26EvidenceAssistance.expected ⟨.negated, .established⟩ = .negated ∧
    art26EvidenceAssistance.expected ⟨.established, .negated⟩ = .negated ∧
    art26EvidenceAssistance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第26条第二款第一句：涉诈违法犯罪线索、风险信息移送 -/

@[legal_model] structure ClueTransferFacts where
  /-- 互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测。 -/
  monitorsFraudInformationAndActivities : FactStatus
  /-- 发现涉诈违法犯罪线索、风险信息。 -/
  discoversFraudCluesOrRiskInformation : FactStatus
  /-- 依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。 -/
  transfersToAuthoritiesAccordingToRisk : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26ClueTransfer :
    LegalModel (ClueTransferFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 26 "2"
       "互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测时，发现涉诈违法犯罪线索、风险信息的，应当依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。"
     methods := [.literal]
     conclusion := "互联网服务提供者依法监测涉诈信息活动 ∧ 发现涉诈违法犯罪线索、风险信息 ∧ 依照国家有关规定根据涉诈风险类型、程度情况移送的，第26条第二款第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第26条第二款第一句线索移送的三要件：“涉诈违法犯罪线索、风险信息”“涉诈风险类型、程度情况”“公安、金融、电信、网信等部门”的认定由外部事实或有权解释核定。"
     externalFacts := ["互联网服务提供者是否依照本法规定对有关涉诈信息、活动进行监测，是否发现涉诈违法犯罪线索、风险信息，是否依照国家有关规定根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。"] },
   fun f =>
     (f.monitorsFraudInformationAndActivities.and f.discoversFraudCluesOrRiskInformation).and
       f.transfersToAuthoritiesAccordingToRisk⟩

theorem art26_clue_transfer_iff (f : ClueTransferFacts) :
    art26ClueTransfer.expected f = .established ↔
      (f.monitorsFraudInformationAndActivities = .established ∧
        f.discoversFraudCluesOrRiskInformation = .established ∧
        f.transfersToAuthoritiesAccordingToRisk = .established) := by
  unfold art26ClueTransfer
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art26_clue_transfer_negated_iff (f : ClueTransferFacts) :
    art26ClueTransfer.expected f = .negated ↔
      (f.monitorsFraudInformationAndActivities = .negated ∨
        f.discoversFraudCluesOrRiskInformation = .negated ∨
        f.transfersToAuthoritiesAccordingToRisk = .negated) := by
  unfold art26ClueTransfer
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art26_clue_transfer_edges :
    art26ClueTransfer.expected ⟨.established, .established, .established⟩ = .established ∧
    art26ClueTransfer.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art26ClueTransfer.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art26ClueTransfer.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art26ClueTransfer.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第26条第二款第二句：反馈机制与及时告知 -/

@[legal_model] structure FeedbackMechanismFacts where
  /-- 有关部门。 -/
  isRelevantDepartment : FactStatus
  /-- 建立完善反馈机制。 -/
  establishesFeedbackMechanism : FactStatus
  /-- 将相关情况及时告知移送单位。 -/
  timelyInformsTransferringUnit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26FeedbackMechanism :
    LegalModel (FeedbackMechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 26 "2"
       "有关部门应当建立完善反馈机制，将相关情况及时告知移送单位。"
     methods := [.literal]
     conclusion := "有关部门 ∧ 建立完善反馈机制 ∧ 将相关情况及时告知移送单位的，第26条第二款第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第26条第二款第二句反馈机制的三要件：“反馈机制”“及时告知”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关部门，是否建立完善反馈机制，是否将相关情况及时告知移送单位。"] },
   fun f =>
     (f.isRelevantDepartment.and f.establishesFeedbackMechanism).and
       f.timelyInformsTransferringUnit⟩

theorem art26_feedback_mechanism_iff (f : FeedbackMechanismFacts) :
    art26FeedbackMechanism.expected f = .established ↔
      (f.isRelevantDepartment = .established ∧
        f.establishesFeedbackMechanism = .established ∧
        f.timelyInformsTransferringUnit = .established) := by
  unfold art26FeedbackMechanism
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art26_feedback_mechanism_negated_iff (f : FeedbackMechanismFacts) :
    art26FeedbackMechanism.expected f = .negated ↔
      (f.isRelevantDepartment = .negated ∨
        f.establishesFeedbackMechanism = .negated ∨
        f.timelyInformsTransferringUnit = .negated) := by
  unfold art26FeedbackMechanism
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art26_feedback_mechanism_edges :
    art26FeedbackMechanism.expected ⟨.established, .established, .established⟩ = .established ∧
    art26FeedbackMechanism.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art26FeedbackMechanism.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art26FeedbackMechanism.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art26FeedbackMechanism.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26EvidenceAssistance.reading.source.provision.article.base,
        art26EvidenceAssistance.reading.source.provision.paragraph),
      (art26ClueTransfer.reading.source.provision.article.base,
        art26ClueTransfer.reading.source.provision.paragraph),
      (art26FeedbackMechanism.reading.source.provision.article.base,
        art26FeedbackMechanism.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(26, "1"), (26, "2"), (26, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.ClueTransfer
