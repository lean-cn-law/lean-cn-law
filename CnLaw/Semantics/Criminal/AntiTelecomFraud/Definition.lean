import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二条：电信网络诈骗的定义

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二条：

本法所称电信网络诈骗，是指以非法占有为目的，利用电信网络技术手段，通过远程、非接触等方式，诈骗公私财物的行为。

本模块核验第2条定义的四要件：以非法占有为目的 ∧ 利用电信网络技术手段 ∧ 通过远程、非接触等方式 ∧ 诈骗公私财物 → 第2条电信网络诈骗定义成立。
“非法占有为目的”“电信网络技术手段”“远程、非接触等方式”“诈骗公私财物”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Definition

open CnLaw CnLaw.Organization

@[legal_model] structure TelecomFraudDefinitionFacts where
  /-- 以非法占有为目的。 -/
  hasIllegalPossessionPurpose : FactStatus
  /-- 利用电信网络技术手段。 -/
  usesTelecomNetworkTechnicalMeans : FactStatus
  /-- 通过远程、非接触等方式。 -/
  throughRemoteOrNonContactMeans : FactStatus
  /-- 诈骗公私财物。 -/
  defraudsPublicOrPrivateProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2TelecomFraudDefinition :
    LegalModel (TelecomFraudDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 2 "1"
       "本法所称电信网络诈骗，是指以非法占有为目的，利用电信网络技术手段，通过远程、非接触等方式，诈骗公私财物的行为。"
     methods := [.literal]
     conclusion := "以非法占有为目的 ∧ 利用电信网络技术手段 ∧ 通过远程、非接触等方式 ∧ 诈骗公私财物的，第2条电信网络诈骗定义成立；四要件之一不成立的不成立。"
     scopeNote := "只核第2条定义的四个要件：“非法占有为目的”“电信网络技术手段”“远程、非接触等方式”“诈骗公私财物”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以非法占有为目的，是否利用电信网络技术手段，是否通过远程、非接触等方式，是否诈骗公私财物。"] },
   fun f =>
     (((f.hasIllegalPossessionPurpose.and f.usesTelecomNetworkTechnicalMeans).and
        f.throughRemoteOrNonContactMeans).and f.defraudsPublicOrPrivateProperty)⟩

theorem art2_telecom_fraud_definition_iff (f : TelecomFraudDefinitionFacts) :
    art2TelecomFraudDefinition.expected f = .established ↔
      (f.hasIllegalPossessionPurpose = .established ∧
        f.usesTelecomNetworkTechnicalMeans = .established ∧
        f.throughRemoteOrNonContactMeans = .established ∧
        f.defraudsPublicOrPrivateProperty = .established) := by
  unfold art2TelecomFraudDefinition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_telecom_fraud_definition_negated_iff (f : TelecomFraudDefinitionFacts) :
    art2TelecomFraudDefinition.expected f = .negated ↔
      (f.hasIllegalPossessionPurpose = .negated ∨
        f.usesTelecomNetworkTechnicalMeans = .negated ∨
        f.throughRemoteOrNonContactMeans = .negated ∨
        f.defraudsPublicOrPrivateProperty = .negated) := by
  unfold art2TelecomFraudDefinition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_telecom_fraud_definition_edges :
    art2TelecomFraudDefinition.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art2TelecomFraudDefinition.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art2TelecomFraudDefinition.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art2TelecomFraudDefinition.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art2TelecomFraudDefinition.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art2TelecomFraudDefinition.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2TelecomFraudDefinition.reading.source.provision.article.base,
        art2TelecomFraudDefinition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Definition
