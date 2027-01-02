import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二条：电子签名与数据电文的定义

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二条：

本法所称电子签名，是指数据电文中以电子形式所含、所附用于识别签名人身份并表明签名人认可其中内容的数据。

本法所称数据电文，是指以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息。

本模块分款核验第2条：
- 第1款：数据电文中以电子形式所含所附 ∧ 用于识别签名人身份 ∧ 表明签名人认可其中内容 → 电子签名定义要求成立。
- 第2款：以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息 → 数据电文定义要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions

open CnLaw CnLaw.Organization

@[legal_model] structure ElectronicSignatureDefinitionFacts where
  /-- 数据电文中以电子形式所含、所附。 -/
  electronicFormDataContainedInOrAttachedToDataMessage : FactStatus
  /-- 用于识别签名人身份。 -/
  identifiesSignatoryIdentity : FactStatus
  /-- 表明签名人认可其中内容。 -/
  indicatesSignatoryRecognizesContent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ElectronicSignatureDefinition :
    LegalModel (ElectronicSignatureDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 2 "1"
       "本法所称电子签名，是指数据电文中以电子形式所含、所附用于识别签名人身份并表明签名人认可其中内容的数据。"
     methods := [.literal]
     conclusion := "数据电文中以电子形式所含所附 ∧ 用于识别签名人身份 ∧ 表明签名人认可其中内容的，第2条第1款电子签名定义要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第2条第1款三要件：电子形式所含所附、识别签名人身份及认可内容的认定由外部事实或有权解释核定。"
     externalFacts := ["数据电文中是否以电子形式所含、所附", "是否用于识别签名人身份", "是否表明签名人认可其中内容"] },
   fun f =>
     (f.electronicFormDataContainedInOrAttachedToDataMessage.and
        f.identifiesSignatoryIdentity).and
        f.indicatesSignatoryRecognizesContent⟩

theorem art2_electronic_signature_definition_iff (f : ElectronicSignatureDefinitionFacts) :
    art2ElectronicSignatureDefinition.expected f = .established ↔
      (f.electronicFormDataContainedInOrAttachedToDataMessage = .established ∧
        f.identifiesSignatoryIdentity = .established ∧
        f.indicatesSignatoryRecognizesContent = .established) := by
  unfold art2ElectronicSignatureDefinition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_electronic_signature_definition_negated_iff (f : ElectronicSignatureDefinitionFacts) :
    art2ElectronicSignatureDefinition.expected f = .negated ↔
      (f.electronicFormDataContainedInOrAttachedToDataMessage = .negated ∨
        f.identifiesSignatoryIdentity = .negated ∨
        f.indicatesSignatoryRecognizesContent = .negated) := by
  unfold art2ElectronicSignatureDefinition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_electronic_signature_definition_edges :
    art2ElectronicSignatureDefinition.expected ⟨.established, .established, .established⟩ = .established ∧
    art2ElectronicSignatureDefinition.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2ElectronicSignatureDefinition.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2ElectronicSignatureDefinition.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2ElectronicSignatureDefinition.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DataMessageDefinitionFacts where
  /-- 以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息。 -/
  dataMessageIsInformationGeneratedSentReceivedOrStoredByElectronicOpticalMagneticOrSimilarMeans : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2DataMessageDefinition :
    LegalModel (DataMessageDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 2 "2"
       "本法所称数据电文，是指以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息。"
     methods := [.literal]
     conclusion := "以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息的，第2条第2款数据电文定义要求成立；否则不成立。"
     scopeNote := "只核第2条第2款：电子光学磁或类似手段及生成发送接收储存信息的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息"] },
   fun f => f.dataMessageIsInformationGeneratedSentReceivedOrStoredByElectronicOpticalMagneticOrSimilarMeans⟩

theorem art2_data_message_definition_iff (f : DataMessageDefinitionFacts) :
    art2DataMessageDefinition.expected f = .established ↔
      f.dataMessageIsInformationGeneratedSentReceivedOrStoredByElectronicOpticalMagneticOrSimilarMeans = .established := by
  unfold art2DataMessageDefinition
  rfl

theorem art2_data_message_definition_negated_iff (f : DataMessageDefinitionFacts) :
    art2DataMessageDefinition.expected f = .negated ↔
      f.dataMessageIsInformationGeneratedSentReceivedOrStoredByElectronicOpticalMagneticOrSimilarMeans = .negated := by
  unfold art2DataMessageDefinition
  rfl

theorem art2_data_message_definition_edges :
    art2DataMessageDefinition.expected ⟨.established⟩ = .established ∧
    art2DataMessageDefinition.expected ⟨.negated⟩ = .negated ∧
    art2DataMessageDefinition.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2ElectronicSignatureDefinition.reading.source.provision.article.base,
        art2ElectronicSignatureDefinition.reading.source.provision.paragraph),
     (art2DataMessageDefinition.reading.source.provision.article.base,
        art2DataMessageDefinition.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions
