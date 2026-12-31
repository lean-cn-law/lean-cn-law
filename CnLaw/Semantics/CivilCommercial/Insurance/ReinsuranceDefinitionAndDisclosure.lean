import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十八条：再保险的定义与书面告知义务

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十八条：

保险人将其承担的保险业务，以分保形式部分转移给其他保险人的，为再保险。

应再保险接受人的要求，再保险分出人应当将其自负责任及原保险的有关情况书面告知再保险接受人。

本模块分款核验第28条：
- 第1款：保险人将其承担的保险业务 ∧ 以分保形式部分转移给其他保险人 → 为再保险。
- 第2款：应再保险接受人的要求 ∧ 再保险分出人书面告知其自负责任及原保险有关情况 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 28, "1"⟩
  quotation := "保险人将其承担的保险业务，以分保形式部分转移给其他保险人的，为再保险。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 28, "2"⟩
  quotation := "应再保险接受人的要求，再保险分出人应当将其自负责任及原保险的有关情况书面告知再保险接受人。"

@[legal_model] structure ReinsuranceDefinitionFacts where
  /-- 保险人将其承担的保险业务。 -/
  insurerTransfersUnderwrittenBusiness : FactStatus
  /-- 以分保形式部分转移给其他保险人。 -/
  transfersPartiallyByReinsuranceToOtherInsurers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28ReinsuranceDefinition :
    LegalModel (ReinsuranceDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "保险人将其承担的保险业务 ∧ 以分保形式部分转移给其他保险人的，为再保险，第28条第1款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第28条第1款两要件：业务承担与分保形式部分转移的认定由外部事实或有权解释核定。"
     externalFacts := ["保险人是否将其承担的保险业务以分保形式部分转移给其他保险人。"] },
   fun f =>
     f.insurerTransfersUnderwrittenBusiness.and
       f.transfersPartiallyByReinsuranceToOtherInsurers⟩

theorem art28_reinsurance_definition_iff (f : ReinsuranceDefinitionFacts) :
    art28ReinsuranceDefinition.expected f = .established ↔
      (f.insurerTransfersUnderwrittenBusiness = .established ∧
        f.transfersPartiallyByReinsuranceToOtherInsurers = .established) := by
  unfold art28ReinsuranceDefinition
  simp only [FactStatus.and_eq_established_iff]

theorem art28_reinsurance_definition_negated_iff (f : ReinsuranceDefinitionFacts) :
    art28ReinsuranceDefinition.expected f = .negated ↔
      (f.insurerTransfersUnderwrittenBusiness = .negated ∨
        f.transfersPartiallyByReinsuranceToOtherInsurers = .negated) := by
  unfold art28ReinsuranceDefinition
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_reinsurance_definition_edges :
    art28ReinsuranceDefinition.expected ⟨.established, .established⟩ = .established ∧
    art28ReinsuranceDefinition.expected ⟨.negated, .established⟩ = .negated ∧
    art28ReinsuranceDefinition.expected ⟨.established, .negated⟩ = .negated ∧
    art28ReinsuranceDefinition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ReinsuranceDisclosureFacts where
  /-- 应再保险接受人的要求。 -/
  atReinsurerRequest : FactStatus
  /-- 再保险分出人将其自负责任及原保险的有关情况书面告知再保险接受人。 -/
  cedingInsurerDisclosesInWriting : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28ReinsuranceDisclosure :
    LegalModel (ReinsuranceDisclosureFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "应再保险接受人的要求 ∧ 再保险分出人书面告知其自负责任及原保险有关情况的，第28条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第28条第2款两要件：接受人要求及书面告知内容的认定由外部事实或有权解释核定。"
     externalFacts := ["再保险接受人是否提出要求，再保险分出人是否将其自负责任及原保险的有关情况书面告知再保险接受人。"] },
   fun f =>
     f.atReinsurerRequest.and f.cedingInsurerDisclosesInWriting⟩

theorem art28_reinsurance_disclosure_iff (f : ReinsuranceDisclosureFacts) :
    art28ReinsuranceDisclosure.expected f = .established ↔
      (f.atReinsurerRequest = .established ∧
        f.cedingInsurerDisclosesInWriting = .established) := by
  unfold art28ReinsuranceDisclosure
  simp only [FactStatus.and_eq_established_iff]

theorem art28_reinsurance_disclosure_negated_iff (f : ReinsuranceDisclosureFacts) :
    art28ReinsuranceDisclosure.expected f = .negated ↔
      (f.atReinsurerRequest = .negated ∨
        f.cedingInsurerDisclosesInWriting = .negated) := by
  unfold art28ReinsuranceDisclosure
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_reinsurance_disclosure_edges :
    art28ReinsuranceDisclosure.expected ⟨.established, .established⟩ = .established ∧
    art28ReinsuranceDisclosure.expected ⟨.negated, .established⟩ = .negated ∧
    art28ReinsuranceDisclosure.expected ⟨.established, .negated⟩ = .negated ∧
    art28ReinsuranceDisclosure.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28ReinsuranceDefinition.reading.source.provision.article.base,
        art28ReinsuranceDefinition.reading.source.provision.paragraph),
     (art28ReinsuranceDisclosure.reading.source.provision.article.base,
        art28ReinsuranceDisclosure.reading.source.provision.paragraph)] =
      [(28, "1"), (28, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure
