import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三条：约定使用电子签名的法律效力与不适用文书

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三条：

民事活动中的合同或者其他文件、单证等文书，当事人可以约定使用或者不使用电子签名、数据电文。

当事人约定使用电子签名、数据电文的文书，不得仅因为其采用电子签名、数据电文的形式而否定其法律效力。

前款规定不适用下列文书：

（一）涉及婚姻、收养、继承等人身关系的；

（二）涉及停止供水、供热、供气等公用事业服务的；

（三）法律、行政法规规定的不适用电子文书的其他情形。

本模块分款核验第3条：
- 第1款：当事人可以约定使用或者不使用电子签名、数据电文 → 第1款要求成立。
- 第2款：当事人约定使用电子签名数据电文的文书 → 不得仅因形式否定法律效力（条件式）。
- 第3款：属于第(一)至(三)项文书之一的，前款规定不适用（三项任一成立）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions

open CnLaw CnLaw.Organization

@[legal_model] structure AgreementToUseFacts where
  /-- 民事活动中的合同或者其他文件、单证等文书，当事人可以约定使用或者不使用电子签名、数据电文。 -/
  partiesMayAgreeToUseOrNotUseElectronicSignatureOrDataMessage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3AgreementToUse :
    LegalModel (AgreementToUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 3 "1"
       "民事活动中的合同或者其他文件、单证等文书，当事人可以约定使用或者不使用电子签名、数据电文。", methods := [.literal]
     conclusion := "当事人可以约定使用或者不使用电子签名、数据电文的，第3条第1款要求成立；否则不成立。"
     scopeNote := "只核第3条第1款：民事活动文书范围及约定使用或不使用电子签名数据电文的认定由外部事实或有权解释核定。"
     externalFacts := ["民事活动中的合同或者其他文件、单证等文书，当事人是否可以约定使用或者不使用电子签名、数据电文"] },
   fun f => f.partiesMayAgreeToUseOrNotUseElectronicSignatureOrDataMessage⟩

theorem art3_agreement_to_use_iff (f : AgreementToUseFacts) :
    art3AgreementToUse.expected f = .established ↔
      f.partiesMayAgreeToUseOrNotUseElectronicSignatureOrDataMessage = .established := by
  unfold art3AgreementToUse
  rfl

theorem art3_agreement_to_use_negated_iff (f : AgreementToUseFacts) :
    art3AgreementToUse.expected f = .negated ↔
      f.partiesMayAgreeToUseOrNotUseElectronicSignatureOrDataMessage = .negated := by
  unfold art3AgreementToUse
  rfl

theorem art3_agreement_to_use_edges :
    art3AgreementToUse.expected ⟨.established⟩ = .established ∧
    art3AgreementToUse.expected ⟨.negated⟩ = .negated ∧
    art3AgreementToUse.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure EffectNotDeniedFacts where
  /-- 当事人约定使用电子签名、数据电文的文书。 -/
  documentAgreedToUseElectronicSignatureOrDataMessage : FactStatus
  /-- 不因采用电子签名、数据电文形式而仅因此否定其法律效力。 -/
  legalEffectNotDeniedSolelyForElectronicForm : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3EffectNotDenied :
    LegalModel (EffectNotDeniedFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 3 "2"
       "当事人约定使用电子签名、数据电文的文书，不得仅因为其采用电子签名、数据电文的形式而否定其法律效力。", methods := [.literal]
     conclusion := "未约定使用电子签名数据电文 ∨ 不因电子形式而仅因此否定法律效力的，第3条第2款要求成立；约定使用而仅因形式否定法律效力的不成立。"
     scopeNote := "只核第3条第2款条件式：约定使用电子签名数据电文及是否仅因形式否定法律效力的认定由外部事实或有权解释核定。"
     externalFacts := ["当事人是否约定使用电子签名、数据电文", "是否仅因为采用电子签名、数据电文形式而否定其法律效力"] },
   fun f =>
     f.documentAgreedToUseElectronicSignatureOrDataMessage.not.or
       f.legalEffectNotDeniedSolelyForElectronicForm⟩

theorem art3_effect_not_denied_iff (f : EffectNotDeniedFacts) :
    art3EffectNotDenied.expected f = .established ↔
      (f.documentAgreedToUseElectronicSignatureOrDataMessage = .negated ∨
        f.legalEffectNotDeniedSolelyForElectronicForm = .established) := by
  unfold art3EffectNotDenied
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art3_effect_not_denied_negated_iff (f : EffectNotDeniedFacts) :
    art3EffectNotDenied.expected f = .negated ↔
      (f.documentAgreedToUseElectronicSignatureOrDataMessage = .established ∧
        f.legalEffectNotDeniedSolelyForElectronicForm = .negated) := by
  unfold art3EffectNotDenied
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art3_effect_not_denied_edges :
    art3EffectNotDenied.expected ⟨.negated, .negated⟩ = .established ∧
    art3EffectNotDenied.expected ⟨.established, .established⟩ = .established ∧
    art3EffectNotDenied.expected ⟨.established, .negated⟩ = .negated ∧
    art3EffectNotDenied.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure ExclusionFacts where
  /-- 涉及婚姻、收养、继承等人身关系。 -/
  involvesPersonalRelationsSuchAsMarriageAdoptionInheritance : FactStatus
  /-- 涉及停止供水、供热、供气等公用事业服务。 -/
  involvesSuspensionOfUtilityServicesSuchAsWaterHeatingGas : FactStatus
  /-- 法律、行政法规规定的不适用电子文书的其他情形。 -/
  otherCircumstancesNotApplicablePerLawsOrAdministrativeRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Exclusions :
    LegalModel (ExclusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 3 "3"
       "前款规定不适用下列文书：\n（一）涉及婚姻、收养、继承等人身关系的；\n（二）涉及停止供水、供热、供气等公用事业服务的；\n（三）法律、行政法规规定的不适用电子文书的其他情形。", methods := [.literal]
     conclusion := "属于涉及人身关系、停止公用事业服务或法律行政法规规定的其他不适用电子文书情形之一的，第3条第3款前款不适用要求成立；三项均不属于的不成立。"
     scopeNote := "只核第3条第3款三项排除情形：人身关系、公用事业服务停止及其他法定不适用情形的认定由外部事实或有权解释核定。"
     externalFacts := ["文书是否涉及婚姻、收养、继承等人身关系", "是否涉及停止供水、供热、供气等公用事业服务", "是否属于法律、行政法规规定的不适用电子文书的其他情形"] },
   fun f =>
     (f.involvesPersonalRelationsSuchAsMarriageAdoptionInheritance.or
        f.involvesSuspensionOfUtilityServicesSuchAsWaterHeatingGas).or
        f.otherCircumstancesNotApplicablePerLawsOrAdministrativeRegulations⟩

theorem art3_exclusions_iff (f : ExclusionFacts) :
    art3Exclusions.expected f = .established ↔
      (f.involvesPersonalRelationsSuchAsMarriageAdoptionInheritance = .established ∨
        f.involvesSuspensionOfUtilityServicesSuchAsWaterHeatingGas = .established ∨
        f.otherCircumstancesNotApplicablePerLawsOrAdministrativeRegulations = .established) := by
  unfold art3Exclusions
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art3_exclusions_negated_iff (f : ExclusionFacts) :
    art3Exclusions.expected f = .negated ↔
      (f.involvesPersonalRelationsSuchAsMarriageAdoptionInheritance = .negated ∧
        f.involvesSuspensionOfUtilityServicesSuchAsWaterHeatingGas = .negated ∧
        f.otherCircumstancesNotApplicablePerLawsOrAdministrativeRegulations = .negated) := by
  unfold art3Exclusions
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art3_exclusions_edges :
    art3Exclusions.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art3Exclusions.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art3Exclusions.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art3Exclusions.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art3Exclusions.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3AgreementToUse.reading.source.provision.article.base,
        art3AgreementToUse.reading.source.provision.paragraph),
     (art3EffectNotDenied.reading.source.provision.article.base,
        art3EffectNotDenied.reading.source.provision.paragraph),
     (art3Exclusions.reading.source.provision.article.base,
        art3Exclusions.reading.source.provision.paragraph)] =
      [(3, "1"), (3, "2"), (3, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions
