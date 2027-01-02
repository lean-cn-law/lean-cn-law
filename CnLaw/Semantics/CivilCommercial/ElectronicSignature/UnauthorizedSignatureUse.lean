import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十二条：伪造、冒用、盗用他人电子签名的刑事责任与民事责任

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三十二条：

伪造、冒用、盗用他人的电子签名，构成犯罪的，依法追究刑事责任；给他人造成损失的，依法承担民事责任。

本模块核验第32条：
- 伪造、冒用、盗用他人电子签名三类行为之一。
- 构成犯罪 → 依法追究刑事责任（条件式）。
- 给他人造成损失 → 依法承担民事责任（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse

open CnLaw CnLaw.Organization

@[legal_model] structure UnauthorizedUseFacts where
  /-- 伪造他人的电子签名。 -/
  forgesOthersElectronicSignature : FactStatus
  /-- 冒用他人的电子签名。 -/
  impersonatesOthersElectronicSignature : FactStatus
  /-- 盗用他人的电子签名。 -/
  misappropriatesOthersElectronicSignature : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32UnauthorizedUse :
    LegalModel (UnauthorizedUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 32 "1"
       "伪造、冒用、盗用他人的电子签名，构成犯罪的，依法追究刑事责任；给他人造成损失的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "伪造、冒用、盗用他人电子签名三类之一的，第32条违法行为要求成立；三类均不属于的不成立。"
     scopeNote := "只核第32条三类行为任一：伪造、冒用、盗用他人电子签名的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造他人的电子签名", "是否冒用他人的电子签名", "是否盗用他人的电子签名"] },
   fun f =>
     (f.forgesOthersElectronicSignature.or
        f.impersonatesOthersElectronicSignature).or
        f.misappropriatesOthersElectronicSignature⟩

theorem art32_unauthorized_use_iff (f : UnauthorizedUseFacts) :
    art32UnauthorizedUse.expected f = .established ↔
      (f.forgesOthersElectronicSignature = .established ∨
        f.impersonatesOthersElectronicSignature = .established ∨
        f.misappropriatesOthersElectronicSignature = .established) := by
  unfold art32UnauthorizedUse
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art32_unauthorized_use_negated_iff (f : UnauthorizedUseFacts) :
    art32UnauthorizedUse.expected f = .negated ↔
      (f.forgesOthersElectronicSignature = .negated ∧
        f.impersonatesOthersElectronicSignature = .negated ∧
        f.misappropriatesOthersElectronicSignature = .negated) := by
  unfold art32UnauthorizedUse
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art32_unauthorized_use_edges :
    art32UnauthorizedUse.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art32UnauthorizedUse.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art32UnauthorizedUse.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art32UnauthorizedUse.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art32UnauthorizedUse.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 伪造、冒用、盗用他人电子签名构成犯罪。 -/
  unauthorizedUseConstitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 32 "1"
       "伪造、冒用、盗用他人的电子签名，构成犯罪的，依法追究刑事责任；给他人造成损失的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第32条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第32条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["伪造、冒用、盗用他人电子签名是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.unauthorizedUseConstitutesCrime.not.or
       f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art32_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art32CriminalLiability.expected f = .established ↔
      (f.unauthorizedUseConstitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art32CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art32_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art32CriminalLiability.expected f = .negated ↔
      (f.unauthorizedUseConstitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art32CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art32_criminal_liability_edges :
    art32CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art32CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art32CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art32CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CivilLiabilityFacts where
  /-- 伪造、冒用、盗用他人电子签名给他人造成损失。 -/
  unauthorizedUseCausesLossToOthers : FactStatus
  /-- 依法承担民事责任。 -/
  bearsCivilLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32CivilLiability :
    LegalModel (CivilLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 32 "1"
       "伪造、冒用、盗用他人的电子签名，构成犯罪的，依法追究刑事责任；给他人造成损失的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "未给他人造成损失 ∨ 依法承担民事责任的，第32条民事责任要求成立；给他人造成损失而未依法承担民事责任的不成立。"
     scopeNote := "只核第32条民事责任条件式：给他人造成损失及依法承担民事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["伪造、冒用、盗用他人电子签名是否给他人造成损失", "是否依法承担民事责任"] },
   fun f =>
     f.unauthorizedUseCausesLossToOthers.not.or f.bearsCivilLiabilityAccordingToLaw⟩

theorem art32_civil_liability_iff (f : CivilLiabilityFacts) :
    art32CivilLiability.expected f = .established ↔
      (f.unauthorizedUseCausesLossToOthers = .negated ∨
        f.bearsCivilLiabilityAccordingToLaw = .established) := by
  unfold art32CivilLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art32_civil_liability_negated_iff (f : CivilLiabilityFacts) :
    art32CivilLiability.expected f = .negated ↔
      (f.unauthorizedUseCausesLossToOthers = .established ∧
        f.bearsCivilLiabilityAccordingToLaw = .negated) := by
  unfold art32CivilLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art32_civil_liability_edges :
    art32CivilLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art32CivilLiability.expected ⟨.established, .established⟩ = .established ∧
    art32CivilLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art32CivilLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32UnauthorizedUse.reading.source.provision.article.base,
        art32UnauthorizedUse.reading.source.provision.paragraph),
     (art32CriminalLiability.reading.source.provision.article.base,
        art32CriminalLiability.reading.source.provision.paragraph),
     (art32CivilLiability.reading.source.provision.article.base,
        art32CivilLiability.reading.source.provision.paragraph)] =
      [(32, "1"), (32, "1"), (32, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse
