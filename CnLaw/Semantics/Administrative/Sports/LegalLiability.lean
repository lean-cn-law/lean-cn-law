import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百一十九条：民事、治安与刑事责任

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十九条：

违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。

本模块分三个分支核验第119条：
- 民事责任：违反本法规定 ∧ 造成财产损失或者其他损害 ∧ 依法承担民事责任。
- 治安责任：构成违反治安管理行为 ∧ 由公安机关依法给予治安管理处罚。
- 刑事责任：构成犯罪 ∧ 依法追究刑事责任。
各分支条件后果的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.LegalLiability

open CnLaw CnLaw.Organization

@[legal_source] def fullText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 119, "1"⟩
  quotation := "违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure CivilLiabilityFacts where
  /-- 违反本法规定，造成财产损失或者其他损害。 -/
  violatesLawCausingPropertyLossOrOtherDamage : FactStatus
  /-- 依法承担民事责任。 -/
  bearsCivilLiabilityPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119CivilLiability :
    LegalModel (CivilLiabilityFacts → FactStatus) :=
  ⟨{ source := fullText, methods := [.literal]
     conclusion := "违反本法规定造成财产损失或其他损害 ∧ 依法承担民事责任的，第119条民事责任分支成立；两要件之一不成立的不成立。"
     scopeNote := "只核第119条民事责任分支：违反本法、损害与民事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反本法规定造成财产损失或其他损害，是否依法承担民事责任。"] },
   fun f =>
     f.violatesLawCausingPropertyLossOrOtherDamage.and
       f.bearsCivilLiabilityPerLaw⟩

theorem art119_civil_liability_iff (f : CivilLiabilityFacts) :
    art119CivilLiability.expected f = .established ↔
      (f.violatesLawCausingPropertyLossOrOtherDamage = .established ∧
        f.bearsCivilLiabilityPerLaw = .established) := by
  unfold art119CivilLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art119_civil_liability_negated_iff (f : CivilLiabilityFacts) :
    art119CivilLiability.expected f = .negated ↔
      (f.violatesLawCausingPropertyLossOrOtherDamage = .negated ∨
        f.bearsCivilLiabilityPerLaw = .negated) := by
  unfold art119CivilLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_civil_liability_edges :
    art119CivilLiability.expected ⟨.established, .established⟩ = .established ∧
    art119CivilLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art119CivilLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art119CivilLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure PublicSecurityLiabilityFacts where
  /-- 构成违反治安管理行为。 -/
  constitutesPublicSecurityViolation : FactStatus
  /-- 由公安机关依法给予治安管理处罚。 -/
  publicSecurityPenaltyByPublicSecurityOrg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119PublicSecurityLiability :
    LegalModel (PublicSecurityLiabilityFacts → FactStatus) :=
  ⟨{ source := fullText, methods := [.literal]
     conclusion := "构成违反治安管理行为 ∧ 由公安机关依法给予治安管理处罚的，第119条治安责任分支成立；两要件之一不成立的不成立。"
     scopeNote := "只核第119条治安责任分支：违反治安管理行为与治安管理处罚的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成违反治安管理行为，是否由公安机关依法给予治安管理处罚。"] },
   fun f =>
     f.constitutesPublicSecurityViolation.and
       f.publicSecurityPenaltyByPublicSecurityOrg⟩

theorem art119_public_security_liability_iff (f : PublicSecurityLiabilityFacts) :
    art119PublicSecurityLiability.expected f = .established ↔
      (f.constitutesPublicSecurityViolation = .established ∧
        f.publicSecurityPenaltyByPublicSecurityOrg = .established) := by
  unfold art119PublicSecurityLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art119_public_security_liability_negated_iff (f : PublicSecurityLiabilityFacts) :
    art119PublicSecurityLiability.expected f = .negated ↔
      (f.constitutesPublicSecurityViolation = .negated ∨
        f.publicSecurityPenaltyByPublicSecurityOrg = .negated) := by
  unfold art119PublicSecurityLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_public_security_liability_edges :
    art119PublicSecurityLiability.expected ⟨.established, .established⟩ = .established ∧
    art119PublicSecurityLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art119PublicSecurityLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art119PublicSecurityLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := fullText, methods := [.literal]
     conclusion := "构成犯罪 ∧ 依法追究刑事责任的，第119条刑事责任分支成立；两要件之一不成立的不成立。"
     scopeNote := "只核第119条刑事责任分支：构成犯罪与追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     f.constitutesCrime.and
       f.criminalLiabilityPursuedPerLaw⟩

theorem art119_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art119CriminalLiability.expected f = .established ↔
      (f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedPerLaw = .established) := by
  unfold art119CriminalLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art119_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art119CriminalLiability.expected f = .negated ↔
      (f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursuedPerLaw = .negated) := by
  unfold art119CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_criminal_liability_edges :
    art119CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art119CriminalLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art119CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art119CriminalLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art119CivilLiability.reading.source.provision.article.base,
        art119CivilLiability.reading.source.provision.paragraph),
     (art119PublicSecurityLiability.reading.source.provision.article.base,
        art119PublicSecurityLiability.reading.source.provision.paragraph),
     (art119CriminalLiability.reading.source.provision.article.base,
        art119CriminalLiability.reading.source.provision.paragraph)] =
      [(119, "1"), (119, "1"), (119, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.LegalLiability
