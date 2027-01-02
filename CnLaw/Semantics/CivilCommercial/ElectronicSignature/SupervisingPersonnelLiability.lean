import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十三条：监督管理部门工作人员不依法履职的行政处分与刑事责任

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三十三条：

依照本法负责电子认证服务业监督管理工作的部门的工作人员，不依法履行行政许可、监督管理职责的，依法给予行政处分；构成犯罪的，依法追究刑事责任。

本模块核验第33条：
- 不依法履行行政许可、监督管理职责 → 依法给予行政处分（条件式）。
- 构成犯罪 → 依法追究刑事责任（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability

open CnLaw CnLaw.Organization

@[legal_model] structure AdministrativeSanctionFacts where
  /-- 不依法履行行政许可、监督管理职责。 -/
  failsToPerformLicensingOrSupervisionDutiesAccordingToLaw : FactStatus
  /-- 依法给予行政处分。 -/
  givenAdministrativeSanctionAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33AdministrativeSanction :
    LegalModel (AdministrativeSanctionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 33 "1"
       "依照本法负责电子认证服务业监督管理工作的部门的工作人员，不依法履行行政许可、监督管理职责的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "已依法履行 ∨ 不依法履行行政许可、监督管理职责时依法给予行政处分的，第33条行政处分要求成立；不依法履职而未给予处分的不成立。"
     scopeNote := "只核第33条行政处分条件式：不依法履行行政许可监督管理职责及依法给予行政处分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否不依法履行行政许可、监督管理职责", "是否依法给予行政处分"] },
   fun f =>
     f.failsToPerformLicensingOrSupervisionDutiesAccordingToLaw.not.or
       f.givenAdministrativeSanctionAccordingToLaw⟩

theorem art33_administrative_sanction_iff (f : AdministrativeSanctionFacts) :
    art33AdministrativeSanction.expected f = .established ↔
      (f.failsToPerformLicensingOrSupervisionDutiesAccordingToLaw = .negated ∨
        f.givenAdministrativeSanctionAccordingToLaw = .established) := by
  unfold art33AdministrativeSanction
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art33_administrative_sanction_negated_iff (f : AdministrativeSanctionFacts) :
    art33AdministrativeSanction.expected f = .negated ↔
      (f.failsToPerformLicensingOrSupervisionDutiesAccordingToLaw = .established ∧
        f.givenAdministrativeSanctionAccordingToLaw = .negated) := by
  unfold art33AdministrativeSanction
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art33_administrative_sanction_edges :
    art33AdministrativeSanction.expected ⟨.negated, .negated⟩ = .established ∧
    art33AdministrativeSanction.expected ⟨.established, .established⟩ = .established ∧
    art33AdministrativeSanction.expected ⟨.established, .negated⟩ = .negated ∧
    art33AdministrativeSanction.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 33 "1"
       "依照本法负责电子认证服务业监督管理工作的部门的工作人员，不依法履行行政许可、监督管理职责的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第33条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第33条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.constitutesCrime.not.or f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art33_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art33CriminalLiability.expected f = .established ↔
      (f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art33CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art33_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art33CriminalLiability.expected f = .negated ↔
      (f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art33CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art33_criminal_liability_edges :
    art33CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art33CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art33CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art33CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33AdministrativeSanction.reading.source.provision.article.base,
        art33AdministrativeSanction.reading.source.provision.paragraph),
     (art33CriminalLiability.reading.source.provision.article.base,
        art33CriminalLiability.reading.source.provision.paragraph)] =
      [(33, "1"), (33, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability
