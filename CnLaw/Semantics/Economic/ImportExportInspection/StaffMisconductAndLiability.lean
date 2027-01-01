import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十六条：工作人员违法失职的行政处分与刑事责任

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第三十六条：

国家商检部门、商检机构的工作人员滥用职权，故意刁难的，徇私舞弊，伪造检验结果的，或者玩忽职守，延误检验出证的，依法给予行政处分；构成犯罪的，依法追究刑事责任。

本模块核验第36条：
- 三类违法失职行为之一：滥用职权故意刁难、徇私舞弊伪造检验结果、玩忽职守延误检验出证（任一项成立即成立）。
- 有前项行为的：依法给予行政处分（条件式）。
- 构成犯罪的：依法追究刑事责任（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability

open CnLaw CnLaw.Organization

@[legal_model] structure MisconductFacts where
  /-- 滥用职权，故意刁难。 -/
  abuseOfPowerOrIntentionalObstruction : FactStatus
  /-- 徇私舞弊，伪造检验结果。 -/
  fraudulentFalsificationOfInspectionResults : FactStatus
  /-- 玩忽职守，延误检验出证。 -/
  derelictionOrDelayOfInspectionCertification : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Misconduct :
    LegalModel (MisconductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 36 "1"
       "国家商检部门、商检机构的工作人员滥用职权，故意刁难的，徇私舞弊，伪造检验结果的，或者玩忽职守，延误检验出证的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "滥用职权故意刁难、徇私舞弊伪造检验结果、玩忽职守延误检验出证三类行为之一的，第36条违法失职行为要求成立；三类均不属于的不成立。"
     scopeNote := "只核第36条三类违法失职行为任一：滥用职权故意刁难、徇私舞弊伪造检验结果及玩忽职守延误检验出证的认定由外部事实或有权解释核定。"
     externalFacts := ["是否滥用职权，故意刁难", "是否徇私舞弊，伪造检验结果", "是否玩忽职守，延误检验出证"] },
   fun f =>
     (f.abuseOfPowerOrIntentionalObstruction.or
        f.fraudulentFalsificationOfInspectionResults).or
        f.derelictionOrDelayOfInspectionCertification⟩

theorem art36_misconduct_iff (f : MisconductFacts) :
    art36Misconduct.expected f = .established ↔
      (f.abuseOfPowerOrIntentionalObstruction = .established ∨
        f.fraudulentFalsificationOfInspectionResults = .established ∨
        f.derelictionOrDelayOfInspectionCertification = .established) := by
  unfold art36Misconduct
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art36_misconduct_negated_iff (f : MisconductFacts) :
    art36Misconduct.expected f = .negated ↔
      (f.abuseOfPowerOrIntentionalObstruction = .negated ∧
        f.fraudulentFalsificationOfInspectionResults = .negated ∧
        f.derelictionOrDelayOfInspectionCertification = .negated) := by
  unfold art36Misconduct
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art36_misconduct_edges :
    art36Misconduct.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art36Misconduct.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art36Misconduct.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art36Misconduct.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art36Misconduct.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure AdministrativeSanctionFacts where
  /-- 工作人员有第36条违法失职行为。 -/
  committedMisconduct : FactStatus
  /-- 依法给予行政处分。 -/
  givenAdministrativeSanctionAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36AdministrativeSanction :
    LegalModel (AdministrativeSanctionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 36 "1"
       "国家商检部门、商检机构的工作人员滥用职权，故意刁难的，徇私舞弊，伪造检验结果的，或者玩忽职守，延误检验出证的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "无第36条违法失职行为 ∨ 依法给予行政处分的，第36条行政处分要求成立；有违法失职行为而未给予行政处分的不成立。"
     scopeNote := "只核第36条行政处分条件式：违法失职行为及依法给予行政处分的认定由外部事实或有权解释核定。"
     externalFacts := ["工作人员是否有第36条违法失职行为", "是否依法给予行政处分"] },
   fun f =>
     f.committedMisconduct.not.or f.givenAdministrativeSanctionAccordingToLaw⟩

theorem art36_administrative_sanction_iff (f : AdministrativeSanctionFacts) :
    art36AdministrativeSanction.expected f = .established ↔
      (f.committedMisconduct = .negated ∨
        f.givenAdministrativeSanctionAccordingToLaw = .established) := by
  unfold art36AdministrativeSanction
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art36_administrative_sanction_negated_iff (f : AdministrativeSanctionFacts) :
    art36AdministrativeSanction.expected f = .negated ↔
      (f.committedMisconduct = .established ∧
        f.givenAdministrativeSanctionAccordingToLaw = .negated) := by
  unfold art36AdministrativeSanction
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art36_administrative_sanction_edges :
    art36AdministrativeSanction.expected ⟨.negated, .negated⟩ = .established ∧
    art36AdministrativeSanction.expected ⟨.established, .established⟩ = .established ∧
    art36AdministrativeSanction.expected ⟨.established, .negated⟩ = .negated ∧
    art36AdministrativeSanction.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  conductConstitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 36 "1"
       "国家商检部门、商检机构的工作人员滥用职权，故意刁难的，徇私舞弊，伪造检验结果的，或者玩忽职守，延误检验出证的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第36条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第36条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.conductConstitutesCrime.not.or f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art36_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art36CriminalLiability.expected f = .established ↔
      (f.conductConstitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art36CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art36_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art36CriminalLiability.expected f = .negated ↔
      (f.conductConstitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art36CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art36_criminal_liability_edges :
    art36CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art36CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art36CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art36CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36Misconduct.reading.source.provision.article.base,
        art36Misconduct.reading.source.provision.paragraph),
     (art36AdministrativeSanction.reading.source.provision.article.base,
        art36AdministrativeSanction.reading.source.provision.paragraph),
     (art36CriminalLiability.reading.source.provision.article.base,
        art36CriminalLiability.reading.source.provision.paragraph)] =
      [(36, "1"), (36, "1"), (36, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability
