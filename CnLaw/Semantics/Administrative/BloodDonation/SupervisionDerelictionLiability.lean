import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第二十三条：卫生行政部门及其工作人员玩忽职守的责任

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第二十三条：

卫生行政部门及其工作人员在献血、用血的监督管理工作中，玩忽职守，造成严重后果，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。

本模块分句核验第23条：
- 刑事责任：卫生行政部门及其工作人员 ∧ 在献血用血监督管理工作中玩忽职守 ∧ 造成严重后果 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 刑事责任要求成立。
- 行政处分：卫生行政部门及其工作人员 ∧ 在献血用血监督管理工作中玩忽职守 ∧ 造成严重后果 ∧ 尚不构成犯罪 ∧ 依法给予行政处分 → 行政处分要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability

open CnLaw CnLaw.Organization

@[legal_model] structure DerelictionCriminalFacts where
  /-- 卫生行政部门及其工作人员。 -/
  healthDepartmentOrStaff : FactStatus
  /-- 在献血、用血的监督管理工作中玩忽职守。 -/
  derelictionInSupervisionOfBloodDonationAndUse : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursued : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23DerelictionCriminal :
    LegalModel (DerelictionCriminalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 23 "1"
       "卫生行政部门及其工作人员在献血、用血的监督管理工作中，玩忽职守，造成严重后果，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "卫生行政部门及其工作人员 ∧ 在献血用血监督管理工作中玩忽职守 ∧ 造成严重后果 ∧ 构成犯罪 ∧ 依法追究刑事责任的，第23条刑事责任要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第23条刑事责任五要件：主体、玩忽职守、严重后果、构成犯罪与追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为卫生行政部门及其工作人员，是否在献血、用血的监督管理工作中玩忽职守，是否造成严重后果，是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     ((((f.healthDepartmentOrStaff.and
        f.derelictionInSupervisionOfBloodDonationAndUse).and
        f.causesSeriousConsequences).and
        f.constitutesCrime).and
        f.criminalLiabilityPursued)⟩

theorem art23_dereliction_criminal_iff (f : DerelictionCriminalFacts) :
    art23DerelictionCriminal.expected f = .established ↔
      (f.healthDepartmentOrStaff = .established ∧
        f.derelictionInSupervisionOfBloodDonationAndUse = .established ∧
        f.causesSeriousConsequences = .established ∧
        f.constitutesCrime = .established ∧
        f.criminalLiabilityPursued = .established) := by
  unfold art23DerelictionCriminal
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_dereliction_criminal_negated_iff (f : DerelictionCriminalFacts) :
    art23DerelictionCriminal.expected f = .negated ↔
      (f.healthDepartmentOrStaff = .negated ∨
        f.derelictionInSupervisionOfBloodDonationAndUse = .negated ∨
        f.causesSeriousConsequences = .negated ∨
        f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursued = .negated) := by
  unfold art23DerelictionCriminal
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_dereliction_criminal_edges :
    art23DerelictionCriminal.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art23DerelictionCriminal.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art23DerelictionCriminal.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art23DerelictionCriminal.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art23DerelictionCriminal.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art23DerelictionCriminal.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DerelictionAdministrativeFacts where
  /-- 卫生行政部门及其工作人员。 -/
  healthDepartmentOrStaff : FactStatus
  /-- 在献血、用血的监督管理工作中玩忽职守。 -/
  derelictionInSupervisionOfBloodDonationAndUse : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  /-- 尚不构成犯罪。 -/
  doesNotConstituteCrime : FactStatus
  /-- 依法给予行政处分。 -/
  administrativeSanctionGiven : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23DerelictionAdministrative :
    LegalModel (DerelictionAdministrativeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 23 "1"
       "卫生行政部门及其工作人员在献血、用血的监督管理工作中，玩忽职守，造成严重后果，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "卫生行政部门及其工作人员 ∧ 在献血用血监督管理工作中玩忽职守 ∧ 造成严重后果 ∧ 尚不构成犯罪 ∧ 依法给予行政处分的，第23条行政处分要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第23条行政处分五要件：主体、玩忽职守、严重后果、尚不构成犯罪与行政处分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为卫生行政部门及其工作人员，是否玩忽职守，是否造成严重后果，是否尚不构成犯罪，是否依法给予行政处分。"] },
   fun f =>
     ((((f.healthDepartmentOrStaff.and
        f.derelictionInSupervisionOfBloodDonationAndUse).and
        f.causesSeriousConsequences).and
        f.doesNotConstituteCrime).and
        f.administrativeSanctionGiven)⟩

theorem art23_dereliction_administrative_iff (f : DerelictionAdministrativeFacts) :
    art23DerelictionAdministrative.expected f = .established ↔
      (f.healthDepartmentOrStaff = .established ∧
        f.derelictionInSupervisionOfBloodDonationAndUse = .established ∧
        f.causesSeriousConsequences = .established ∧
        f.doesNotConstituteCrime = .established ∧
        f.administrativeSanctionGiven = .established) := by
  unfold art23DerelictionAdministrative
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_dereliction_administrative_negated_iff (f : DerelictionAdministrativeFacts) :
    art23DerelictionAdministrative.expected f = .negated ↔
      (f.healthDepartmentOrStaff = .negated ∨
        f.derelictionInSupervisionOfBloodDonationAndUse = .negated ∨
        f.causesSeriousConsequences = .negated ∨
        f.doesNotConstituteCrime = .negated ∨
        f.administrativeSanctionGiven = .negated) := by
  unfold art23DerelictionAdministrative
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_dereliction_administrative_edges :
    art23DerelictionAdministrative.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art23DerelictionAdministrative.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art23DerelictionAdministrative.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art23DerelictionAdministrative.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art23DerelictionAdministrative.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art23DerelictionAdministrative.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23DerelictionCriminal.reading.source.provision.article.base,
        art23DerelictionCriminal.reading.source.provision.paragraph),
     (art23DerelictionAdministrative.reading.source.provision.article.base,
        art23DerelictionAdministrative.reading.source.provision.paragraph)] =
      [(23, "1"), (23, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability
