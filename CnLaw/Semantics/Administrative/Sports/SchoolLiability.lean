import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百一十一条：学校违法责任

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十一条：

学校违反本法有关规定的，由有关主管部门责令改正；对负有责任的领导人员和直接责任人员依法给予处分。

本模块核验第111条：学校违反本法有关规定 ∧ 由有关主管部门责令改正 ∧ 对负有责任的领导人员和直接责任人员依法给予处分 → 第111条要求成立。
违规与处分的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SchoolLiability

open CnLaw CnLaw.Organization

@[legal_model] structure SchoolLiabilityFacts where
  /-- 学校违反本法有关规定。 -/
  schoolViolatesSportsLaw : FactStatus
  /-- 由有关主管部门责令改正。 -/
  orderedToCorrectByCompetentDepartment : FactStatus
  /-- 对负有责任的领导人员和直接责任人员依法给予处分。 -/
  responsibleLeadersAndDirectPersonnelSanctionedPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111SchoolLiability :
    LegalModel (SchoolLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 111 "1"
       "学校违反本法有关规定的，由有关主管部门责令改正；对负有责任的领导人员和直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "学校违反本法有关规定 ∧ 由有关主管部门责令改正 ∧ 对责任领导人员和直接责任人员依法给予处分的，第111条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第111条三要件：学校违规、责令改正与责任人员处分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否学校违反本法有关规定，是否由有关主管部门责令改正，是否对负有责任的领导人员和直接责任人员依法给予处分。"] },
   fun f =>
     (f.schoolViolatesSportsLaw.and
        f.orderedToCorrectByCompetentDepartment).and
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw⟩

theorem art111_school_liability_iff (f : SchoolLiabilityFacts) :
    art111SchoolLiability.expected f = .established ↔
      (f.schoolViolatesSportsLaw = .established ∧
        f.orderedToCorrectByCompetentDepartment = .established ∧
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .established) := by
  unfold art111SchoolLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art111_school_liability_negated_iff (f : SchoolLiabilityFacts) :
    art111SchoolLiability.expected f = .negated ↔
      (f.schoolViolatesSportsLaw = .negated ∨
        f.orderedToCorrectByCompetentDepartment = .negated ∨
        f.responsibleLeadersAndDirectPersonnelSanctionedPerLaw = .negated) := by
  unfold art111SchoolLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art111_school_liability_edges :
    art111SchoolLiability.expected ⟨.established, .established, .established⟩ = .established ∧
    art111SchoolLiability.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art111SchoolLiability.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art111SchoolLiability.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art111SchoolLiability.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art111SchoolLiability.reading.source.provision.article.base,
        art111SchoolLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(111, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SchoolLiability
