import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第四十五条：工作人员滥用职权、玩忽职守、徇私舞弊的刑事责任

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第四十五条：

反电信网络诈骗工作有关部门、单位的工作人员滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为，构成犯罪的，依法追究刑事责任。

本模块核验第45条：有关部门、单位的工作人员 ∧ 滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第45条要求成立。
“有关部门、单位的工作人员”“滥用职权、玩忽职守、徇私舞弊”“其他违反本法规定行为”“构成犯罪”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.StaffLiability

open CnLaw CnLaw.Organization

@[legal_model] structure StaffLiabilityFacts where
  /-- 反电信网络诈骗工作有关部门、单位的工作人员。 -/
  isStaffOfRelevantDepartmentOrUnit : FactStatus
  /-- 滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为。 -/
  commitsMisconductOrViolation : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  pursuesCriminalLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45StaffLiability :
    LegalModel (StaffLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 45 "1"
       "反电信网络诈骗工作有关部门、单位的工作人员滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "有关部门、单位工作人员 ∧ 滥用职权、玩忽职守、徇私舞弊或者有其他违反本法规定行为 ∧ 构成犯罪 ∧ 依法追究刑事责任的，第45条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第45条刑事责任的四要件：“滥用职权、玩忽职守、徇私舞弊”“其他违反本法规定行为”“构成犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关部门、单位的工作人员，是否滥用职权、玩忽职守、徇私舞弊或者有其他违反本法规定行为，是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     ((f.isStaffOfRelevantDepartmentOrUnit.and f.commitsMisconductOrViolation).and
        f.constitutesCrime).and f.pursuesCriminalLiabilityAccordingToLaw⟩

theorem art45_staff_liability_iff (f : StaffLiabilityFacts) :
    art45StaffLiability.expected f = .established ↔
      (f.isStaffOfRelevantDepartmentOrUnit = .established ∧
        f.commitsMisconductOrViolation = .established ∧
        f.constitutesCrime = .established ∧
        f.pursuesCriminalLiabilityAccordingToLaw = .established) := by
  unfold art45StaffLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art45_staff_liability_negated_iff (f : StaffLiabilityFacts) :
    art45StaffLiability.expected f = .negated ↔
      (f.isStaffOfRelevantDepartmentOrUnit = .negated ∨
        f.commitsMisconductOrViolation = .negated ∨
        f.constitutesCrime = .negated ∨
        f.pursuesCriminalLiabilityAccordingToLaw = .negated) := by
  unfold art45StaffLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art45_staff_liability_edges :
    art45StaffLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art45StaffLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art45StaffLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art45StaffLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art45StaffLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art45StaffLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art45StaffLiability.reading.source.provision.article.base,
        art45StaffLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(45, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.StaffLiability
