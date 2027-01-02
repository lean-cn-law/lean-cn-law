import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十五条：学校体育督导

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十五条：

各级教育督导机构应当对学校体育实施督导，并向社会公布督导报告。

本模块核验第35条：各级教育督导机构对学校体育实施督导 ∧ 向社会公布督导报告 → 第35条要求成立。
督导实施与报告公布的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection

open CnLaw CnLaw.Organization

@[legal_model] structure SchoolSportsInspectionFacts where
  /-- 各级教育督导机构对学校体育实施督导。 -/
  educationInspectionAgenciesConductSchoolSportsInspection : FactStatus
  /-- 向社会公布督导报告。 -/
  publishesInspectionReportToPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35SchoolSportsInspection :
    LegalModel (SchoolSportsInspectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 35 "1"
       "各级教育督导机构应当对学校体育实施督导，并向社会公布督导报告。"
     methods := [.literal]
     conclusion := "各级教育督导机构对学校体育实施督导 ∧ 向社会公布督导报告的，第35条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第35条两要件：实施督导与公布报告的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各级教育督导机构对学校体育实施督导，是否向社会公布督导报告。"] },
   fun f =>
     f.educationInspectionAgenciesConductSchoolSportsInspection.and
       f.publishesInspectionReportToPublic⟩

theorem art35_school_sports_inspection_iff (f : SchoolSportsInspectionFacts) :
    art35SchoolSportsInspection.expected f = .established ↔
      (f.educationInspectionAgenciesConductSchoolSportsInspection = .established ∧
        f.publishesInspectionReportToPublic = .established) := by
  unfold art35SchoolSportsInspection
  simp only [FactStatus.and_eq_established_iff]

theorem art35_school_sports_inspection_negated_iff (f : SchoolSportsInspectionFacts) :
    art35SchoolSportsInspection.expected f = .negated ↔
      (f.educationInspectionAgenciesConductSchoolSportsInspection = .negated ∨
        f.publishesInspectionReportToPublic = .negated) := by
  unfold art35SchoolSportsInspection
  simp only [FactStatus.and_eq_negated_iff]

theorem art35_school_sports_inspection_edges :
    art35SchoolSportsInspection.expected ⟨.established, .established⟩ = .established ∧
    art35SchoolSportsInspection.expected ⟨.negated, .established⟩ = .negated ∧
    art35SchoolSportsInspection.expected ⟨.established, .negated⟩ = .negated ∧
    art35SchoolSportsInspection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35SchoolSportsInspection.reading.source.provision.article.base,
        art35SchoolSportsInspection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection
