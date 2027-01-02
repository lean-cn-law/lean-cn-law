import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十二条：体育科学技术

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十二条：

国家支持体育科学研究和技术创新，培养体育科技人才，推广应用体育科学技术成果，提高体育科学技术水平。

本模块核验第12条：支持体育科学研究和技术创新 ∧ 培养体育科技人才 ∧ 推广应用体育科学技术成果 ∧ 提高体育科学技术水平 → 第12条要求成立。
各项举措与体育科学技术水平的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ScienceTechnology

open CnLaw CnLaw.Organization

@[legal_model] structure ScienceTechnologyFacts where
  /-- 国家支持体育科学研究和技术创新。 -/
  supportsSportsScienceResearchAndInnovation : FactStatus
  /-- 培养体育科技人才。 -/
  cultivatesSportsScienceAndTechnologyTalents : FactStatus
  /-- 推广应用体育科学技术成果。 -/
  promotesApplicationOfSportsScienceAndTechnologyAchievements : FactStatus
  /-- 提高体育科学技术水平。 -/
  raisesSportsScienceAndTechnologyLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12ScienceTechnology :
    LegalModel (ScienceTechnologyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 12 "1"
       "国家支持体育科学研究和技术创新，培养体育科技人才，推广应用体育科学技术成果，提高体育科学技术水平。"
     methods := [.literal]
     conclusion := "支持体育科学研究和技术创新 ∧ 培养体育科技人才 ∧ 推广应用体育科学技术成果 ∧ 提高体育科学技术水平的，第12条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第12条四项举措：各项举措与体育科学技术水平的认定由外部事实或有权解释核定。"
     externalFacts := ["是否支持体育科学研究和技术创新，是否培养体育科技人才，是否推广应用体育科学技术成果，是否提高体育科学技术水平。"] },
   fun f =>
     ((f.supportsSportsScienceResearchAndInnovation.and
        f.cultivatesSportsScienceAndTechnologyTalents).and
        f.promotesApplicationOfSportsScienceAndTechnologyAchievements).and
        f.raisesSportsScienceAndTechnologyLevel⟩

theorem art12_science_technology_iff (f : ScienceTechnologyFacts) :
    art12ScienceTechnology.expected f = .established ↔
      (f.supportsSportsScienceResearchAndInnovation = .established ∧
        f.cultivatesSportsScienceAndTechnologyTalents = .established ∧
        f.promotesApplicationOfSportsScienceAndTechnologyAchievements = .established ∧
        f.raisesSportsScienceAndTechnologyLevel = .established) := by
  unfold art12ScienceTechnology
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_science_technology_negated_iff (f : ScienceTechnologyFacts) :
    art12ScienceTechnology.expected f = .negated ↔
      (f.supportsSportsScienceResearchAndInnovation = .negated ∨
        f.cultivatesSportsScienceAndTechnologyTalents = .negated ∨
        f.promotesApplicationOfSportsScienceAndTechnologyAchievements = .negated ∨
        f.raisesSportsScienceAndTechnologyLevel = .negated) := by
  unfold art12ScienceTechnology
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_science_technology_edges :
    art12ScienceTechnology.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art12ScienceTechnology.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art12ScienceTechnology.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art12ScienceTechnology.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art12ScienceTechnology.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art12ScienceTechnology.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12ScienceTechnology.reading.source.provision.article.base,
        art12ScienceTechnology.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ScienceTechnology
