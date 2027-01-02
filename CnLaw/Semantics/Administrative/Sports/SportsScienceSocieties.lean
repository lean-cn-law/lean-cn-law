import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十四条：体育科学社会团体

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十四条：

体育科学社会团体是体育科学技术工作者的学术性体育社会组织，应当在发展体育科技事业中发挥作用。

本模块核验第64条：体育科学社会团体是体育科学技术工作者的学术性体育社会组织 ∧ 在发展体育科技事业中发挥作用 → 第64条要求成立。
组织性质与作用发挥的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties

open CnLaw CnLaw.Organization

@[legal_model] structure SportsScienceSocietiesFacts where
  /-- 体育科学社会团体是体育科学技术工作者的学术性体育社会组织。 -/
  isAcademicSportsSocialOrganization : FactStatus
  /-- 应当在发展体育科技事业中发挥作用。 -/
  playsRoleInDevelopingSportsScienceAndTechnologyCause : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64SportsScienceSocieties :
    LegalModel (SportsScienceSocietiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 64 "1"
       "体育科学社会团体是体育科学技术工作者的学术性体育社会组织，应当在发展体育科技事业中发挥作用。"
     methods := [.literal]
     conclusion := "体育科学社会团体是学术性体育社会组织 ∧ 在发展体育科技事业中发挥作用的，第64条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第64条两要件：学术性社会组织的性质与作用发挥的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于体育科学技术工作者的学术性体育社会组织，是否在发展体育科技事业中发挥作用。"] },
   fun f =>
     f.isAcademicSportsSocialOrganization.and
       f.playsRoleInDevelopingSportsScienceAndTechnologyCause⟩

theorem art64_sports_science_societies_iff (f : SportsScienceSocietiesFacts) :
    art64SportsScienceSocieties.expected f = .established ↔
      (f.isAcademicSportsSocialOrganization = .established ∧
        f.playsRoleInDevelopingSportsScienceAndTechnologyCause = .established) := by
  unfold art64SportsScienceSocieties
  simp only [FactStatus.and_eq_established_iff]

theorem art64_sports_science_societies_negated_iff (f : SportsScienceSocietiesFacts) :
    art64SportsScienceSocieties.expected f = .negated ↔
      (f.isAcademicSportsSocialOrganization = .negated ∨
        f.playsRoleInDevelopingSportsScienceAndTechnologyCause = .negated) := by
  unfold art64SportsScienceSocieties
  simp only [FactStatus.and_eq_negated_iff]

theorem art64_sports_science_societies_edges :
    art64SportsScienceSocieties.expected ⟨.established, .established⟩ = .established ∧
    art64SportsScienceSocieties.expected ⟨.negated, .established⟩ = .negated ∧
    art64SportsScienceSocieties.expected ⟨.established, .negated⟩ = .negated ∧
    art64SportsScienceSocieties.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art64SportsScienceSocieties.reading.source.provision.article.base,
        art64SportsScienceSocieties.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(64, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsScienceSocieties
