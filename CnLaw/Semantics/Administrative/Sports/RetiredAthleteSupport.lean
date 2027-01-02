import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十七条：退役运动员职业技能培训、社会保障与就业创业服务

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十七条：

各级人民政府加强对退役运动员的职业技能培训和社会保障，为退役运动员就业、创业提供指导和服务。

本模块核验第47条：各级人民政府加强退役运动员职业技能培训和社会保障 ∧ 为退役运动员就业、创业提供指导和服务 → 第47条要求成立。
各项培训、保障与服务的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport

open CnLaw CnLaw.Organization

@[legal_model] structure RetiredAthleteSupportFacts where
  /-- 各级人民政府加强对退役运动员的职业技能培训和社会保障。 -/
  governmentsStrengthenTrainingAndSocialSecurityForRetiredAthletes : FactStatus
  /-- 为退役运动员就业、创业提供指导和服务。 -/
  provideGuidanceAndServicesForEmploymentAndEntrepreneurship : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47RetiredAthleteSupport :
    LegalModel (RetiredAthleteSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 47 "1"
       "各级人民政府加强对退役运动员的职业技能培训和社会保障，为退役运动员就业、创业提供指导和服务。"
     methods := [.literal]
     conclusion := "各级人民政府加强退役运动员职业技能培训和社会保障 ∧ 为退役运动员就业、创业提供指导和服务的，第47条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第47条两要件：职业技能培训、社会保障与就业创业指导服务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各级人民政府加强退役运动员职业技能培训和社会保障，是否为退役运动员就业、创业提供指导和服务。"] },
   fun f =>
     f.governmentsStrengthenTrainingAndSocialSecurityForRetiredAthletes.and
       f.provideGuidanceAndServicesForEmploymentAndEntrepreneurship⟩

theorem art47_retired_athlete_support_iff (f : RetiredAthleteSupportFacts) :
    art47RetiredAthleteSupport.expected f = .established ↔
      (f.governmentsStrengthenTrainingAndSocialSecurityForRetiredAthletes = .established ∧
        f.provideGuidanceAndServicesForEmploymentAndEntrepreneurship = .established) := by
  unfold art47RetiredAthleteSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art47_retired_athlete_support_negated_iff (f : RetiredAthleteSupportFacts) :
    art47RetiredAthleteSupport.expected f = .negated ↔
      (f.governmentsStrengthenTrainingAndSocialSecurityForRetiredAthletes = .negated ∨
        f.provideGuidanceAndServicesForEmploymentAndEntrepreneurship = .negated) := by
  unfold art47RetiredAthleteSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art47_retired_athlete_support_edges :
    art47RetiredAthleteSupport.expected ⟨.established, .established⟩ = .established ∧
    art47RetiredAthleteSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art47RetiredAthleteSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art47RetiredAthleteSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art47RetiredAthleteSupport.reading.source.provision.article.base,
        art47RetiredAthleteSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(47, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport
