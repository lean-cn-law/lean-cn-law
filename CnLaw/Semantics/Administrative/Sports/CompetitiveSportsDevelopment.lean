import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十九条：竞技体育发展

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十九条：

国家促进竞技体育发展，鼓励运动员提高竞技水平，在体育赛事中创造优异成绩，为国家和人民争取荣誉。

本模块核验第39条：国家促进竞技体育发展 ∧ 鼓励运动员提高竞技水平 ∧ 在体育赛事中创造优异成绩 ∧ 为国家和人民争取荣誉 → 第39条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.CompetitiveSportsDevelopment

open CnLaw CnLaw.Organization

@[legal_model] structure CompetitiveSportsDevelopmentFacts where
  /-- 国家促进竞技体育发展。 -/
  statePromotesCompetitiveSportsDevelopment : FactStatus
  /-- 鼓励运动员提高竞技水平。 -/
  encouragesAthletesToImproveCompetitiveLevel : FactStatus
  /-- 在体育赛事中创造优异成绩。 -/
  achievesExcellentResultsInSportsEvents : FactStatus
  /-- 为国家和人民争取荣誉。 -/
  winsHonorForCountryAndPeople : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39CompetitiveSportsDevelopment :
    LegalModel (CompetitiveSportsDevelopmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 39 "1"
       "国家促进竞技体育发展，鼓励运动员提高竞技水平，在体育赛事中创造优异成绩，为国家和人民争取荣誉。"
     methods := [.literal]
     conclusion := "国家促进竞技体育发展 ∧ 鼓励运动员提高竞技水平 ∧ 在体育赛事中创造优异成绩 ∧ 为国家和人民争取荣誉的，第39条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第39条四要件：竞技体育发展、提高竞技水平、优异成绩与争取荣誉的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家促进竞技体育发展，是否鼓励运动员提高竞技水平，是否在体育赛事中创造优异成绩，是否为国家和人民争取荣誉。"] },
   fun f =>
     ((f.statePromotesCompetitiveSportsDevelopment.and
        f.encouragesAthletesToImproveCompetitiveLevel).and
        f.achievesExcellentResultsInSportsEvents).and
        f.winsHonorForCountryAndPeople⟩

theorem art39_competitive_sports_development_iff (f : CompetitiveSportsDevelopmentFacts) :
    art39CompetitiveSportsDevelopment.expected f = .established ↔
      (f.statePromotesCompetitiveSportsDevelopment = .established ∧
        f.encouragesAthletesToImproveCompetitiveLevel = .established ∧
        f.achievesExcellentResultsInSportsEvents = .established ∧
        f.winsHonorForCountryAndPeople = .established) := by
  unfold art39CompetitiveSportsDevelopment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art39_competitive_sports_development_negated_iff (f : CompetitiveSportsDevelopmentFacts) :
    art39CompetitiveSportsDevelopment.expected f = .negated ↔
      (f.statePromotesCompetitiveSportsDevelopment = .negated ∨
        f.encouragesAthletesToImproveCompetitiveLevel = .negated ∨
        f.achievesExcellentResultsInSportsEvents = .negated ∨
        f.winsHonorForCountryAndPeople = .negated) := by
  unfold art39CompetitiveSportsDevelopment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art39_competitive_sports_development_edges :
    art39CompetitiveSportsDevelopment.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art39CompetitiveSportsDevelopment.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art39CompetitiveSportsDevelopment.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art39CompetitiveSportsDevelopment.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art39CompetitiveSportsDevelopment.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art39CompetitiveSportsDevelopment.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art39CompetitiveSportsDevelopment.reading.source.provision.article.base,
        art39CompetitiveSportsDevelopment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(39, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.CompetitiveSportsDevelopment
