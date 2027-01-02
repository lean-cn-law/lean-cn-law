import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十条：职业体育发展

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十条：

国家促进和规范职业体育市场化、职业化发展，提高职业体育赛事能力和竞技水平。

本模块核验第40条：国家促进和规范职业体育市场化、职业化发展 ∧ 提高职业体育赛事能力和竞技水平 → 第40条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ProfessionalSports

open CnLaw CnLaw.Organization

@[legal_model] structure ProfessionalSportsFacts where
  /-- 国家促进和规范职业体育市场化、职业化发展。 -/
  statePromotesAndRegulatesMarketizationAndProfessionalization : FactStatus
  /-- 提高职业体育赛事能力和竞技水平。 -/
  improvesProfessionalSportsEventCapabilityAndCompetitiveLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40ProfessionalSports :
    LegalModel (ProfessionalSportsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 40 "1"
       "国家促进和规范职业体育市场化、职业化发展，提高职业体育赛事能力和竞技水平。"
     methods := [.literal]
     conclusion := "国家促进和规范职业体育市场化、职业化发展 ∧ 提高职业体育赛事能力和竞技水平的，第40条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第40条两要件：市场化、职业化发展与赛事能力、竞技水平的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家促进和规范职业体育市场化、职业化发展，是否提高职业体育赛事能力和竞技水平。"] },
   fun f =>
     f.statePromotesAndRegulatesMarketizationAndProfessionalization.and
       f.improvesProfessionalSportsEventCapabilityAndCompetitiveLevel⟩

theorem art40_professional_sports_iff (f : ProfessionalSportsFacts) :
    art40ProfessionalSports.expected f = .established ↔
      (f.statePromotesAndRegulatesMarketizationAndProfessionalization = .established ∧
        f.improvesProfessionalSportsEventCapabilityAndCompetitiveLevel = .established) := by
  unfold art40ProfessionalSports
  simp only [FactStatus.and_eq_established_iff]

theorem art40_professional_sports_negated_iff (f : ProfessionalSportsFacts) :
    art40ProfessionalSports.expected f = .negated ↔
      (f.statePromotesAndRegulatesMarketizationAndProfessionalization = .negated ∨
        f.improvesProfessionalSportsEventCapabilityAndCompetitiveLevel = .negated) := by
  unfold art40ProfessionalSports
  simp only [FactStatus.and_eq_negated_iff]

theorem art40_professional_sports_edges :
    art40ProfessionalSports.expected ⟨.established, .established⟩ = .established ∧
    art40ProfessionalSports.expected ⟨.negated, .established⟩ = .negated ∧
    art40ProfessionalSports.expected ⟨.established, .negated⟩ = .negated ∧
    art40ProfessionalSports.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art40ProfessionalSports.reading.source.provision.article.base,
        art40ProfessionalSports.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(40, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ProfessionalSports
