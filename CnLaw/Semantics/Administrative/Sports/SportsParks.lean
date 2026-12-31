import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十五条：体育公园建设与免费开放

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十五条：

国家推进体育公园建设，鼓励地方因地制宜发展特色体育公园，推动体育公园免费开放，满足公民体育健身需求。

本模块核验第85条：国家推进体育公园建设 ∧ 鼓励地方因地制宜发展特色体育公园 ∧ 推动体育公园免费开放 ∧ 满足公民体育健身需求 → 第85条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsParks

open CnLaw CnLaw.Organization

@[legal_model] structure SportsParksFacts where
  /-- 国家推进体育公园建设。 -/
  statePromotesSportsParkConstruction : FactStatus
  /-- 鼓励地方因地制宜发展特色体育公园。 -/
  encouragesLocalCharacteristicSportsParks : FactStatus
  /-- 推动体育公园免费开放。 -/
  promotesFreeOpeningOfSportsParks : FactStatus
  /-- 满足公民体育健身需求。 -/
  meetsCitizensSportsFitnessNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art85SportsParks :
    LegalModel (SportsParksFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 85 "1"
       "国家推进体育公园建设，鼓励地方因地制宜发展特色体育公园，推动体育公园免费开放，满足公民体育健身需求。"
     methods := [.literal]
     conclusion := "推进体育公园建设 ∧ 鼓励地方因地制宜发展特色体育公园 ∧ 推动体育公园免费开放 ∧ 满足公民体育健身需求的，第85条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第85条四要件：体育公园建设、特色发展、免费开放与健身需求的认定由外部事实或有权解释核定。"
     externalFacts := ["是否推进体育公园建设，是否鼓励地方因地制宜发展特色体育公园，是否推动体育公园免费开放，是否满足公民体育健身需求。"] },
   fun f =>
     ((f.statePromotesSportsParkConstruction.and
        f.encouragesLocalCharacteristicSportsParks).and
        f.promotesFreeOpeningOfSportsParks).and
        f.meetsCitizensSportsFitnessNeeds⟩

theorem art85_sports_parks_iff (f : SportsParksFacts) :
    art85SportsParks.expected f = .established ↔
      (f.statePromotesSportsParkConstruction = .established ∧
        f.encouragesLocalCharacteristicSportsParks = .established ∧
        f.promotesFreeOpeningOfSportsParks = .established ∧
        f.meetsCitizensSportsFitnessNeeds = .established) := by
  unfold art85SportsParks
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art85_sports_parks_negated_iff (f : SportsParksFacts) :
    art85SportsParks.expected f = .negated ↔
      (f.statePromotesSportsParkConstruction = .negated ∨
        f.encouragesLocalCharacteristicSportsParks = .negated ∨
        f.promotesFreeOpeningOfSportsParks = .negated ∨
        f.meetsCitizensSportsFitnessNeeds = .negated) := by
  unfold art85SportsParks
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art85_sports_parks_edges :
    art85SportsParks.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art85SportsParks.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art85SportsParks.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art85SportsParks.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art85SportsParks.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art85SportsParks.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art85SportsParks.reading.source.provision.article.base,
        art85SportsParks.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(85, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsParks
