import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十四条：社会资本投入体育产业

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十四条：

国家鼓励社会资本投入体育产业，建设体育设施，开发体育产品，提供体育服务。

本模块核验第74条：国家鼓励社会资本投入体育产业 ∧ 建设体育设施 ∧ 开发体育产品 ∧ 提供体育服务 → 第74条要求成立。
各项鼓励投入与建设服务行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports

open CnLaw CnLaw.Organization

@[legal_model] structure SocialCapitalInSportsFacts where
  /-- 国家鼓励社会资本投入体育产业。 -/
  stateEncouragesSocialCapitalInvestmentInSportsIndustry : FactStatus
  /-- 建设体育设施。 -/
  buildsSportsFacilities : FactStatus
  /-- 开发体育产品。 -/
  developsSportsProducts : FactStatus
  /-- 提供体育服务。 -/
  providesSportsServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74SocialCapitalInSports :
    LegalModel (SocialCapitalInSportsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 74 "1"
       "国家鼓励社会资本投入体育产业，建设体育设施，开发体育产品，提供体育服务。"
     methods := [.literal]
     conclusion := "国家鼓励社会资本投入体育产业 ∧ 建设体育设施 ∧ 开发体育产品 ∧ 提供体育服务的，第74条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第74条四要件：社会资本投入、设施建设、产品开发与服务提供的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家鼓励社会资本投入体育产业，是否建设体育设施，是否开发体育产品，是否提供体育服务。"] },
   fun f =>
     ((f.stateEncouragesSocialCapitalInvestmentInSportsIndustry.and
        f.buildsSportsFacilities).and
        f.developsSportsProducts).and
        f.providesSportsServices⟩

theorem art74_social_capital_in_sports_iff (f : SocialCapitalInSportsFacts) :
    art74SocialCapitalInSports.expected f = .established ↔
      (f.stateEncouragesSocialCapitalInvestmentInSportsIndustry = .established ∧
        f.buildsSportsFacilities = .established ∧
        f.developsSportsProducts = .established ∧
        f.providesSportsServices = .established) := by
  unfold art74SocialCapitalInSports
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art74_social_capital_in_sports_negated_iff (f : SocialCapitalInSportsFacts) :
    art74SocialCapitalInSports.expected f = .negated ↔
      (f.stateEncouragesSocialCapitalInvestmentInSportsIndustry = .negated ∨
        f.buildsSportsFacilities = .negated ∨
        f.developsSportsProducts = .negated ∨
        f.providesSportsServices = .negated) := by
  unfold art74SocialCapitalInSports
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art74_social_capital_in_sports_edges :
    art74SocialCapitalInSports.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art74SocialCapitalInSports.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art74SocialCapitalInSports.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art74SocialCapitalInSports.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art74SocialCapitalInSports.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art74SocialCapitalInSports.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art74SocialCapitalInSports.reading.source.provision.article.base,
        art74SocialCapitalInSports.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(74, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports
