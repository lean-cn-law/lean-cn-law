import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第十条：表彰与奖励

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第十条：

对在非物质文化遗产保护工作中做出显著贡献的组织和个人，按照国家有关规定予以表彰、奖励。

本模块核验第10条：组织和个人在保护工作中做出显著贡献 ∧ 按照国家有关规定予以表彰、奖励 → 第10条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards

open CnLaw CnLaw.Organization

@[legal_model] structure CommendationAndRewardsFacts where
  /-- 在非物质文化遗产保护工作中做出显著贡献的组织和个人。 -/
  organizationOrIndividualMakesSignificantContribution : FactStatus
  /-- 按照国家有关规定予以表彰、奖励。 -/
  commendedAndRewardedPerStateRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10CommendationAndRewards :
    LegalModel (CommendationAndRewardsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 10 "1"
       "对在非物质文化遗产保护工作中做出显著贡献的组织和个人，按照国家有关规定予以表彰、奖励。"
     methods := [.literal]
     conclusion := "组织和个人在非物质文化遗产保护工作中做出显著贡献 ∧ 按照国家有关规定予以表彰、奖励的，第10条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第10条两要件：显著贡献与按照有关规定表彰奖励的认定由外部事实或有权解释核定。"
     externalFacts := ["组织和个人是否在非物质文化遗产保护工作中做出显著贡献，是否按照国家有关规定予以表彰、奖励。"] },
   fun f =>
     f.organizationOrIndividualMakesSignificantContribution.and
       f.commendedAndRewardedPerStateRules⟩

theorem art10_commendation_and_rewards_iff (f : CommendationAndRewardsFacts) :
    art10CommendationAndRewards.expected f = .established ↔
      (f.organizationOrIndividualMakesSignificantContribution = .established ∧
        f.commendedAndRewardedPerStateRules = .established) := by
  unfold art10CommendationAndRewards
  simp only [FactStatus.and_eq_established_iff]

theorem art10_commendation_and_rewards_negated_iff (f : CommendationAndRewardsFacts) :
    art10CommendationAndRewards.expected f = .negated ↔
      (f.organizationOrIndividualMakesSignificantContribution = .negated ∨
        f.commendedAndRewardedPerStateRules = .negated) := by
  unfold art10CommendationAndRewards
  simp only [FactStatus.and_eq_negated_iff]

theorem art10_commendation_and_rewards_edges :
    art10CommendationAndRewards.expected ⟨.established, .established⟩ = .established ∧
    art10CommendationAndRewards.expected ⟨.negated, .established⟩ = .negated ∧
    art10CommendationAndRewards.expected ⟨.established, .negated⟩ = .negated ∧
    art10CommendationAndRewards.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10CommendationAndRewards.reading.source.provision.article.base,
        art10CommendationAndRewards.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards
