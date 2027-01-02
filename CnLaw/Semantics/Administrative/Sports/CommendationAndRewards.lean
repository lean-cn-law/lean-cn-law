import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十三条：表彰和奖励

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十三条：

国家对在体育事业发展中做出突出贡献的组织和个人，按照有关规定给予表彰和奖励。

本模块核验第13条：组织和个人 ∧ 在体育事业发展中做出突出贡献 ∧ 按照有关规定 ∧ 给予表彰和奖励 → 第13条要求成立。
“突出贡献”“有关规定”“表彰和奖励”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.CommendationAndRewards

open CnLaw CnLaw.Organization

@[legal_model] structure CommendationAndRewardsFacts where
  /-- 组织和个人。 -/
  isOrganizationOrIndividual : FactStatus
  /-- 在体育事业发展中做出突出贡献。 -/
  makesOutstandingContributionToSportsDevelopment : FactStatus
  /-- 按照有关规定。 -/
  inAccordanceWithRelevantRegulations : FactStatus
  /-- 给予表彰和奖励。 -/
  grantsCommendationAndRewards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CommendationAndRewards :
    LegalModel (CommendationAndRewardsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 13 "1"
       "国家对在体育事业发展中做出突出贡献的组织和个人，按照有关规定给予表彰和奖励。"
     methods := [.literal]
     conclusion := "组织和个人 ∧ 在体育事业发展中做出突出贡献 ∧ 按照有关规定 ∧ 给予表彰和奖励的，第13条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第13条四要件：“突出贡献”“有关规定”“表彰和奖励”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织和个人，是否在体育事业发展中做出突出贡献，是否按照有关规定，是否给予表彰和奖励。"] },
   fun f =>
     ((f.isOrganizationOrIndividual.and
        f.makesOutstandingContributionToSportsDevelopment).and
        f.inAccordanceWithRelevantRegulations).and
        f.grantsCommendationAndRewards⟩

theorem art13_commendation_and_rewards_iff (f : CommendationAndRewardsFacts) :
    art13CommendationAndRewards.expected f = .established ↔
      (f.isOrganizationOrIndividual = .established ∧
        f.makesOutstandingContributionToSportsDevelopment = .established ∧
        f.inAccordanceWithRelevantRegulations = .established ∧
        f.grantsCommendationAndRewards = .established) := by
  unfold art13CommendationAndRewards
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_commendation_and_rewards_negated_iff (f : CommendationAndRewardsFacts) :
    art13CommendationAndRewards.expected f = .negated ↔
      (f.isOrganizationOrIndividual = .negated ∨
        f.makesOutstandingContributionToSportsDevelopment = .negated ∨
        f.inAccordanceWithRelevantRegulations = .negated ∨
        f.grantsCommendationAndRewards = .negated) := by
  unfold art13CommendationAndRewards
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_commendation_and_rewards_edges :
    art13CommendationAndRewards.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art13CommendationAndRewards.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art13CommendationAndRewards.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art13CommendationAndRewards.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art13CommendationAndRewards.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art13CommendationAndRewards.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13CommendationAndRewards.reading.source.provision.article.base,
        art13CommendationAndRewards.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.CommendationAndRewards
