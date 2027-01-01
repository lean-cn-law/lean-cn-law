import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第十二条：捐赠志愿服务与表彰奖励

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第十二条：

国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。

国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。

本模块分两款核验第12条：
- 第1款：国家鼓励支持捐赠或志愿服务 ∧ 符合条件依法给予税收优惠。
- 第2款：组织和个人做出突出贡献 ∧ 按有关规定给予表彰奖励。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_028", "2022-01-01", 12, "1"⟩
  quotation := "国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_028", "2022-01-01", 12, "2"⟩
  quotation := "国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。"

@[legal_model] structure DonationVolunteerFacts where
  /-- 国家鼓励和支持自然人、法人和非法人组织为家庭教育事业捐赠或提供志愿服务。 -/
  stateEncouragesSupportsDonationOrVolunteerService : FactStatus
  /-- 对符合条件的，依法给予税收优惠。 -/
  taxPreferenceForQualifyingEntitiesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12DonationVolunteer :
    LegalModel (DonationVolunteerFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "鼓励支持捐赠或志愿服务 ∧ 符合条件依法给予税收优惠的，第12条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第12条第1款两要件：主体捐赠志愿服务与税收优惠条件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家鼓励和支持自然人、法人和非法人组织为家庭教育事业捐赠或提供志愿服务，是否对符合条件的依法给予税收优惠。"] },
   fun f =>
     f.stateEncouragesSupportsDonationOrVolunteerService.and
       f.taxPreferenceForQualifyingEntitiesPerLaw⟩

theorem art12_donation_volunteer_iff (f : DonationVolunteerFacts) :
    art12DonationVolunteer.expected f = .established ↔
      (f.stateEncouragesSupportsDonationOrVolunteerService = .established ∧
        f.taxPreferenceForQualifyingEntitiesPerLaw = .established) := by
  unfold art12DonationVolunteer
  simp only [FactStatus.and_eq_established_iff]

theorem art12_donation_volunteer_negated_iff (f : DonationVolunteerFacts) :
    art12DonationVolunteer.expected f = .negated ↔
      (f.stateEncouragesSupportsDonationOrVolunteerService = .negated ∨
        f.taxPreferenceForQualifyingEntitiesPerLaw = .negated) := by
  unfold art12DonationVolunteer
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_donation_volunteer_edges :
    art12DonationVolunteer.expected ⟨.established, .established⟩ = .established ∧
    art12DonationVolunteer.expected ⟨.negated, .established⟩ = .negated ∧
    art12DonationVolunteer.expected ⟨.established, .negated⟩ = .negated ∧
    art12DonationVolunteer.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CommendationRewardFacts where
  /-- 在家庭教育工作中做出突出贡献的组织和个人。 -/
  organizationsOrIndividualsMakeOutstandingContributions : FactStatus
  /-- 按照有关规定给予表彰、奖励。 -/
  commendationAndRewardsPerRelevantProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12CommendationReward :
    LegalModel (CommendationRewardFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "组织和个人做出突出贡献 ∧ 按照有关规定给予表彰奖励的，第12条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第12条第2款两要件：突出贡献与表彰奖励的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在家庭教育工作中做出突出贡献的组织和个人，是否按照有关规定给予表彰、奖励。"] },
   fun f =>
     f.organizationsOrIndividualsMakeOutstandingContributions.and
       f.commendationAndRewardsPerRelevantProvisions⟩

theorem art12_commendation_reward_iff (f : CommendationRewardFacts) :
    art12CommendationReward.expected f = .established ↔
      (f.organizationsOrIndividualsMakeOutstandingContributions = .established ∧
        f.commendationAndRewardsPerRelevantProvisions = .established) := by
  unfold art12CommendationReward
  simp only [FactStatus.and_eq_established_iff]

theorem art12_commendation_reward_negated_iff (f : CommendationRewardFacts) :
    art12CommendationReward.expected f = .negated ↔
      (f.organizationsOrIndividualsMakeOutstandingContributions = .negated ∨
        f.commendationAndRewardsPerRelevantProvisions = .negated) := by
  unfold art12CommendationReward
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_commendation_reward_edges :
    art12CommendationReward.expected ⟨.established, .established⟩ = .established ∧
    art12CommendationReward.expected ⟨.negated, .established⟩ = .negated ∧
    art12CommendationReward.expected ⟨.established, .negated⟩ = .negated ∧
    art12CommendationReward.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12DonationVolunteer.reading.source.provision.article.base,
        art12DonationVolunteer.reading.source.provision.paragraph),
     (art12CommendationReward.reading.source.provision.article.base,
        art12CommendationReward.reading.source.provision.paragraph)] =
      [(12, "1"), (12, "2")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation
