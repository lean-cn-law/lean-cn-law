import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第二十条：社会力量参与英雄烈士保护与捐赠税收优惠

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第二十条：

国家鼓励和支持自然人、法人和非法人组织以捐赠财产、义务宣讲英雄烈士事迹和精神、帮扶英雄烈士遗属等公益活动的方式，参与英雄烈士保护工作。

自然人、法人和非法人组织捐赠财产用于英雄烈士保护的，依法享受税收优惠。

第一款核对国家鼓励和支持公益参与的措施。社会主体实际是否参与只记录成效。
第二款独立核对以财产捐赠用于英雄烈士保护为前提的税收优惠条件式。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference

open CnLaw CnLaw.Organization

@[legal_model] structure SocialParticipationFacts where
  /-- 国家鼓励自然人、法人和非法人组织以公益活动方式参与英雄烈士保护。 -/
  stateEncourages : FactStatus
  /-- 国家支持相同主体以公益活动方式参与英雄烈士保护。 -/
  stateSupports : FactStatus
  /-- 社会主体的实际参与情况，仅供观察成效。 -/
  actualParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20SocialParticipation :
    LegalModel (SocialParticipationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 20 "1"
       "国家鼓励和支持自然人、法人和非法人组织以捐赠财产、义务宣讲英雄烈士事迹和精神、帮扶英雄烈士遗属等公益活动的方式，参与英雄烈士保护工作。"
     methods := [.literal]
     conclusion := "国家鼓励并支持自然人、法人和非法人组织以公益活动方式参与英雄烈士保护，第一款的两项要求均得到落实。"
     scopeNote := "鼓励和支持指向同一类公益参与，活动包括捐赠财产、义务宣讲及帮扶遗属等。实际参与情况不改变措施判断。"
     externalFacts := ["国家是否鼓励该类公益参与、是否提供支持。具体措施和公益活动性质由外部查明。"] },
   fun f => f.stateEncourages.and f.stateSupports⟩

theorem art20_social_participation_iff (f : SocialParticipationFacts) :
    art20SocialParticipation.expected f = .established ↔
      f.stateEncourages = .established ∧
      f.stateSupports = .established := by
  unfold art20SocialParticipation
  simp only [FactStatus.and_eq_established_iff]

theorem art20_social_participation_negated_iff (f : SocialParticipationFacts) :
    art20SocialParticipation.expected f = .negated ↔
      f.stateEncourages = .negated ∨
      f.stateSupports = .negated := by
  unfold art20SocialParticipation
  simp only [FactStatus.and_eq_negated_iff]

theorem art20_social_participation_edges :
    art20SocialParticipation.expected ⟨.established, .established, .established⟩ = .established ∧
    art20SocialParticipation.expected ⟨.established, .established, .negated⟩ = .established ∧
    art20SocialParticipation.expected ⟨.established, .established, .undetermined⟩ = .established ∧
    art20SocialParticipation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art20SocialParticipation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art20SocialParticipation.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art20SocialParticipation.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art20SocialParticipation.expected ⟨.negated, .established, .undetermined⟩ = .negated ∧
    art20SocialParticipation.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art20SocialParticipation.expected ⟨.undetermined, .undetermined, .negated⟩ = .undetermined ∧
    art20SocialParticipation.expected ⟨.negated, .undetermined, .negated⟩ = .negated ∧
    art20SocialParticipation.expected ⟨.undetermined, .negated, .established⟩ = .negated := by decide

/-- 固定国家的措施，参与、不参与和参与情况不明均不影响第一款。 -/
theorem art20_independent_of_participation (f : SocialParticipationFacts) (x : FactStatus) :
    art20SocialParticipation.expected { f with actualParticipation := x } =
      art20SocialParticipation.expected f := rfl

@[legal_model] structure DonationTaxPreferenceFacts where
  /-- 自然人、法人和非法人组织捐赠财产用于英雄烈士保护。 -/
  donatesPropertyForHeroesAndMartyrsProtection : FactStatus
  /-- 依法享受税收优惠。 -/
  enjoysTaxPreferenceAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20DonationTaxPreference :
    LegalModel (DonationTaxPreferenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 20 "2"
       "自然人、法人和非法人组织捐赠财产用于英雄烈士保护的，依法享受税收优惠。"
     methods := [.literal]
     conclusion := "未捐赠财产用于英雄烈士保护 ∨ 依法享受税收优惠的，第20条第2款要求成立；捐赠用于保护而未依法享受税收优惠的不成立。"
     scopeNote := "只核第20条第2款条件式：捐赠财产用于英雄烈士保护及依法享受税收优惠的认定由外部事实或有权解释核定。"
     externalFacts := ["自然人、法人和非法人组织是否捐赠财产用于英雄烈士保护", "是否依法享受税收优惠"] },
   fun f =>
     f.donatesPropertyForHeroesAndMartyrsProtection.not.or
       f.enjoysTaxPreferenceAccordingToLaw⟩

theorem art20_donation_tax_preference_iff (f : DonationTaxPreferenceFacts) :
    art20DonationTaxPreference.expected f = .established ↔
      (f.donatesPropertyForHeroesAndMartyrsProtection = .negated ∨
        f.enjoysTaxPreferenceAccordingToLaw = .established) := by
  unfold art20DonationTaxPreference
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art20_donation_tax_preference_negated_iff (f : DonationTaxPreferenceFacts) :
    art20DonationTaxPreference.expected f = .negated ↔
      (f.donatesPropertyForHeroesAndMartyrsProtection = .established ∧
        f.enjoysTaxPreferenceAccordingToLaw = .negated) := by
  unfold art20DonationTaxPreference
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art20_donation_tax_preference_edges :
    art20DonationTaxPreference.expected ⟨.negated, .negated⟩ = .established ∧
    art20DonationTaxPreference.expected ⟨.established, .established⟩ = .established ∧
    art20DonationTaxPreference.expected ⟨.established, .negated⟩ = .negated ∧
    art20DonationTaxPreference.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20SocialParticipation.reading.source.provision.article.base,
        art20SocialParticipation.reading.source.provision.paragraph),
     (art20DonationTaxPreference.reading.source.provision.article.base,
        art20DonationTaxPreference.reading.source.provision.paragraph)] =
      [(20, "1"), (20, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference
