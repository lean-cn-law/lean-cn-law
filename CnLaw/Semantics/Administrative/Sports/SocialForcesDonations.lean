import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十八条：社会力量发展体育事业与捐赠赞助

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十八条：

国家鼓励社会力量发展体育事业，鼓励对体育事业的捐赠和赞助，保障参与主体的合法权益。

通过捐赠财产等方式支持体育事业发展的，依法享受税收优惠等政策。

本模块核验第78条：鼓励社会力量发展体育事业 ∧ 鼓励对体育事业的捐赠和赞助 ∧ 保障参与主体合法权益 ∧ 通过捐赠财产等方式支持体育事业发展依法享受税收优惠等政策 → 第78条要求成立。
各项鼓励、保障与优惠的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SocialForcesDonations

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 78, "1"⟩
  quotation := "国家鼓励社会力量发展体育事业，鼓励对体育事业的捐赠和赞助，保障参与主体的合法权益。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 78, "2"⟩
  quotation := "通过捐赠财产等方式支持体育事业发展的，依法享受税收优惠等政策。"

@[legal_model] structure SocialForcesDonationsFacts where
  /-- 国家鼓励社会力量发展体育事业。 -/
  encouragesSocialForcesToDevelopSportsCause : FactStatus
  /-- 鼓励对体育事业的捐赠和赞助。 -/
  encouragesDonationsAndSponsorships : FactStatus
  /-- 保障参与主体的合法权益。 -/
  protectsLawfulRightsAndInterestsOfParticipants : FactStatus
  /-- 通过捐赠财产等方式支持体育事业发展依法享受税收优惠等政策。 -/
  supportersEnjoyTaxPreferentialPolicies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78SocialForcesDonations :
    LegalModel (SocialForcesDonationsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定通过捐赠财产等方式支持体育事业发展的依法享受税收优惠等政策。"⟩]
     conclusion := "鼓励社会力量发展体育事业 ∧ 鼓励对体育事业的捐赠和赞助 ∧ 保障参与主体合法权益 ∧ 通过捐赠等方式支持者依法享受税收优惠等政策的，第78条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第78条四要件：社会力量、捐赠赞助、权益保障与税收优惠的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否鼓励社会力量发展体育事业，是否鼓励对体育事业的捐赠和赞助，是否保障参与主体合法权益，是否通过捐赠财产等方式支持体育事业发展依法享受税收优惠等政策。"] },
   fun f =>
     ((f.encouragesSocialForcesToDevelopSportsCause.and
        f.encouragesDonationsAndSponsorships).and
        f.protectsLawfulRightsAndInterestsOfParticipants).and
        f.supportersEnjoyTaxPreferentialPolicies⟩

theorem art78_social_forces_donations_iff (f : SocialForcesDonationsFacts) :
    art78SocialForcesDonations.expected f = .established ↔
      (f.encouragesSocialForcesToDevelopSportsCause = .established ∧
        f.encouragesDonationsAndSponsorships = .established ∧
        f.protectsLawfulRightsAndInterestsOfParticipants = .established ∧
        f.supportersEnjoyTaxPreferentialPolicies = .established) := by
  unfold art78SocialForcesDonations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art78_social_forces_donations_negated_iff (f : SocialForcesDonationsFacts) :
    art78SocialForcesDonations.expected f = .negated ↔
      (f.encouragesSocialForcesToDevelopSportsCause = .negated ∨
        f.encouragesDonationsAndSponsorships = .negated ∨
        f.protectsLawfulRightsAndInterestsOfParticipants = .negated ∨
        f.supportersEnjoyTaxPreferentialPolicies = .negated) := by
  unfold art78SocialForcesDonations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art78_social_forces_donations_edges :
    art78SocialForcesDonations.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art78SocialForcesDonations.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art78SocialForcesDonations.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art78SocialForcesDonations.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art78SocialForcesDonations.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art78SocialForcesDonations.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art78_supporting_provision :
    paragraph2Text.provision.article.base = 78 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art78SocialForcesDonations.reading.source.provision.article.base,
        art78SocialForcesDonations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(78, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SocialForcesDonations
