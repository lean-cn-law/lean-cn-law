import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十六条：群团组织协助与其他社会组织参与

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十六条：

共产主义青年团、妇女联合会、未成年人保护组织应当依法协助社区矫正机构做好未成年人社区矫正工作。

国家鼓励其他未成年人相关社会组织参与未成年人社区矫正工作，依法给予政策支持。

本模块核验第56条的两组要件：
群团组织协助：共产主义青年团、妇女联合会、未成年人保护组织 ∧ 依法协助社区矫正机构 ∧ 做好未成年人社区矫正工作 → 第56条第一款要求成立；
社会组织参与：国家鼓励其他未成年人相关社会组织 ∧ 参与未成年人社区矫正工作 ∧ 依法给予政策支持 → 第56条第二款要求成立。
“共产主义青年团、妇女联合会、未成年人保护组织”“未成年人相关社会组织”“政策支持”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.MinorOrganizations

open CnLaw CnLaw.Organization

/-! ## 一、第56条第一款：群团组织依法协助 -/

@[legal_model] structure OrganizationsAssistanceFacts where
  /-- 共产主义青年团、妇女联合会、未成年人保护组织。 -/
  isLeagueFederationOrMinorProtectionOrganization : FactStatus
  /-- 依法协助社区矫正机构。 -/
  assistsInstitutionAccordingToLaw : FactStatus
  /-- 做好未成年人社区矫正工作。 -/
  doesMinorCommunityCorrectionWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56OrganizationsAssistance :
    LegalModel (OrganizationsAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 56 "1"
       "共产主义青年团、妇女联合会、未成年人保护组织应当依法协助社区矫正机构做好未成年人社区矫正工作。"
     methods := [.literal]
     conclusion := "属于共青团、妇联、未成年人保护组织 ∧ 依法协助社区矫正机构 ∧ 做好未成年人社区矫正工作的，第56条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第56条第一款群团组织协助的三要件：“共产主义青年团、妇女联合会、未成年人保护组织”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否共产主义青年团、妇女联合会、未成年人保护组织，是否依法协助社区矫正机构，是否做好未成年人社区矫正工作。"] },
   fun f =>
     (f.isLeagueFederationOrMinorProtectionOrganization.and
        f.assistsInstitutionAccordingToLaw).and
       f.doesMinorCommunityCorrectionWork⟩

theorem art56_organizations_assistance_iff (f : OrganizationsAssistanceFacts) :
    art56OrganizationsAssistance.expected f = .established ↔
      (f.isLeagueFederationOrMinorProtectionOrganization = .established ∧
        f.assistsInstitutionAccordingToLaw = .established ∧
        f.doesMinorCommunityCorrectionWork = .established) := by
  unfold art56OrganizationsAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art56_organizations_assistance_negated_iff (f : OrganizationsAssistanceFacts) :
    art56OrganizationsAssistance.expected f = .negated ↔
      (f.isLeagueFederationOrMinorProtectionOrganization = .negated ∨
        f.assistsInstitutionAccordingToLaw = .negated ∨
        f.doesMinorCommunityCorrectionWork = .negated) := by
  unfold art56OrganizationsAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art56_organizations_assistance_edges :
    art56OrganizationsAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art56OrganizationsAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art56OrganizationsAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art56OrganizationsAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art56OrganizationsAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第56条第二款：其他未成年人相关社会组织参与 -/

@[legal_model] structure SocialOrganizationsParticipationFacts where
  /-- 国家鼓励其他未成年人相关社会组织。 -/
  stateEncouragesMinorRelatedSocialOrganizations : FactStatus
  /-- 参与未成年人社区矫正工作。 -/
  participatesInMinorCommunityCorrectionWork : FactStatus
  /-- 依法给予政策支持。 -/
  givesPolicySupportAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56SocialOrganizationsParticipation :
    LegalModel (SocialOrganizationsParticipationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 56 "2"
       "国家鼓励其他未成年人相关社会组织参与未成年人社区矫正工作，依法给予政策支持。"
     methods := [.literal]
     conclusion := "国家鼓励其他未成年人相关社会组织 ∧ 参与未成年人社区矫正工作 ∧ 依法给予政策支持的，第56条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第56条第二款社会组织参与的三要件：“其他未成年人相关社会组织”“政策支持”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励其他未成年人相关社会组织，是否参与未成年人社区矫正工作，是否依法给予政策支持。"] },
   fun f =>
     (f.stateEncouragesMinorRelatedSocialOrganizations.and
        f.participatesInMinorCommunityCorrectionWork).and
       f.givesPolicySupportAccordingToLaw⟩

theorem art56_social_organizations_participation_iff
    (f : SocialOrganizationsParticipationFacts) :
    art56SocialOrganizationsParticipation.expected f = .established ↔
      (f.stateEncouragesMinorRelatedSocialOrganizations = .established ∧
        f.participatesInMinorCommunityCorrectionWork = .established ∧
        f.givesPolicySupportAccordingToLaw = .established) := by
  unfold art56SocialOrganizationsParticipation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art56_social_organizations_participation_negated_iff
    (f : SocialOrganizationsParticipationFacts) :
    art56SocialOrganizationsParticipation.expected f = .negated ↔
      (f.stateEncouragesMinorRelatedSocialOrganizations = .negated ∨
        f.participatesInMinorCommunityCorrectionWork = .negated ∨
        f.givesPolicySupportAccordingToLaw = .negated) := by
  unfold art56SocialOrganizationsParticipation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art56_social_organizations_participation_edges :
    art56SocialOrganizationsParticipation.expected ⟨.established, .established, .established⟩ = .established ∧
    art56SocialOrganizationsParticipation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art56SocialOrganizationsParticipation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art56SocialOrganizationsParticipation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art56SocialOrganizationsParticipation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art56OrganizationsAssistance.reading.source.provision.article.base,
        art56OrganizationsAssistance.reading.source.provision.paragraph),
      (art56SocialOrganizationsParticipation.reading.source.provision.article.base,
        art56SocialOrganizationsParticipation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(56, "1"), (56, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.MinorOrganizations
