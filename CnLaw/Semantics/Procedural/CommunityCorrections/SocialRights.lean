import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十三条：社会救助、社会保险、法律援助与协助义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十三条：

社区矫正对象可以按照国家有关规定申请社会救助、参加社会保险、获得法律援助，社区矫正机构应当给予必要的协助。

本模块核验第43条的两组要件：
权利事项：申请社会救助 ∧ 参加社会保险 ∧ 获得法律援助 ∧ 按照国家有关规定 → 第43条权利事项组合成立；
机构协助：社区矫正对象申请社会救助、参加社会保险、获得法律援助 ∧ 社区矫正机构给予必要的协助 → 第43条机构协助义务成立。
“按照国家有关规定”“社会救助”“社会保险”“法律援助”“必要的协助”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.SocialRights

open CnLaw CnLaw.Organization

/-! ## 一、第43条：社会救助、社会保险、法律援助权利事项 -/

@[legal_model] structure SocialRightsFacts where
  /-- 按照国家有关规定。 -/
  accordingToStateRegulations : FactStatus
  /-- 申请社会救助。 -/
  appliesForSocialAssistance : FactStatus
  /-- 参加社会保险。 -/
  participatesInSocialInsurance : FactStatus
  /-- 获得法律援助。 -/
  obtainsLegalAid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43SocialRights :
    LegalModel (SocialRightsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 43 "1"
       "社区矫正对象可以按照国家有关规定申请社会救助、参加社会保险、获得法律援助"
     methods := [.literal]
     conclusion := "按照国家有关规定 ∧ 申请社会救助 ∧ 参加社会保险 ∧ 获得法律援助的，第43条权利事项组合成立；四要件之一不成立的不成立。"
     scopeNote := "只核第43条权利事项的四要件：“按照国家有关规定”“社会救助”“社会保险”“法律援助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否按照国家有关规定，是否申请社会救助，是否参加社会保险，是否获得法律援助。"] },
   fun f =>
     (((f.accordingToStateRegulations.and f.appliesForSocialAssistance).and
        f.participatesInSocialInsurance).and f.obtainsLegalAid)⟩

theorem art43_social_rights_iff (f : SocialRightsFacts) :
    art43SocialRights.expected f = .established ↔
      (f.accordingToStateRegulations = .established ∧
        f.appliesForSocialAssistance = .established ∧
        f.participatesInSocialInsurance = .established ∧
        f.obtainsLegalAid = .established) := by
  unfold art43SocialRights
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art43_social_rights_negated_iff (f : SocialRightsFacts) :
    art43SocialRights.expected f = .negated ↔
      (f.accordingToStateRegulations = .negated ∨
        f.appliesForSocialAssistance = .negated ∨
        f.participatesInSocialInsurance = .negated ∨
        f.obtainsLegalAid = .negated) := by
  unfold art43SocialRights
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art43_social_rights_edges :
    art43SocialRights.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art43SocialRights.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art43SocialRights.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art43SocialRights.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art43SocialRights.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art43SocialRights.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第43条：社区矫正机构给予必要的协助 -/

@[legal_model] structure InstitutionAssistanceFacts where
  /-- 社区矫正对象申请社会救助、参加社会保险、获得法律援助。 -/
  subjectExercisesSocialRights : FactStatus
  /-- 社区矫正机构给予必要的协助。 -/
  institutionGivesNecessaryAssistance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43InstitutionAssistance :
    LegalModel (InstitutionAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 43 "1"
       "社区矫正机构应当给予必要的协助。"
     methods := [.literal]
     conclusion := "社区矫正对象申请社会救助、参加社会保险、获得法律援助 ∧ 社区矫正机构给予必要的协助的，第43条机构协助义务成立；二要件之一不成立的不成立。"
     scopeNote := "只核第43条机构协助的二要件：“必要的协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否申请社会救助、参加社会保险、获得法律援助，社区矫正机构是否给予必要的协助。"] },
   fun f =>
     f.subjectExercisesSocialRights.and f.institutionGivesNecessaryAssistance⟩

theorem art43_institution_assistance_iff (f : InstitutionAssistanceFacts) :
    art43InstitutionAssistance.expected f = .established ↔
      (f.subjectExercisesSocialRights = .established ∧
        f.institutionGivesNecessaryAssistance = .established) := by
  unfold art43InstitutionAssistance
  simp only [FactStatus.and_eq_established_iff]

theorem art43_institution_assistance_negated_iff (f : InstitutionAssistanceFacts) :
    art43InstitutionAssistance.expected f = .negated ↔
      (f.subjectExercisesSocialRights = .negated ∨
        f.institutionGivesNecessaryAssistance = .negated) := by
  unfold art43InstitutionAssistance
  simp only [FactStatus.and_eq_negated_iff]

theorem art43_institution_assistance_edges :
    art43InstitutionAssistance.expected ⟨.established, .established⟩ = .established ∧
    art43InstitutionAssistance.expected ⟨.negated, .established⟩ = .negated ∧
    art43InstitutionAssistance.expected ⟨.established, .negated⟩ = .negated ∧
    art43InstitutionAssistance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art43SocialRights.reading.source.provision.article.base,
        art43SocialRights.reading.source.provision.paragraph),
      (art43InstitutionAssistance.reading.source.provision.article.base,
        art43InstitutionAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(43, "1"), (43, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.SocialRights
