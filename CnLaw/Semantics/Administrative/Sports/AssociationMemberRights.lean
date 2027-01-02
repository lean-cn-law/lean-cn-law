import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十六条：单项体育协会维护会员权益

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十六条：

单项体育协会应当依法维护会员的合法权益，积极向有关单位反映会员的意见和建议。

本模块核验第66条：单项体育协会依法维护会员合法权益 ∧ 积极向有关单位反映会员的意见和建议 → 第66条要求成立。
会员权益与意见反映的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AssociationMemberRights

open CnLaw CnLaw.Organization

@[legal_model] structure AssociationMemberRightsFacts where
  /-- 单项体育协会依法维护会员的合法权益。 -/
  safeguardsMembersLawfulRightsAndInterests : FactStatus
  /-- 积极向有关单位反映会员的意见和建议。 -/
  reflectsMembersOpinionsAndSuggestionsToRelevantUnits : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66AssociationMemberRights :
    LegalModel (AssociationMemberRightsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 66 "1"
       "单项体育协会应当依法维护会员的合法权益，积极向有关单位反映会员的意见和建议。"
     methods := [.literal]
     conclusion := "单项体育协会依法维护会员合法权益 ∧ 积极向有关单位反映会员的意见和建议的，第66条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第66条两要件：会员合法权益与意见反映的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单项体育协会依法维护会员合法权益，是否积极向有关单位反映会员的意见和建议。"] },
   fun f =>
     f.safeguardsMembersLawfulRightsAndInterests.and
       f.reflectsMembersOpinionsAndSuggestionsToRelevantUnits⟩

theorem art66_association_member_rights_iff (f : AssociationMemberRightsFacts) :
    art66AssociationMemberRights.expected f = .established ↔
      (f.safeguardsMembersLawfulRightsAndInterests = .established ∧
        f.reflectsMembersOpinionsAndSuggestionsToRelevantUnits = .established) := by
  unfold art66AssociationMemberRights
  simp only [FactStatus.and_eq_established_iff]

theorem art66_association_member_rights_negated_iff (f : AssociationMemberRightsFacts) :
    art66AssociationMemberRights.expected f = .negated ↔
      (f.safeguardsMembersLawfulRightsAndInterests = .negated ∨
        f.reflectsMembersOpinionsAndSuggestionsToRelevantUnits = .negated) := by
  unfold art66AssociationMemberRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art66_association_member_rights_edges :
    art66AssociationMemberRights.expected ⟨.established, .established⟩ = .established ∧
    art66AssociationMemberRights.expected ⟨.negated, .established⟩ = .negated ∧
    art66AssociationMemberRights.expected ⟨.established, .negated⟩ = .negated ∧
    art66AssociationMemberRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art66AssociationMemberRights.reading.source.provision.article.base,
        art66AssociationMemberRights.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(66, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AssociationMemberRights
