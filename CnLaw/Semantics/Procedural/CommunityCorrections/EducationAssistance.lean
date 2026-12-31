import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十九条：监护人、家庭成员、所在单位或就读学校协助教育

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十九条：

社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好对社区矫正对象的教育。

本模块核验第39条：社区矫正对象的监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好对社区矫正对象的教育 → 第39条要求成立。
“监护人、家庭成员，所在单位或者就读学校”“协助”“对社区矫正对象的教育”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EducationAssistance

open CnLaw CnLaw.Organization

@[legal_model] structure EducationAssistanceFacts where
  /-- 社区矫正对象的监护人、家庭成员，所在单位或者就读学校。 -/
  isGuardianFamilyWorkplaceOrSchool : FactStatus
  /-- 协助社区矫正机构。 -/
  assistsCommunityCorrectionInstitution : FactStatus
  /-- 做好对社区矫正对象的教育。 -/
  doesEducationForSubject : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39EducationAssistance :
    LegalModel (EducationAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 39 "1"
       "社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好对社区矫正对象的教育。"
     methods := [.literal]
     conclusion := "社区矫正对象的监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好对社区矫正对象的教育 → 第39条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第39条协助教育的三要件：“监护人、家庭成员，所在单位或者就读学校”“协助”“对社区矫正对象的教育”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正对象的监护人、家庭成员，所在单位或者就读学校，是否协助社区矫正机构，是否做好对社区矫正对象的教育。"] },
   fun f =>
     (f.isGuardianFamilyWorkplaceOrSchool.and
        f.assistsCommunityCorrectionInstitution).and
       f.doesEducationForSubject⟩

theorem art39_education_assistance_iff (f : EducationAssistanceFacts) :
    art39EducationAssistance.expected f = .established ↔
      (f.isGuardianFamilyWorkplaceOrSchool = .established ∧
        f.assistsCommunityCorrectionInstitution = .established ∧
        f.doesEducationForSubject = .established) := by
  unfold art39EducationAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art39_education_assistance_negated_iff (f : EducationAssistanceFacts) :
    art39EducationAssistance.expected f = .negated ↔
      (f.isGuardianFamilyWorkplaceOrSchool = .negated ∨
        f.assistsCommunityCorrectionInstitution = .negated ∨
        f.doesEducationForSubject = .negated) := by
  unfold art39EducationAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art39_education_assistance_edges :
    art39EducationAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art39EducationAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art39EducationAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art39EducationAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art39EducationAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art39EducationAssistance.reading.source.provision.article.base,
        art39EducationAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(39, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.EducationAssistance
