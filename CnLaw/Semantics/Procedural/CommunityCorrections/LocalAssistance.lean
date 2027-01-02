import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十二条：居民委员会、村民委员会及有关主体的协助义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十二条：

居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作。

社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好社区矫正工作。

本模块核验第12条的两款：
第一款：居民委员会、村民委员会 ∧ 依法协助社区矫正机构 ∧ 做好社区矫正工作 → 第12条第一款要求成立；
第二款：社区矫正对象的监护人、家庭成员、所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好社区矫正工作 → 第12条第二款要求成立。
“居民委员会、村民委员会”“依法协助”“监护人、家庭成员，所在单位或者就读学校”“协助”的认定，不在本模型。

本模块不认定立法缺陷。上述概念及“做好社区矫正工作”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.LocalAssistance

open CnLaw CnLaw.Organization

/-! ## 一、第12条第一款：居民委员会、村民委员会的协助 -/

@[legal_model] structure ResidentsAssistanceFacts where
  /-- 居民委员会、村民委员会。 -/
  isResidentsOrVillagersCommittee : FactStatus
  /-- 依法协助社区矫正机构。 -/
  assistsCommunityCorrectionInstitutionAccordingToLaw : FactStatus
  /-- 做好社区矫正工作。 -/
  doesCommunityCorrectionWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12ResidentsAssistance :
    LegalModel (ResidentsAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 12 "1"
       "居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会 ∧ 依法协助社区矫正机构 ∧ 做好社区矫正工作的，第12条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第12条第一款“居民委员会、村民委员会依法协助社区矫正机构做好社区矫正工作”的三要件：“居民委员会、村民委员会”“依法协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否居民委员会、村民委员会，是否依法协助社区矫正机构，是否做好社区矫正工作。"] },
   fun f =>
     (f.isResidentsOrVillagersCommittee.and
        f.assistsCommunityCorrectionInstitutionAccordingToLaw).and
       f.doesCommunityCorrectionWork⟩

theorem art12_residents_assistance_iff (f : ResidentsAssistanceFacts) :
    art12ResidentsAssistance.expected f = .established ↔
      (f.isResidentsOrVillagersCommittee = .established ∧
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .established ∧
        f.doesCommunityCorrectionWork = .established) := by
  unfold art12ResidentsAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_residents_assistance_negated_iff (f : ResidentsAssistanceFacts) :
    art12ResidentsAssistance.expected f = .negated ↔
      (f.isResidentsOrVillagersCommittee = .negated ∨
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .negated ∨
        f.doesCommunityCorrectionWork = .negated) := by
  unfold art12ResidentsAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_residents_assistance_edges :
    art12ResidentsAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art12ResidentsAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art12ResidentsAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art12ResidentsAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art12ResidentsAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第12条第二款：监护人、家庭成员、所在单位或就读学校的协助 -/

@[legal_model] structure RelatedPartiesAssistanceFacts where
  /-- 社区矫正对象的监护人、家庭成员，所在单位或者就读学校。 -/
  isGuardianFamilyWorkplaceOrSchool : FactStatus
  /-- 协助社区矫正机构。 -/
  assistsCommunityCorrectionInstitution : FactStatus
  /-- 做好社区矫正工作。 -/
  doesCommunityCorrectionWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12RelatedPartiesAssistance :
    LegalModel (RelatedPartiesAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 12 "2"
       "社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好社区矫正工作。"
     methods := [.literal]
     conclusion := "社区矫正对象的监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好社区矫正工作的，第12条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第12条第二款协助义务的三要件：“监护人、家庭成员，所在单位或者就读学校”“协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正对象的监护人、家庭成员，所在单位或者就读学校，是否协助社区矫正机构，是否做好社区矫正工作。"] },
   fun f =>
     (f.isGuardianFamilyWorkplaceOrSchool.and
        f.assistsCommunityCorrectionInstitution).and
       f.doesCommunityCorrectionWork⟩

theorem art12_related_parties_assistance_iff (f : RelatedPartiesAssistanceFacts) :
    art12RelatedPartiesAssistance.expected f = .established ↔
      (f.isGuardianFamilyWorkplaceOrSchool = .established ∧
        f.assistsCommunityCorrectionInstitution = .established ∧
        f.doesCommunityCorrectionWork = .established) := by
  unfold art12RelatedPartiesAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_related_parties_assistance_negated_iff (f : RelatedPartiesAssistanceFacts) :
    art12RelatedPartiesAssistance.expected f = .negated ↔
      (f.isGuardianFamilyWorkplaceOrSchool = .negated ∨
        f.assistsCommunityCorrectionInstitution = .negated ∨
        f.doesCommunityCorrectionWork = .negated) := by
  unfold art12RelatedPartiesAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_related_parties_assistance_edges :
    art12RelatedPartiesAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art12RelatedPartiesAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art12RelatedPartiesAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art12RelatedPartiesAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art12RelatedPartiesAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12ResidentsAssistance.reading.source.provision.article.base,
        art12ResidentsAssistance.reading.source.provision.paragraph),
      (art12RelatedPartiesAssistance.reading.source.provision.article.base,
        art12RelatedPartiesAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1"), (12, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.LocalAssistance
