import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十五条：矫正小组的确定、组成与女性成员要求

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十五条：

社区矫正机构应当根据社区矫正对象的情况，为其确定矫正小组，负责落实相应的矫正方案。

根据需要，矫正小组可以由司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等组成。社区矫正对象为女性的，矫正小组中应有女性成员。

本模块核验第25条的三组要件：
确定矫正小组：根据社区矫正对象的情况 ∧ 为其确定矫正小组 ∧ 负责落实相应的矫正方案 → 第25条第一款要求成立；
组成资格：根据需要 ∧ 属于司法所、居民委员会、村民委员会的人员、监护人、家庭成员、所在单位或者就读学校的人员以及社会工作者、志愿者等 → 第25条第二款第一句组成资格成立；
女性成员要求：社区矫正对象为女性 ∧ 矫正小组中有女性成员 → 第25条第二款第二句要求成立。
“社区矫正对象的情况”“矫正小组”“根据需要”“组成人员范围”“女性成员”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.CorrectionGroup

open CnLaw CnLaw.Organization

/-! ## 一、第25条第一款：确定矫正小组并负责落实方案 -/

@[legal_model] structure CorrectionGroupFacts where
  /-- 根据社区矫正对象的情况。 -/
  basedOnSubjectCircumstances : FactStatus
  /-- 为其确定矫正小组。 -/
  determinesCorrectionGroup : FactStatus
  /-- 负责落实相应的矫正方案。 -/
  groupResponsibleForImplementingPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25CorrectionGroup :
    LegalModel (CorrectionGroupFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 25 "1"
       "社区矫正机构应当根据社区矫正对象的情况，为其确定矫正小组，负责落实相应的矫正方案。"
     methods := [.literal]
     conclusion := "根据社区矫正对象的情况 ∧ 为其确定矫正小组 ∧ 负责落实相应的矫正方案的，第25条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第25条第一款确定矫正小组的三要件：“社区矫正对象的情况”“矫正小组”“相应的矫正方案”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据社区矫正对象的情况，是否为其确定矫正小组，是否负责落实相应的矫正方案。"] },
   fun f =>
     (f.basedOnSubjectCircumstances.and f.determinesCorrectionGroup).and
       f.groupResponsibleForImplementingPlan⟩

theorem art25_correction_group_iff (f : CorrectionGroupFacts) :
    art25CorrectionGroup.expected f = .established ↔
      (f.basedOnSubjectCircumstances = .established ∧
        f.determinesCorrectionGroup = .established ∧
        f.groupResponsibleForImplementingPlan = .established) := by
  unfold art25CorrectionGroup
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_correction_group_negated_iff (f : CorrectionGroupFacts) :
    art25CorrectionGroup.expected f = .negated ↔
      (f.basedOnSubjectCircumstances = .negated ∨
        f.determinesCorrectionGroup = .negated ∨
        f.groupResponsibleForImplementingPlan = .negated) := by
  unfold art25CorrectionGroup
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_correction_group_edges :
    art25CorrectionGroup.expected ⟨.established, .established, .established⟩ = .established ∧
    art25CorrectionGroup.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art25CorrectionGroup.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art25CorrectionGroup.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art25CorrectionGroup.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第25条第二款第一句：矫正小组的组成人员范围 -/

@[legal_model] structure GroupCompositionFacts where
  /-- 根据需要。 -/
  asNeeded : FactStatus
  /-- 属于司法所、居民委员会、村民委员会的人员，监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等。 -/
  isEligibleMember : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25GroupComposition :
    LegalModel (GroupCompositionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 25 "2"
       "根据需要，矫正小组可以由司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等组成。"
     methods := [.literal]
     conclusion := "根据需要 ∧ 属于司法所、居民委员会、村民委员会的人员、监护人、家庭成员、所在单位或者就读学校的人员以及社会工作者、志愿者等的，第25条第二款第一句组成资格成立；二要件之一不成立的不成立。"
     scopeNote := "只核第25条第二款第一句矫正小组组成资格的二要件：“根据需要”“组成人员范围”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据需要，是否属于司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等。"] },
   fun f => f.asNeeded.and f.isEligibleMember⟩

theorem art25_group_composition_iff (f : GroupCompositionFacts) :
    art25GroupComposition.expected f = .established ↔
      (f.asNeeded = .established ∧ f.isEligibleMember = .established) := by
  unfold art25GroupComposition
  simp only [FactStatus.and_eq_established_iff]

theorem art25_group_composition_negated_iff (f : GroupCompositionFacts) :
    art25GroupComposition.expected f = .negated ↔
      (f.asNeeded = .negated ∨ f.isEligibleMember = .negated) := by
  unfold art25GroupComposition
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_group_composition_edges :
    art25GroupComposition.expected ⟨.established, .established⟩ = .established ∧
    art25GroupComposition.expected ⟨.negated, .established⟩ = .negated ∧
    art25GroupComposition.expected ⟨.established, .negated⟩ = .negated ∧
    art25GroupComposition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第25条第二款第二句：女性成员要求 -/

@[legal_model] structure FemaleMemberFacts where
  /-- 社区矫正对象为女性。 -/
  subjectIsFemale : FactStatus
  /-- 矫正小组中有女性成员。 -/
  groupHasFemaleMember : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25FemaleMemberRequirement :
    LegalModel (FemaleMemberFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 25 "2"
       "社区矫正对象为女性的，矫正小组中应有女性成员。"
     methods := [.literal]
     conclusion := "社区矫正对象为女性 ∧ 矫正小组中有女性成员的，第25条第二款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第25条第二款第二句“社区矫正对象为女性的，矫正小组中应有女性成员”的二要件：“女性”“女性成员”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否为女性，矫正小组中是否有女性成员。"] },
   fun f => f.subjectIsFemale.and f.groupHasFemaleMember⟩

theorem art25_female_member_requirement_iff (f : FemaleMemberFacts) :
    art25FemaleMemberRequirement.expected f = .established ↔
      (f.subjectIsFemale = .established ∧
        f.groupHasFemaleMember = .established) := by
  unfold art25FemaleMemberRequirement
  simp only [FactStatus.and_eq_established_iff]

theorem art25_female_member_requirement_negated_iff (f : FemaleMemberFacts) :
    art25FemaleMemberRequirement.expected f = .negated ↔
      (f.subjectIsFemale = .negated ∨ f.groupHasFemaleMember = .negated) := by
  unfold art25FemaleMemberRequirement
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_female_member_requirement_edges :
    art25FemaleMemberRequirement.expected ⟨.established, .established⟩ = .established ∧
    art25FemaleMemberRequirement.expected ⟨.negated, .established⟩ = .negated ∧
    art25FemaleMemberRequirement.expected ⟨.established, .negated⟩ = .negated ∧
    art25FemaleMemberRequirement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25CorrectionGroup.reading.source.provision.article.base,
        art25CorrectionGroup.reading.source.provision.paragraph),
      (art25GroupComposition.reading.source.provision.article.base,
        art25GroupComposition.reading.source.provision.paragraph),
      (art25FemaleMemberRequirement.reading.source.provision.article.base,
        art25FemaleMemberRequirement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1"), (25, "2"), (25, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.CorrectionGroup
