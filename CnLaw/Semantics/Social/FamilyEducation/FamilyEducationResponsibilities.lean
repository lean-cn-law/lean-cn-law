import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第四条：家庭教育责任主体与支持

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第四条：

未成年人的父母或者其他监护人负责实施家庭教育。

国家和社会为家庭教育提供指导、支持和服务。

国家工作人员应当带头树立良好家风，履行家庭教育责任。

本模块分三款核验第4条：
- 第1款：未成年人的父母或者其他监护人 ∧ 负责实施家庭教育。
- 第2款：国家提供指导支持服务 ∧ 社会提供指导支持服务。
- 第3款：国家工作人员带头树立良好家风 ∧ 履行家庭教育责任。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_028", "2022-01-01", 4, "1"⟩
  quotation := "未成年人的父母或者其他监护人负责实施家庭教育。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_028", "2022-01-01", 4, "2"⟩
  quotation := "国家和社会为家庭教育提供指导、支持和服务。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_028", "2022-01-01", 4, "3"⟩
  quotation := "国家工作人员应当带头树立良好家风，履行家庭教育责任。"

@[legal_model] structure ParentGuardianResponsibilityFacts where
  /-- 未成年人的父母或者其他监护人。 -/
  isParentOrOtherGuardianOfMinor : FactStatus
  /-- 负责实施家庭教育。 -/
  responsibleForImplementingFamilyEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4ParentGuardianResponsibility :
    LegalModel (ParentGuardianResponsibilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人 ∧ 负责实施家庭教育的，第4条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第1款两要件：监护主体与实施家庭教育责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未成年人的父母或者其他监护人，是否负责实施家庭教育。"] },
   fun f =>
     f.isParentOrOtherGuardianOfMinor.and
       f.responsibleForImplementingFamilyEducation⟩

theorem art4_parent_guardian_responsibility_iff (f : ParentGuardianResponsibilityFacts) :
    art4ParentGuardianResponsibility.expected f = .established ↔
      (f.isParentOrOtherGuardianOfMinor = .established ∧
        f.responsibleForImplementingFamilyEducation = .established) := by
  unfold art4ParentGuardianResponsibility
  simp only [FactStatus.and_eq_established_iff]

theorem art4_parent_guardian_responsibility_negated_iff (f : ParentGuardianResponsibilityFacts) :
    art4ParentGuardianResponsibility.expected f = .negated ↔
      (f.isParentOrOtherGuardianOfMinor = .negated ∨
        f.responsibleForImplementingFamilyEducation = .negated) := by
  unfold art4ParentGuardianResponsibility
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_parent_guardian_responsibility_edges :
    art4ParentGuardianResponsibility.expected ⟨.established, .established⟩ = .established ∧
    art4ParentGuardianResponsibility.expected ⟨.negated, .established⟩ = .negated ∧
    art4ParentGuardianResponsibility.expected ⟨.established, .negated⟩ = .negated ∧
    art4ParentGuardianResponsibility.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure StateSocietySupportFacts where
  /-- 国家为家庭教育提供指导、支持和服务。 -/
  stateProvidesGuidanceSupportAndServices : FactStatus
  /-- 社会为家庭教育提供指导、支持和服务。 -/
  societyProvidesGuidanceSupportAndServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4StateSocietySupport :
    LegalModel (StateSocietySupportFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "国家提供指导支持服务 ∧ 社会提供指导支持服务的，第4条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第2款两要件：国家与社会提供指导、支持和服务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家为家庭教育提供指导、支持和服务，是否社会为家庭教育提供指导、支持和服务。"] },
   fun f =>
     f.stateProvidesGuidanceSupportAndServices.and
       f.societyProvidesGuidanceSupportAndServices⟩

theorem art4_state_society_support_iff (f : StateSocietySupportFacts) :
    art4StateSocietySupport.expected f = .established ↔
      (f.stateProvidesGuidanceSupportAndServices = .established ∧
        f.societyProvidesGuidanceSupportAndServices = .established) := by
  unfold art4StateSocietySupport
  simp only [FactStatus.and_eq_established_iff]

theorem art4_state_society_support_negated_iff (f : StateSocietySupportFacts) :
    art4StateSocietySupport.expected f = .negated ↔
      (f.stateProvidesGuidanceSupportAndServices = .negated ∨
        f.societyProvidesGuidanceSupportAndServices = .negated) := by
  unfold art4StateSocietySupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_state_society_support_edges :
    art4StateSocietySupport.expected ⟨.established, .established⟩ = .established ∧
    art4StateSocietySupport.expected ⟨.negated, .established⟩ = .negated ∧
    art4StateSocietySupport.expected ⟨.established, .negated⟩ = .negated ∧
    art4StateSocietySupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure StateStaffLeadingRoleFacts where
  /-- 国家工作人员带头树立良好家风。 -/
  stateStaffLeadInBuildingGoodFamilyTradition : FactStatus
  /-- 履行家庭教育责任。 -/
  performsFamilyEducationResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4StateStaffLeadingRole :
    LegalModel (StateStaffLeadingRoleFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "国家工作人员带头树立良好家风 ∧ 履行家庭教育责任的，第4条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第3款两要件：国家工作人员带头树立家风与履行家庭教育责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家工作人员带头树立良好家风，是否履行家庭教育责任。"] },
   fun f =>
     f.stateStaffLeadInBuildingGoodFamilyTradition.and
       f.performsFamilyEducationResponsibility⟩

theorem art4_state_staff_leading_role_iff (f : StateStaffLeadingRoleFacts) :
    art4StateStaffLeadingRole.expected f = .established ↔
      (f.stateStaffLeadInBuildingGoodFamilyTradition = .established ∧
        f.performsFamilyEducationResponsibility = .established) := by
  unfold art4StateStaffLeadingRole
  simp only [FactStatus.and_eq_established_iff]

theorem art4_state_staff_leading_role_negated_iff (f : StateStaffLeadingRoleFacts) :
    art4StateStaffLeadingRole.expected f = .negated ↔
      (f.stateStaffLeadInBuildingGoodFamilyTradition = .negated ∨
        f.performsFamilyEducationResponsibility = .negated) := by
  unfold art4StateStaffLeadingRole
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_state_staff_leading_role_edges :
    art4StateStaffLeadingRole.expected ⟨.established, .established⟩ = .established ∧
    art4StateStaffLeadingRole.expected ⟨.negated, .established⟩ = .negated ∧
    art4StateStaffLeadingRole.expected ⟨.established, .negated⟩ = .negated ∧
    art4StateStaffLeadingRole.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4ParentGuardianResponsibility.reading.source.provision.article.base,
        art4ParentGuardianResponsibility.reading.source.provision.paragraph),
     (art4StateSocietySupport.reading.source.provision.article.base,
        art4StateSocietySupport.reading.source.provision.paragraph),
     (art4StateStaffLeadingRole.reading.source.provision.article.base,
        art4StateStaffLeadingRole.reading.source.provision.paragraph)] =
      [(4, "1"), (4, "2"), (4, "3")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities
