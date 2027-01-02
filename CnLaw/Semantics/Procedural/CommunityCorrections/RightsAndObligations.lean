import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四条：社区矫正对象的义务与权利保障

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四条：

社区矫正对象应当依法接受社区矫正，服从监督管理。

社区矫正工作应当依法进行，尊重和保障人权。社区矫正对象依法享有的人身权利、财产权利和其他权利不受侵犯，在就业、就学和享受社会保障等方面不受歧视。

本模块核验第4条的三项要求：
第一款：社区矫正对象依法接受社区矫正 ∧ 服从监督管理 → 第4条第一款义务要求满足；
第二款第一句：社区矫正工作依法进行 ∧ 尊重和保障人权 → 第4条第二款工作要求满足；
第二款第二句：社区矫正对象 ∧ 在就业、就学或享受社会保障等方面 ∧ 未受歧视 → 第4条第二款不受歧视要求满足。
“社区矫正对象”“依法接受社区矫正”“服从监督管理”“依法进行”“尊重和保障人权”“歧视”的认定与“人身权利、财产权利和其他权利不受侵犯”的原则宣示，不在本模型。

本模块不认定立法缺陷。“社区矫正对象”“依法接受社区矫正”“服从监督管理”“依法进行”“尊重和保障人权”“受歧视”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.RightsAndObligations

open CnLaw CnLaw.Organization

/-! ## 一、第4条第一款：社区矫正对象的义务 -/

@[legal_model] structure CorrectionObjectObligationFacts where
  /-- 依法接受社区矫正。 -/
  acceptsCommunityCorrectionAccordingToLaw : FactStatus
  /-- 服从监督管理。 -/
  obeysSupervisionManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4ObjectObligations :
    LegalModel (CorrectionObjectObligationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 4 "1"
       "社区矫正对象应当依法接受社区矫正，服从监督管理。"
     methods := [.literal]
     conclusion := "依法接受社区矫正 ∧ 服从监督管理的，第4条第一款社区矫正对象义务要求满足；二要件之一不成立的不满足。"
     scopeNote := "只核第4条第一款“依法接受社区矫正，服从监督管理”的二要件：“依法接受社区矫正”“服从监督管理”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法接受社区矫正，是否服从监督管理。"] },
   fun f =>
     f.acceptsCommunityCorrectionAccordingToLaw.and f.obeysSupervisionManagement⟩

theorem art4_object_obligations_iff (f : CorrectionObjectObligationFacts) :
    art4ObjectObligations.expected f = .established ↔
      f.acceptsCommunityCorrectionAccordingToLaw = .established ∧
        f.obeysSupervisionManagement = .established := by
  unfold art4ObjectObligations
  simp only [FactStatus.and_eq_established_iff]

theorem art4_object_obligations_negated_iff (f : CorrectionObjectObligationFacts) :
    art4ObjectObligations.expected f = .negated ↔
      f.acceptsCommunityCorrectionAccordingToLaw = .negated ∨
        f.obeysSupervisionManagement = .negated := by
  unfold art4ObjectObligations
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_object_obligations_edges :
    art4ObjectObligations.expected ⟨.established, .established⟩ = .established ∧
    art4ObjectObligations.expected ⟨.negated, .established⟩ = .negated ∧
    art4ObjectObligations.expected ⟨.established, .negated⟩ = .negated ∧
    art4ObjectObligations.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第4条第二款第一句：社区矫正工作依法进行、尊重和保障人权 -/

@[legal_model] structure CorrectionWorkRequirementsFacts where
  /-- 社区矫正工作依法进行。 -/
  workConductedAccordingToLaw : FactStatus
  /-- 尊重和保障人权。 -/
  respectsAndProtectsHumanRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4WorkRequirements :
    LegalModel (CorrectionWorkRequirementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 4 "2"
       "社区矫正工作应当依法进行，尊重和保障人权。"
     methods := [.literal]
     conclusion := "社区矫正工作依法进行 ∧ 尊重和保障人权的，第4条第二款第一句工作要求满足；二要件之一不成立的不满足。"
     scopeNote := "只核第4条第二款第一句“依法进行，尊重和保障人权”的二要件：“依法进行”“尊重和保障人权”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正工作是否依法进行，是否尊重和保障人权。"] },
   fun f => f.workConductedAccordingToLaw.and f.respectsAndProtectsHumanRights⟩

theorem art4_work_requirements_iff (f : CorrectionWorkRequirementsFacts) :
    art4WorkRequirements.expected f = .established ↔
      f.workConductedAccordingToLaw = .established ∧
        f.respectsAndProtectsHumanRights = .established := by
  unfold art4WorkRequirements
  simp only [FactStatus.and_eq_established_iff]

theorem art4_work_requirements_negated_iff (f : CorrectionWorkRequirementsFacts) :
    art4WorkRequirements.expected f = .negated ↔
      f.workConductedAccordingToLaw = .negated ∨
        f.respectsAndProtectsHumanRights = .negated := by
  unfold art4WorkRequirements
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_work_requirements_edges :
    art4WorkRequirements.expected ⟨.established, .established⟩ = .established ∧
    art4WorkRequirements.expected ⟨.negated, .established⟩ = .negated ∧
    art4WorkRequirements.expected ⟨.established, .negated⟩ = .negated ∧
    art4WorkRequirements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第4条第二款第二句：在就业、就学和享受社会保障等方面不受歧视 -/

@[legal_model] structure NonDiscriminationFacts where
  /-- 社区矫正对象。 -/
  isCommunityCorrectionSubject : FactStatus
  /-- 在就业、就学或享受社会保障等方面。 -/
  inEmploymentEducationOrSocialSecurity : FactStatus
  /-- 受歧视。 -/
  isDiscriminated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4NonDiscrimination :
    LegalModel (NonDiscriminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 4 "2"
       "在就业、就学和享受社会保障等方面不受歧视。"
     methods := [.literal]
     conclusion := "社区矫正对象 ∧ 在就业、就学或享受社会保障等方面 ∧ 未受歧视的，第4条第二款“不受歧视”要求满足；三要件之一不成立的不满足。"
     scopeNote := "只核第4条第二款“在就业、就学和享受社会保障等方面不受歧视”的要求：“社区矫正对象”“就业、就学和享受社会保障”“受歧视”的认定由外部事实或有权解释核定；权利不受侵犯的宣示不在本模型。"
     externalFacts := ["是否社区矫正对象，是否在就业、就学或享受社会保障等方面，是否受歧视。"] },
   fun f =>
     f.isCommunityCorrectionSubject.and
       (f.inEmploymentEducationOrSocialSecurity.and f.isDiscriminated.not)⟩

theorem art4_non_discrimination_iff (f : NonDiscriminationFacts) :
    art4NonDiscrimination.expected f = .established ↔
      (f.isCommunityCorrectionSubject = .established ∧
        f.inEmploymentEducationOrSocialSecurity = .established ∧
        f.isDiscriminated = .negated) := by
  unfold art4NonDiscrimination
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art4_non_discrimination_negated_iff (f : NonDiscriminationFacts) :
    art4NonDiscrimination.expected f = .negated ↔
      (f.isCommunityCorrectionSubject = .negated ∨
        f.inEmploymentEducationOrSocialSecurity = .negated ∨
        f.isDiscriminated = .established) := by
  unfold art4NonDiscrimination
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art4_non_discrimination_edges :
    art4NonDiscrimination.expected ⟨.established, .established, .negated⟩ = .established ∧
    art4NonDiscrimination.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art4NonDiscrimination.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art4NonDiscrimination.expected ⟨.established, .established, .established⟩ = .negated ∧
    art4NonDiscrimination.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4ObjectObligations.reading.source.provision.article.base,
        art4ObjectObligations.reading.source.provision.paragraph),
      (art4WorkRequirements.reading.source.provision.article.base,
        art4WorkRequirements.reading.source.provision.paragraph),
      (art4NonDiscrimination.reading.source.provision.article.base,
        art4NonDiscrimination.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1"), (4, "2"), (4, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.RightsAndObligations
