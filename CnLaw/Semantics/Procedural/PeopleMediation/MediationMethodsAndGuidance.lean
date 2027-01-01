import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第二十二条：调解方式、听取陈述、讲解疏导与提出解决方案

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第二十二条：

人民调解员根据纠纷的不同情况，可以采取多种方式调解民间纠纷，充分听取当事人的陈述，讲解有关法律、法规和国家政策，耐心疏导，在当事人平等协商、互谅互让的基础上提出纠纷解决方案，帮助当事人自愿达成调解协议。

本模块核验第22条：根据纠纷不同情况采取多种方式 ∧ 充分听取当事人陈述 ∧ 讲解有关法律法规和国家政策 ∧ 耐心疏导 ∧ 在平等协商互谅互让基础上提出解决方案 ∧ 帮助当事人自愿达成调解协议 → 第22条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance

open CnLaw CnLaw.Organization

@[legal_model] structure MediationMethodsAndGuidanceFacts where
  /-- 根据纠纷的不同情况采取多种方式调解民间纠纷。 -/
  adoptsMultipleMethodsAccordingToDispute : FactStatus
  /-- 充分听取当事人的陈述。 -/
  fullyListensToPartiesStatements : FactStatus
  /-- 讲解有关法律、法规和国家政策。 -/
  explainsRelevantLawsRegulationsAndStatePolicies : FactStatus
  /-- 耐心疏导。 -/
  patientlyGuides : FactStatus
  /-- 在当事人平等协商、互谅互让的基础上提出纠纷解决方案。 -/
  proposesSolutionOnEqualConsultationAndMutualAccommodation : FactStatus
  /-- 帮助当事人自愿达成调解协议。 -/
  helpsPartiesVoluntarilyReachMediationAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22MediationMethodsAndGuidance :
    LegalModel (MediationMethodsAndGuidanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 22 "1"
       "人民调解员根据纠纷的不同情况，可以采取多种方式调解民间纠纷，充分听取当事人的陈述，讲解有关法律、法规和国家政策，耐心疏导，在当事人平等协商、互谅互让的基础上提出纠纷解决方案，帮助当事人自愿达成调解协议。"
     methods := [.literal]
     conclusion := "根据纠纷不同情况采取多种方式 ∧ 充分听取陈述 ∧ 讲解法律法规和国家政策 ∧ 耐心疏导 ∧ 在平等协商互谅互让基础上提出解决方案 ∧ 帮助自愿达成调解协议的，第22条要求成立；六项之一不成立的不成立。"
     scopeNote := "只核第22条六项要求：调解方式、听取陈述、讲解疏导、提出方案及帮助自愿达成协议的认定由外部事实或有权解释核定；“可以采取多种方式”为方法裁量，按实际采取方式输入。"
     externalFacts := ["是否根据纠纷不同情况采取多种方式调解民间纠纷，是否充分听取当事人陈述，是否讲解有关法律、法规和国家政策，是否耐心疏导，是否在平等协商互谅互让基础上提出纠纷解决方案，是否帮助当事人自愿达成调解协议。"] },
   fun f =>
     (((((f.adoptsMultipleMethodsAccordingToDispute.and
        f.fullyListensToPartiesStatements).and
        f.explainsRelevantLawsRegulationsAndStatePolicies).and
        f.patientlyGuides).and
        f.proposesSolutionOnEqualConsultationAndMutualAccommodation).and
        f.helpsPartiesVoluntarilyReachMediationAgreement)⟩

theorem art22_mediation_methods_and_guidance_iff (f : MediationMethodsAndGuidanceFacts) :
    art22MediationMethodsAndGuidance.expected f = .established ↔
      (f.adoptsMultipleMethodsAccordingToDispute = .established ∧
        f.fullyListensToPartiesStatements = .established ∧
        f.explainsRelevantLawsRegulationsAndStatePolicies = .established ∧
        f.patientlyGuides = .established ∧
        f.proposesSolutionOnEqualConsultationAndMutualAccommodation = .established ∧
        f.helpsPartiesVoluntarilyReachMediationAgreement = .established) := by
  unfold art22MediationMethodsAndGuidance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_mediation_methods_and_guidance_negated_iff (f : MediationMethodsAndGuidanceFacts) :
    art22MediationMethodsAndGuidance.expected f = .negated ↔
      (f.adoptsMultipleMethodsAccordingToDispute = .negated ∨
        f.fullyListensToPartiesStatements = .negated ∨
        f.explainsRelevantLawsRegulationsAndStatePolicies = .negated ∨
        f.patientlyGuides = .negated ∨
        f.proposesSolutionOnEqualConsultationAndMutualAccommodation = .negated ∨
        f.helpsPartiesVoluntarilyReachMediationAgreement = .negated) := by
  unfold art22MediationMethodsAndGuidance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_mediation_methods_and_guidance_edges :
    art22MediationMethodsAndGuidance.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art22MediationMethodsAndGuidance.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art22MediationMethodsAndGuidance.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22MediationMethodsAndGuidance.reading.source.provision.article.base,
        art22MediationMethodsAndGuidance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance
