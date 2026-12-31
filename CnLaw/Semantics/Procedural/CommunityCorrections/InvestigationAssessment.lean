import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十八条：调查评估与协助义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十八条：

社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。居民委员会、村民委员会等组织应当提供必要的协助。

本模块核验第18条的两项规则：
第一句：社区矫正决定机关根据需要 ∧ 委托社区矫正机构或者有关社会组织 ∧ 对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估 → 第18条调查评估委托要求成立；
第二句：居民委员会、村民委员会等组织 → 应当提供必要的协助（协助义务适用对象成立）。
“社区矫正决定机关”“社区矫正机构或者有关社会组织”“社会危险性和对所居住社区的影响”“必要的协助”的认定与调查评估的具体实施，不在本模型。

本模块不认定立法缺陷。“社区矫正决定机关”“社区矫正机构或者有关社会组织”“社会危险性和对所居住社区的影响”“必要的协助”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.InvestigationAssessment

open CnLaw CnLaw.Organization

/-! ## 一、第18条第一句：社区矫正决定机关委托调查评估 -/

@[legal_model] structure InvestigationAssessmentFacts where
  /-- 根据需要。 -/
  asNeeded : FactStatus
  /-- 委托社区矫正机构或者有关社会组织。 -/
  entrustsCommunityCorrectionInstitutionOrSocialOrganization : FactStatus
  /-- 对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估。 -/
  investigatesSocialDangerAndCommunityImpact : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18InvestigationAssessment :
    LegalModel (InvestigationAssessmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 18 "1"
       "社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。"
     methods := [.literal]
     conclusion := "根据需要 ∧ 委托社区矫正机构或者有关社会组织 ∧ 对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估的，第18条调查评估委托要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第18条第一句“根据需要，可以委托……进行调查评估”的三要件：“社区矫正决定机关”“社区矫正机构或者有关社会组织”“社会危险性和对所居住社区的影响”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据需要，是否委托社区矫正机构或者有关社会组织，是否对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估。"] },
   fun f =>
     (f.asNeeded.and f.entrustsCommunityCorrectionInstitutionOrSocialOrganization).and
       f.investigatesSocialDangerAndCommunityImpact⟩

theorem art18_investigation_assessment_iff (f : InvestigationAssessmentFacts) :
    art18InvestigationAssessment.expected f = .established ↔
      (f.asNeeded = .established ∧
        f.entrustsCommunityCorrectionInstitutionOrSocialOrganization = .established ∧
        f.investigatesSocialDangerAndCommunityImpact = .established) := by
  unfold art18InvestigationAssessment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_investigation_assessment_negated_iff (f : InvestigationAssessmentFacts) :
    art18InvestigationAssessment.expected f = .negated ↔
      (f.asNeeded = .negated ∨
        f.entrustsCommunityCorrectionInstitutionOrSocialOrganization = .negated ∨
        f.investigatesSocialDangerAndCommunityImpact = .negated) := by
  unfold art18InvestigationAssessment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_investigation_assessment_edges :
    art18InvestigationAssessment.expected ⟨.established, .established, .established⟩ = .established ∧
    art18InvestigationAssessment.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18InvestigationAssessment.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18InvestigationAssessment.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18InvestigationAssessment.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art18InvestigationAssessment.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第18条第二句：居民委员会、村民委员会等组织的协助义务 -/

@[legal_model] structure AssistanceObligationFacts where
  /-- 居民委员会、村民委员会等组织。 -/
  isResidentsOrVillagersCommitteeOrOtherOrganization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18AssistanceObligation :
    LegalModel (AssistanceObligationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 18 "1"
       "居民委员会、村民委员会等组织应当提供必要的协助。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会等组织的，第18条第二句应当提供必要的协助的适用对象成立；否则不适用。"
     scopeNote := "只核第18条第二句“居民委员会、村民委员会等组织应当提供必要的协助”的适用对象：“居民委员会、村民委员会等组织”“必要的协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否居民委员会、村民委员会等组织。"] },
   fun f => f.isResidentsOrVillagersCommitteeOrOtherOrganization⟩

theorem art18_assistance_obligation_iff (f : AssistanceObligationFacts) :
    art18AssistanceObligation.expected f = .established ↔
      f.isResidentsOrVillagersCommitteeOrOtherOrganization = .established := by
  unfold art18AssistanceObligation
  rfl

theorem art18_assistance_obligation_negated_iff (f : AssistanceObligationFacts) :
    art18AssistanceObligation.expected f = .negated ↔
      f.isResidentsOrVillagersCommitteeOrOtherOrganization = .negated := by
  unfold art18AssistanceObligation
  rfl

theorem art18_assistance_obligation_edges :
    art18AssistanceObligation.expected ⟨.established⟩ = .established ∧
    art18AssistanceObligation.expected ⟨.negated⟩ = .negated ∧
    art18AssistanceObligation.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18InvestigationAssessment.reading.source.provision.article.base,
        art18InvestigationAssessment.reading.source.provision.paragraph),
      (art18AssistanceObligation.reading.source.provision.article.base,
        art18AssistanceObligation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1"), (18, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.InvestigationAssessment
