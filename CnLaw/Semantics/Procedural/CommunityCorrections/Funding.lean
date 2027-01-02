import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第六条：社区矫正经费保障

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六条：

各级人民政府应当将社区矫正经费列入本级政府预算。

居民委员会、村民委员会和其他社会组织依法协助社区矫正机构开展工作所需的经费应当按照规定列入社区矫正机构本级政府预算。

本模块核验第6条的两款：
第一款：各级人民政府 ∧ 将社区矫正经费列入本级政府预算 → 第6条第一款要求成立；
第二款：居民委员会、村民委员会和其他社会组织 ∧ 依法协助社区矫正机构开展工作 ∧ 所需经费按照规定列入社区矫正机构本级政府预算 → 第6条第二款要求成立。
“各级人民政府”“社区矫正经费”“本级政府预算”“依法协助社区矫正机构开展工作”“按照规定”的认定，不在本模型。

本模块不认定立法缺陷。“各级人民政府”“社区矫正经费”“本级政府预算”“依法协助社区矫正机构开展工作”“按照规定”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.Funding

open CnLaw CnLaw.Organization

/-! ## 一、第6条第一款：社区矫正经费列入本级政府预算 -/

@[legal_model] structure FundingBudgetFacts where
  /-- 各级人民政府。 -/
  isGovernmentAtEachLevel : FactStatus
  /-- 将社区矫正经费列入本级政府预算。 -/
  includesCommunityCorrectionFundsInBudget : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6BudgetInclusion :
    LegalModel (FundingBudgetFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 6 "1"
       "各级人民政府应当将社区矫正经费列入本级政府预算。"
     methods := [.literal]
     conclusion := "各级人民政府 ∧ 将社区矫正经费列入本级政府预算的，第6条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第6条第一款“各级人民政府”“社区矫正经费”“本级政府预算”的二要件：“各级人民政府”“社区矫正经费”“本级政府预算”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否各级人民政府，是否将社区矫正经费列入本级政府预算。"] },
   fun f =>
     f.isGovernmentAtEachLevel.and f.includesCommunityCorrectionFundsInBudget⟩

theorem art6_budget_inclusion_iff (f : FundingBudgetFacts) :
    art6BudgetInclusion.expected f = .established ↔
      (f.isGovernmentAtEachLevel = .established ∧
        f.includesCommunityCorrectionFundsInBudget = .established) := by
  unfold art6BudgetInclusion
  simp only [FactStatus.and_eq_established_iff]

theorem art6_budget_inclusion_negated_iff (f : FundingBudgetFacts) :
    art6BudgetInclusion.expected f = .negated ↔
      (f.isGovernmentAtEachLevel = .negated ∨
        f.includesCommunityCorrectionFundsInBudget = .negated) := by
  unfold art6BudgetInclusion
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_budget_inclusion_edges :
    art6BudgetInclusion.expected ⟨.established, .established⟩ = .established ∧
    art6BudgetInclusion.expected ⟨.negated, .established⟩ = .negated ∧
    art6BudgetInclusion.expected ⟨.established, .negated⟩ = .negated ∧
    art6BudgetInclusion.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第6条第二款：协助经费列入社区矫正机构本级政府预算 -/

@[legal_model] structure AssistanceFundingFacts where
  /-- 居民委员会、村民委员会和其他社会组织。 -/
  isResidentsOrVillagersCommitteeOrOtherSocialOrganization : FactStatus
  /-- 依法协助社区矫正机构开展工作。 -/
  assistsCommunityCorrectionInstitutionAccordingToLaw : FactStatus
  /-- 所需经费按照规定列入社区矫正机构本级政府预算。 -/
  necessaryFundsListedInBudget : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6AssistanceFunding :
    LegalModel (AssistanceFundingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 6 "2"
       "居民委员会、村民委员会和其他社会组织依法协助社区矫正机构开展工作所需的经费应当按照规定列入社区矫正机构本级政府预算。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会和其他社会组织 ∧ 依法协助社区矫正机构开展工作 ∧ 所需经费按照规定列入社区矫正机构本级政府预算的，第6条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第6条第二款协助经费预算的三要件：“依法协助社区矫正机构开展工作”“按照规定”“社区矫正机构本级政府预算”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否居民委员会、村民委员会和其他社会组织，是否依法协助社区矫正机构开展工作，是否将所需经费按照规定列入社区矫正机构本级政府预算。"] },
   fun f =>
     (f.isResidentsOrVillagersCommitteeOrOtherSocialOrganization.and
        f.assistsCommunityCorrectionInstitutionAccordingToLaw).and
       f.necessaryFundsListedInBudget⟩

theorem art6_assistance_funding_iff (f : AssistanceFundingFacts) :
    art6AssistanceFunding.expected f = .established ↔
      (f.isResidentsOrVillagersCommitteeOrOtherSocialOrganization = .established ∧
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .established ∧
        f.necessaryFundsListedInBudget = .established) := by
  unfold art6AssistanceFunding
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_assistance_funding_negated_iff (f : AssistanceFundingFacts) :
    art6AssistanceFunding.expected f = .negated ↔
      (f.isResidentsOrVillagersCommitteeOrOtherSocialOrganization = .negated ∨
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .negated ∨
        f.necessaryFundsListedInBudget = .negated) := by
  unfold art6AssistanceFunding
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_assistance_funding_edges :
    art6AssistanceFunding.expected ⟨.established, .established, .established⟩ = .established ∧
    art6AssistanceFunding.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6AssistanceFunding.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6AssistanceFunding.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6AssistanceFunding.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6BudgetInclusion.reading.source.provision.article.base,
        art6BudgetInclusion.reading.source.provision.paragraph),
      (art6AssistanceFunding.reading.source.provision.article.base,
        art6AssistanceFunding.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(6, "1"), (6, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.Funding
