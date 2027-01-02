import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第六条：国家鼓励支持与地方经费保障、表彰奖励

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第六条：

国家鼓励和支持人民调解工作。县级以上地方人民政府对人民调解工作所需经费应当给予必要的支持和保障，对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。

本模块分句核验第6条：
- 第一句：国家鼓励和支持人民调解工作 → 要求成立。
- 第二句前段：县级以上地方人民政府对人民调解工作所需经费给予必要支持和保障 → 要求成立。
- 第二句后段：对有突出贡献的人民调解委员会和人民调解员按国家规定给予表彰奖励 → 要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding

open CnLaw CnLaw.Organization

@[legal_model] structure EncouragementFacts where
  /-- 国家鼓励和支持人民调解工作。 -/
  stateEncouragesAndSupportsPeopleMediationWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6StateEncouragement :
    LegalModel (EncouragementFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 6 "1"
       "国家鼓励和支持人民调解工作。县级以上地方人民政府对人民调解工作所需经费应当给予必要的支持和保障，对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。"
     methods := [.literal]
     conclusion := "国家鼓励和支持人民调解工作的，第6条第一句要求成立；否则不成立。"
     scopeNote := "只核第6条第一句：国家鼓励支持行为的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持人民调解工作。"] },
   fun f => f.stateEncouragesAndSupportsPeopleMediationWork⟩

theorem art6_state_encouragement_iff (f : EncouragementFacts) :
    art6StateEncouragement.expected f = .established ↔
      f.stateEncouragesAndSupportsPeopleMediationWork = .established := by
  unfold art6StateEncouragement
  rfl

theorem art6_state_encouragement_negated_iff (f : EncouragementFacts) :
    art6StateEncouragement.expected f = .negated ↔
      f.stateEncouragesAndSupportsPeopleMediationWork = .negated := by
  unfold art6StateEncouragement
  rfl

theorem art6_state_encouragement_edges :
    art6StateEncouragement.expected ⟨.established⟩ = .established ∧
    art6StateEncouragement.expected ⟨.negated⟩ = .negated ∧
    art6StateEncouragement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure FundingSupportFacts where
  /-- 县级以上地方人民政府对人民调解工作所需经费给予必要的支持和保障。 -/
  localGovernmentsProvideNecessaryFundingSupportAndGuarantee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6FundingSupport :
    LegalModel (FundingSupportFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 6 "1"
       "国家鼓励和支持人民调解工作。县级以上地方人民政府对人民调解工作所需经费应当给予必要的支持和保障，对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府对人民调解工作所需经费给予必要支持和保障的，第6条第二句前段要求成立；否则不成立。"
     scopeNote := "只核第6条第二句前段：县级以上地方人民政府及所需经费保障的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上地方人民政府是否对人民调解工作所需经费给予必要的支持和保障。"] },
   fun f => f.localGovernmentsProvideNecessaryFundingSupportAndGuarantee⟩

theorem art6_funding_support_iff (f : FundingSupportFacts) :
    art6FundingSupport.expected f = .established ↔
      f.localGovernmentsProvideNecessaryFundingSupportAndGuarantee = .established := by
  unfold art6FundingSupport
  rfl

theorem art6_funding_support_negated_iff (f : FundingSupportFacts) :
    art6FundingSupport.expected f = .negated ↔
      f.localGovernmentsProvideNecessaryFundingSupportAndGuarantee = .negated := by
  unfold art6FundingSupport
  rfl

theorem art6_funding_support_edges :
    art6FundingSupport.expected ⟨.established⟩ = .established ∧
    art6FundingSupport.expected ⟨.negated⟩ = .negated ∧
    art6FundingSupport.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure CommendationFacts where
  /-- 对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。 -/
  outstandingCommitteesAndMediatorsCommendedAndRewardedPerStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Commendation :
    LegalModel (CommendationFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 6 "1"
       "国家鼓励和支持人民调解工作。县级以上地方人民政府对人民调解工作所需经费应当给予必要的支持和保障，对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。"
     methods := [.literal]
     conclusion := "对有突出贡献的人民调解委员会和人民调解员按国家规定给予表彰奖励的，第6条第二句后段要求成立；否则不成立。"
     scopeNote := "只核第6条第二句后段：突出贡献、表彰奖励及国家规定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对有突出贡献的人民调解委员会和人民调解员按照国家规定给予表彰奖励。"] },
   fun f => f.outstandingCommitteesAndMediatorsCommendedAndRewardedPerStateRegulations⟩

theorem art6_commendation_iff (f : CommendationFacts) :
    art6Commendation.expected f = .established ↔
      f.outstandingCommitteesAndMediatorsCommendedAndRewardedPerStateRegulations = .established := by
  unfold art6Commendation
  rfl

theorem art6_commendation_negated_iff (f : CommendationFacts) :
    art6Commendation.expected f = .negated ↔
      f.outstandingCommitteesAndMediatorsCommendedAndRewardedPerStateRegulations = .negated := by
  unfold art6Commendation
  rfl

theorem art6_commendation_edges :
    art6Commendation.expected ⟨.established⟩ = .established ∧
    art6Commendation.expected ⟨.negated⟩ = .negated ∧
    art6Commendation.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6StateEncouragement.reading.source.provision.article.base,
        art6StateEncouragement.reading.source.provision.paragraph),
     (art6FundingSupport.reading.source.provision.article.base,
        art6FundingSupport.reading.source.provision.paragraph),
     (art6Commendation.reading.source.provision.article.base,
        art6Commendation.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "1"), (6, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding
