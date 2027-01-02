import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十九条：再保险中的禁止性规则

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十九条：

再保险接受人不得向原保险的投保人要求支付保险费。

原保险的被保险人或者受益人不得向再保险接受人提出赔偿或者给付保险金的请求。

再保险分出人不得以再保险接受人未履行再保险责任为由，拒绝履行或者迟延履行其原保险责任。

本模块分款核验第29条禁止性规则：
- 第1款：不得向原保险投保人要求支付保险费。
- 第2款：不得向再保险接受人提出赔偿或者给付保险金请求。
- 第3款：不得以再保险接受人未履行再保险责任为由拒绝履行或者迟延履行原保险责任。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions

open CnLaw CnLaw.Organization

@[legal_model] structure ReinsurerPremiumDemandFacts where
  /-- 再保险接受人向原保险的投保人要求支付保险费。 -/
  reinsurerDemandsPremiumFromOriginalPolicyholder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29ReinsurerPremiumDemand :
    LegalModel (ReinsurerPremiumDemandFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_010", "2015-04-24"⟩ 29 "1"
       "再保险接受人不得向原保险的投保人要求支付保险费。"
     methods := [.literal]
     conclusion := "再保险接受人不存在向原保险投保人要求支付保险费行为的，第29条第1款要求成立；存在该行为的，不成立。"
     scopeNote := "只核第29条第1款禁止性规则：要求支付保险费行为的认定由外部事实或有权解释核定。"
     externalFacts := ["再保险接受人是否向原保险的投保人要求支付保险费。"] },
   fun f => f.reinsurerDemandsPremiumFromOriginalPolicyholder.not⟩

theorem art29_reinsurer_premium_demand_iff (f : ReinsurerPremiumDemandFacts) :
    art29ReinsurerPremiumDemand.expected f = .established ↔
      f.reinsurerDemandsPremiumFromOriginalPolicyholder = .negated := by
  unfold art29ReinsurerPremiumDemand
  simp only [FactStatus.not_eq_established_iff]

theorem art29_reinsurer_premium_demand_negated_iff (f : ReinsurerPremiumDemandFacts) :
    art29ReinsurerPremiumDemand.expected f = .negated ↔
      f.reinsurerDemandsPremiumFromOriginalPolicyholder = .established := by
  unfold art29ReinsurerPremiumDemand
  simp only [FactStatus.not_eq_negated_iff]

theorem art29_reinsurer_premium_demand_edges :
    art29ReinsurerPremiumDemand.expected ⟨.negated⟩ = .established ∧
    art29ReinsurerPremiumDemand.expected ⟨.established⟩ = .negated ∧
    art29ReinsurerPremiumDemand.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ClaimAgainstReinsurerFacts where
  /-- 原保险的被保险人或者受益人向再保险接受人提出赔偿或者给付保险金请求。 -/
  originalInsuredClaimsAgainstReinsurer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29ClaimAgainstReinsurer :
    LegalModel (ClaimAgainstReinsurerFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_010", "2015-04-24"⟩ 29 "2"
       "原保险的被保险人或者受益人不得向再保险接受人提出赔偿或者给付保险金的请求。"
     methods := [.literal]
     conclusion := "原保险的被保险人或者受益人不存在向再保险接受人提出赔偿或者给付保险金请求行为的，第29条第2款要求成立；存在该行为的，不成立。"
     scopeNote := "只核第29条第2款禁止性规则：向再保险接受人提出请求行为的认定由外部事实或有权解释核定。"
     externalFacts := ["原保险的被保险人或者受益人是否向再保险接受人提出赔偿或者给付保险金的请求。"] },
   fun f => f.originalInsuredClaimsAgainstReinsurer.not⟩

theorem art29_claim_against_reinsurer_iff (f : ClaimAgainstReinsurerFacts) :
    art29ClaimAgainstReinsurer.expected f = .established ↔
      f.originalInsuredClaimsAgainstReinsurer = .negated := by
  unfold art29ClaimAgainstReinsurer
  simp only [FactStatus.not_eq_established_iff]

theorem art29_claim_against_reinsurer_negated_iff (f : ClaimAgainstReinsurerFacts) :
    art29ClaimAgainstReinsurer.expected f = .negated ↔
      f.originalInsuredClaimsAgainstReinsurer = .established := by
  unfold art29ClaimAgainstReinsurer
  simp only [FactStatus.not_eq_negated_iff]

theorem art29_claim_against_reinsurer_edges :
    art29ClaimAgainstReinsurer.expected ⟨.negated⟩ = .established ∧
    art29ClaimAgainstReinsurer.expected ⟨.established⟩ = .negated ∧
    art29ClaimAgainstReinsurer.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure CedingInsurerRefusalFacts where
  /-- 再保险接受人未履行再保险责任。 -/
  reinsurerFailsReinsuranceObligations : FactStatus
  /-- 再保险分出人拒绝履行或者迟延履行其原保险责任。 -/
  cedingInsurerRefusesOrDelaysOriginalLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29CedingInsurerRefusal :
    LegalModel (CedingInsurerRefusalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_010", "2015-04-24"⟩ 29 "3"
       "再保险分出人不得以再保险接受人未履行再保险责任为由，拒绝履行或者迟延履行其原保险责任。"
     methods := [.literal]
     conclusion := "不存在（再保险接受人未履行再保险责任 ∧ 再保险分出人拒绝履行或者迟延履行原保险责任）的，第29条第3款要求成立；两者同时存在的，不成立。"
     scopeNote := "只核第29条第3款禁止性规则：再保险接受人未履行及分出人拒绝或迟延的认定由外部事实或有权解释核定。"
     externalFacts := ["再保险接受人是否未履行再保险责任，再保险分出人是否以该未履行为由拒绝履行或者迟延履行其原保险责任。"] },
   fun f =>
     (f.reinsurerFailsReinsuranceObligations.and
       f.cedingInsurerRefusesOrDelaysOriginalLiability).not⟩

theorem art29_ceding_insurer_refusal_iff (f : CedingInsurerRefusalFacts) :
    art29CedingInsurerRefusal.expected f = .established ↔
      (f.reinsurerFailsReinsuranceObligations = .negated ∨
        f.cedingInsurerRefusesOrDelaysOriginalLiability = .negated) := by
  unfold art29CedingInsurerRefusal
  simp only [FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art29_ceding_insurer_refusal_negated_iff (f : CedingInsurerRefusalFacts) :
    art29CedingInsurerRefusal.expected f = .negated ↔
      (f.reinsurerFailsReinsuranceObligations = .established ∧
        f.cedingInsurerRefusesOrDelaysOriginalLiability = .established) := by
  unfold art29CedingInsurerRefusal
  simp only [FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem art29_ceding_insurer_refusal_edges :
    art29CedingInsurerRefusal.expected ⟨.negated, .established⟩ = .established ∧
    art29CedingInsurerRefusal.expected ⟨.established, .negated⟩ = .established ∧
    art29CedingInsurerRefusal.expected ⟨.established, .established⟩ = .negated ∧
    art29CedingInsurerRefusal.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29ReinsurerPremiumDemand.reading.source.provision.article.base,
        art29ReinsurerPremiumDemand.reading.source.provision.paragraph),
     (art29ClaimAgainstReinsurer.reading.source.provision.article.base,
        art29ClaimAgainstReinsurer.reading.source.provision.paragraph),
     (art29CedingInsurerRefusal.reading.source.provision.article.base,
        art29CedingInsurerRefusal.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "2"), (29, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions
