import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第十二条：村民委员会、居民委员会和企业事业单位提供办公条件与工作经费

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第十二条：

村民委员会、居民委员会和企业事业单位应当为人民调解委员会开展工作提供办公条件和必要的工作经费。

本模块核验第12条：村民委员会、居民委员会或企业事业单位为人民调解委员会开展工作提供办公条件 ∧ 提供必要的工作经费 → 第12条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding

open CnLaw CnLaw.Organization

@[legal_model] structure OfficeConditionsAndFundingFacts where
  /-- 村民委员会、居民委员会或者企业事业单位为人民调解委员会开展工作提供办公条件。 -/
  providesOfficeConditionsForMediationWork : FactStatus
  /-- 提供必要的工作经费。 -/
  providesNecessaryWorkFunding : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12OfficeConditionsAndFunding :
    LegalModel (OfficeConditionsAndFundingFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 12 "1"
       "村民委员会、居民委员会和企业事业单位应当为人民调解委员会开展工作提供办公条件和必要的工作经费。"
     methods := [.literal]
     conclusion := "村民委员会、居民委员会或企业事业单位为人民调解委员会开展工作提供办公条件 ∧ 提供必要工作经费的，第12条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第12条两要件：提供主体、办公条件及必要工作经费的认定由外部事实或有权解释核定。"
     externalFacts := ["村民委员会、居民委员会或者企业事业单位是否为人民调解委员会开展工作提供办公条件，是否提供必要的工作经费。"] },
   fun f =>
     f.providesOfficeConditionsForMediationWork.and
       f.providesNecessaryWorkFunding⟩

theorem art12_office_conditions_and_funding_iff (f : OfficeConditionsAndFundingFacts) :
    art12OfficeConditionsAndFunding.expected f = .established ↔
      (f.providesOfficeConditionsForMediationWork = .established ∧
        f.providesNecessaryWorkFunding = .established) := by
  unfold art12OfficeConditionsAndFunding
  simp only [FactStatus.and_eq_established_iff]

theorem art12_office_conditions_and_funding_negated_iff (f : OfficeConditionsAndFundingFacts) :
    art12OfficeConditionsAndFunding.expected f = .negated ↔
      (f.providesOfficeConditionsForMediationWork = .negated ∨
        f.providesNecessaryWorkFunding = .negated) := by
  unfold art12OfficeConditionsAndFunding
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_office_conditions_and_funding_edges :
    art12OfficeConditionsAndFunding.expected ⟨.established, .established⟩ = .established ∧
    art12OfficeConditionsAndFunding.expected ⟨.negated, .established⟩ = .negated ∧
    art12OfficeConditionsAndFunding.expected ⟨.established, .negated⟩ = .negated ∧
    art12OfficeConditionsAndFunding.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12OfficeConditionsAndFunding.reading.source.provision.article.base,
        art12OfficeConditionsAndFunding.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding
