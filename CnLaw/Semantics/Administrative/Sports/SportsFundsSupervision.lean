import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十九条：体育资金管理与禁止侵占挪用

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十九条：

国家有关部门应当加强对体育资金的管理，任何单位和个人不得侵占、挪用、截留、克扣、私分体育资金。

本模块核验第79条：国家有关部门加强对体育资金的管理 ∧ 不存在任何单位和个人侵占、挪用、截留、克扣、私分体育资金 → 第79条要求成立。
资金管理与禁止行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure SportsFundsSupervisionFacts where
  /-- 国家有关部门加强对体育资金的管理。 -/
  relevantDepartmentsStrengthenManagementOfSportsFunds : FactStatus
  /-- 不存在任何单位和个人侵占、挪用、截留、克扣、私分体育资金。 -/
  noEmbezzlementDiversionWithholdingDeductionOrPrivateDistribution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79SportsFundsSupervision :
    LegalModel (SportsFundsSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 79 "1"
       "国家有关部门应当加强对体育资金的管理，任何单位和个人不得侵占、挪用、截留、克扣、私分体育资金。"
     methods := [.literal]
     conclusion := "国家有关部门加强对体育资金的管理 ∧ 不存在任何单位和个人侵占、挪用、截留、克扣、私分体育资金的，第79条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第79条两要件：资金管理与禁止行为以“未发生”的事实入参；侵占、挪用、截留、克扣、私分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家有关部门加强对体育资金的管理，是否不存在任何单位和个人侵占、挪用、截留、克扣、私分体育资金。"] },
   fun f =>
     f.relevantDepartmentsStrengthenManagementOfSportsFunds.and
       f.noEmbezzlementDiversionWithholdingDeductionOrPrivateDistribution⟩

theorem art79_sports_funds_supervision_iff (f : SportsFundsSupervisionFacts) :
    art79SportsFundsSupervision.expected f = .established ↔
      (f.relevantDepartmentsStrengthenManagementOfSportsFunds = .established ∧
        f.noEmbezzlementDiversionWithholdingDeductionOrPrivateDistribution = .established) := by
  unfold art79SportsFundsSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art79_sports_funds_supervision_negated_iff (f : SportsFundsSupervisionFacts) :
    art79SportsFundsSupervision.expected f = .negated ↔
      (f.relevantDepartmentsStrengthenManagementOfSportsFunds = .negated ∨
        f.noEmbezzlementDiversionWithholdingDeductionOrPrivateDistribution = .negated) := by
  unfold art79SportsFundsSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art79_sports_funds_supervision_edges :
    art79SportsFundsSupervision.expected ⟨.established, .established⟩ = .established ∧
    art79SportsFundsSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art79SportsFundsSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art79SportsFundsSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art79SportsFundsSupervision.reading.source.provision.article.base,
        art79SportsFundsSupervision.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(79, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision
