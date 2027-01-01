import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第七条：使馆人员的行动和旅行自由

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第七条：

使馆人员在中国境内有行动和旅行的自由，中国政府规定禁止或者限制进入的区域除外。

本模块核验第7条：使馆人员在中国境内有行动和旅行自由 ∧ 不属于中国政府规定禁止或者限制进入的区域 → 第7条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement

open CnLaw CnLaw.Organization

@[legal_model] structure FreedomOfMovementFacts where
  /-- 使馆人员在中国境内有行动和旅行的自由。 -/
  embassyPersonnelHaveFreedomOfMovementAndTravelInPRC : FactStatus
  /-- 属于中国政府规定禁止或者限制进入的区域。 -/
  withinAreaProhibitedOrRestrictedByPRCGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7FreedomOfMovement :
    LegalModel (FreedomOfMovementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 7 "1"
       "使馆人员在中国境内有行动和旅行的自由，中国政府规定禁止或者限制进入的区域除外。"
     methods := [.literal]
     conclusion := "使馆人员在中国境内有行动和旅行自由 ∧ 不属于中国政府规定禁止或者限制进入区域的，第7条要求成立；否则不成立。"
     scopeNote := "只核第7条两要件：使馆人员行动旅行自由与禁限区域的认定由外部事实或有权解释核定。"
     externalFacts := ["使馆人员是否在中国境内有行动和旅行的自由，是否属于中国政府规定禁止或者限制进入的区域。"] },
   fun f =>
     f.embassyPersonnelHaveFreedomOfMovementAndTravelInPRC.and
       f.withinAreaProhibitedOrRestrictedByPRCGovernment.not⟩

theorem art7_freedom_of_movement_iff (f : FreedomOfMovementFacts) :
    art7FreedomOfMovement.expected f = .established ↔
      (f.embassyPersonnelHaveFreedomOfMovementAndTravelInPRC = .established ∧
        f.withinAreaProhibitedOrRestrictedByPRCGovernment = .negated) := by
  unfold art7FreedomOfMovement
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art7_freedom_of_movement_negated_iff (f : FreedomOfMovementFacts) :
    art7FreedomOfMovement.expected f = .negated ↔
      (f.embassyPersonnelHaveFreedomOfMovementAndTravelInPRC = .negated ∨
        f.withinAreaProhibitedOrRestrictedByPRCGovernment = .established) := by
  unfold art7FreedomOfMovement
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art7_freedom_of_movement_edges :
    art7FreedomOfMovement.expected ⟨.established, .negated⟩ = .established ∧
    art7FreedomOfMovement.expected ⟨.established, .established⟩ = .negated ∧
    art7FreedomOfMovement.expected ⟨.negated, .negated⟩ = .negated ∧
    art7FreedomOfMovement.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7FreedomOfMovement.reading.source.provision.article.base,
        art7FreedomOfMovement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement
