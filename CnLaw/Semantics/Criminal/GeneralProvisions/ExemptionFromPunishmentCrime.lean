import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十七条：免予刑事处罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十七条：

对于犯罪情节轻微不需要判处刑罚的，可以免予刑事处罚，但是可以根据案件的不同情况，予以训诫或者责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者行政处分。

本模块核验第37条“可以免予刑事处罚”的要件：犯罪情节轻微 ∧ 不需要判处刑罚的，可以免予刑事处罚。
“可以”的裁量、训诫、责令具结悔过、赔礼道歉、赔偿损失或者由主管部门予以行政处罚或者行政处分等非刑罚处置措施，不在本模型。

本模块不认定立法缺陷。“犯罪情节轻微”“不需要判处刑罚”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalExemptionFromPunishment

open CnLaw CnLaw.Organization

/-! ## 第37条：免予刑事处罚的要件 -/

@[legal_model] structure ExemptionFromPunishmentFacts where
  /-- 犯罪情节轻微。 -/
  minorCrimeCircumstances : FactStatus
  /-- 不需要判处刑罚。 -/
  noNeedForPunishment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37Exemption :
    LegalModel (ExemptionFromPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 37 "1"
       "对于犯罪情节轻微不需要判处刑罚的，可以免予刑事处罚，但是可以根据案件的不同情况，予以训诫或者责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者行政处分。"
     methods := [.literal]
     conclusion := "犯罪情节轻微 ∧ 不需要判处刑罚的，第37条可以免予刑事处罚要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第37条“可以免予刑事处罚”的二要件：“犯罪情节轻微”“不需要判处刑罚”的认定由外部事实或有权解释核定；非刑罚处置措施不在本模型。"
     externalFacts := ["是否犯罪情节轻微，是否不需要判处刑罚。"] },
   fun f => f.minorCrimeCircumstances.and f.noNeedForPunishment⟩

theorem art37_exemption_iff (f : ExemptionFromPunishmentFacts) :
    art37Exemption.expected f = .established ↔
      f.minorCrimeCircumstances = .established ∧ f.noNeedForPunishment = .established := by
  unfold art37Exemption
  simp only [FactStatus.and_eq_established_iff]

theorem art37_exemption_negated_iff (f : ExemptionFromPunishmentFacts) :
    art37Exemption.expected f = .negated ↔
      f.minorCrimeCircumstances = .negated ∨ f.noNeedForPunishment = .negated := by
  unfold art37Exemption
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_exemption_edges :
    art37Exemption.expected ⟨.established, .established⟩ = .established ∧
    art37Exemption.expected ⟨.negated, .established⟩ = .negated ∧
    art37Exemption.expected ⟨.established, .negated⟩ = .negated ∧
    art37Exemption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37Exemption.reading.source.provision.article.base,
        art37Exemption.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(37, "1")] := rfl

end CnLaw.Semantics.CriminalExemptionFromPunishment
