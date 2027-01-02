import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十八条：不受追诉期限限制的情形

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十八条：

第一款：在人民检察院、公安机关、国家安全机关立案侦查或者在人民法院受理案件以后，逃避侦查或者审判的，不受追诉期限的限制。

第二款：被害人在追诉期限内提出控告，人民法院、人民检察院、公安机关应当立案而不予立案的，不受追诉期限的限制。

本模块按「构成要件 → 不受追诉期限限制」核验第88条：
第一款为“（立案侦查或者受理案件以后） ∧ 逃避侦查或者审判”；
第二款为“被害人在追诉期限内提出控告 ∧ 应当立案而不予立案”。
第87条追诉期限本身、第89条追诉期限起算与中断不在本模型。

本模块不认定立法缺陷。“立案侦查”“受理案件”“逃避侦查或者审判”“追诉期限内”“应当立案而不予立案”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLimitationExemption

open CnLaw CnLaw.Organization

/-! ## 一、第88条第一款：立案或受理后逃避侦查或者审判 -/

@[legal_model] structure LimitationExemptionEvasionFacts where
  /-- 在人民检察院、公安机关、国家安全机关立案侦查或者在人民法院受理案件以后。 -/
  caseFiledOrAccepted : FactStatus
  /-- 逃避侦查或者审判。 -/
  evadesInvestigationOrTrial : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88EvasionExemption :
    LegalModel (LimitationExemptionEvasionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 88 "1"
       "在人民检察院、公安机关、国家安全机关立案侦查或者在人民法院受理案件以后，逃避侦查或者审判的，不受追诉期限的限制。"
     methods := [.literal]
     conclusion := "在立案侦查或者受理案件以后 ∧ 逃避侦查或者审判的，第88条第一款不受追诉期限限制的情形成立；二要件之一不成立的不成立。"
     scopeNote := "只核第88条第一款不受追诉期限限制的构成要件：“立案侦查”“受理案件”“逃避侦查或者审判”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在立案侦查或者受理案件以后，是否逃避侦查或者审判。"] },
   fun f => f.caseFiledOrAccepted.and f.evadesInvestigationOrTrial⟩

theorem art88_evasion_exemption_iff (f : LimitationExemptionEvasionFacts) :
    art88EvasionExemption.expected f = .established ↔
      f.caseFiledOrAccepted = .established ∧ f.evadesInvestigationOrTrial = .established := by
  unfold art88EvasionExemption
  simp only [FactStatus.and_eq_established_iff]

theorem art88_evasion_exemption_negated_iff (f : LimitationExemptionEvasionFacts) :
    art88EvasionExemption.expected f = .negated ↔
      f.caseFiledOrAccepted = .negated ∨ f.evadesInvestigationOrTrial = .negated := by
  unfold art88EvasionExemption
  simp only [FactStatus.and_eq_negated_iff]

theorem art88_evasion_exemption_edges :
    art88EvasionExemption.expected ⟨.established, .established⟩ = .established ∧
    art88EvasionExemption.expected ⟨.negated, .established⟩ = .negated ∧
    art88EvasionExemption.expected ⟨.established, .negated⟩ = .negated ∧
    art88EvasionExemption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第88条第二款：被害人控告而应当立案不予立案 -/

@[legal_model] structure LimitationExemptionComplaintFacts where
  /-- 被害人在追诉期限内提出控告。 -/
  victimComplainsWithinLimitation : FactStatus
  /-- 人民法院、人民检察院、公安机关应当立案而不予立案。 -/
  authoritiesShouldFileButDoNot : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88ComplaintExemption :
    LegalModel (LimitationExemptionComplaintFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 88 "2"
       "被害人在追诉期限内提出控告，人民法院、人民检察院、公安机关应当立案而不予立案的，不受追诉期限的限制。"
     methods := [.literal]
     conclusion := "被害人在追诉期限内提出控告 ∧ 应当立案而不予立案的，第88条第二款不受追诉期限限制的情形成立；二要件之一不成立的不成立。"
     scopeNote := "只核第88条第二款不受追诉期限限制的构成要件：“被害人在追诉期限内提出控告”“应当立案而不予立案”的认定由外部事实或有权解释核定。"
     externalFacts := ["被害人是否在追诉期限内提出控告，是否应当立案而不予立案。"] },
   fun f => f.victimComplainsWithinLimitation.and f.authoritiesShouldFileButDoNot⟩

theorem art88_complaint_exemption_iff (f : LimitationExemptionComplaintFacts) :
    art88ComplaintExemption.expected f = .established ↔
      f.victimComplainsWithinLimitation = .established ∧
        f.authoritiesShouldFileButDoNot = .established := by
  unfold art88ComplaintExemption
  simp only [FactStatus.and_eq_established_iff]

theorem art88_complaint_exemption_negated_iff (f : LimitationExemptionComplaintFacts) :
    art88ComplaintExemption.expected f = .negated ↔
      f.victimComplainsWithinLimitation = .negated ∨
        f.authoritiesShouldFileButDoNot = .negated := by
  unfold art88ComplaintExemption
  simp only [FactStatus.and_eq_negated_iff]

theorem art88_complaint_exemption_edges :
    art88ComplaintExemption.expected ⟨.established, .established⟩ = .established ∧
    art88ComplaintExemption.expected ⟨.negated, .established⟩ = .negated ∧
    art88ComplaintExemption.expected ⟨.established, .negated⟩ = .negated ∧
    art88ComplaintExemption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art88EvasionExemption.reading.source.provision.article.base,
        art88EvasionExemption.reading.source.provision.paragraph),
      (art88ComplaintExemption.reading.source.provision.article.base,
        art88ComplaintExemption.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(88, "1"), (88, "2")] := rfl

end CnLaw.Semantics.CriminalLimitationExemption
