import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十八条：告诉才处理

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十八条：

第一款：本法所称告诉才处理，是指被害人告诉才处理。

第二款：如果被害人因受强制、威吓无法告诉的，人民检察院和被害人的近亲属也可以告诉。

本模块核验第98条的两项规则：
第一款：属于告诉才处理的犯罪，被害人告诉的，因被害人告诉而处理；被害人未告诉的，不因被害人告诉而处理（两档互斥，以“被害人告诉”为划分）。
第二款：被害人因受强制、威吓 ∧ 无法告诉的，人民检察院和被害人的近亲属也可以告诉。
“被害人”“强制、威吓”“无法告诉”“近亲属”的认定与“也可以告诉”的裁量不在本模型。

本模块不认定立法缺陷。“被害人告诉”“因受强制、威吓无法告诉”“人民检察院和被害人的近亲属”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalComplaintOnlyOffenses

open CnLaw CnLaw.Organization

/-! ## 一、第98条第一款：被害人告诉与本条适用范围 -/

@[legal_model] structure ComplaintOnlyFacts where
  /-- 属于告诉才处理的犯罪。 -/
  isComplaintOnlyOffense : FactStatus
  /-- 被害人告诉。 -/
  victimComplains : FactStatus
  deriving DecidableEq, Repr

/-- 第98条第一款处理档次分量：第一分量为“属于告诉才处理的犯罪且被害人告诉（因告诉而处理）”，
第二分量为“属于告诉才处理的犯罪且被害人未告诉（不因告诉而处理）”（两档互斥）。 -/
@[legal_model] def art98ComplaintTiers :
    LegalModel (ComplaintOnlyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 98 "1"
       "本法所称告诉才处理，是指被害人告诉才处理。"
     methods := [.literal, .systematic]
     conclusion := "属于告诉才处理的犯罪，被害人告诉的，因被害人告诉而处理；被害人未告诉的，不因被害人告诉而处理。"
     scopeNote := "只核第98条第一款“告诉才处理，是指被害人告诉才处理”的两档划分：“被害人告诉”的认定与第2款例外情形由外部事实或有权解释核定。"
     externalFacts := ["是否属于告诉才处理的犯罪，被害人是否告诉。"] },
   fun f =>
     (f.isComplaintOnlyOffense.and f.victimComplains,
      f.isComplaintOnlyOffense.and f.victimComplains.not)⟩

theorem art98_complaint_tiers_iff (f : ComplaintOnlyFacts) :
    ((art98ComplaintTiers.expected f).1 = .established ↔
      f.isComplaintOnlyOffense = .established ∧ f.victimComplains = .established) ∧
    ((art98ComplaintTiers.expected f).2 = .established ↔
      f.isComplaintOnlyOffense = .established ∧ f.victimComplains = .negated) := by
  unfold art98ComplaintTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art98_complaint_tiers_negated_iff (f : ComplaintOnlyFacts) :
    ((art98ComplaintTiers.expected f).1 = .negated ↔
      f.isComplaintOnlyOffense = .negated ∨ f.victimComplains = .negated) ∧
    ((art98ComplaintTiers.expected f).2 = .negated ↔
      f.isComplaintOnlyOffense = .negated ∨ f.victimComplains = .established) := by
  unfold art98ComplaintTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art98_complaint_tiers_exclusive (f : ComplaintOnlyFacts) :
    ¬ ((art98ComplaintTiers.expected f).1 = .established ∧
        (art98ComplaintTiers.expected f).2 = .established) := by
  cases f with
  | mk o c => cases o <;> cases c <;> decide

theorem art98_complaint_tiers_edges :
    (art98ComplaintTiers.expected ⟨.established, .established⟩).1 = .established ∧
    (art98ComplaintTiers.expected ⟨.established, .established⟩).2 = .negated ∧
    (art98ComplaintTiers.expected ⟨.established, .negated⟩).1 = .negated ∧
    (art98ComplaintTiers.expected ⟨.established, .negated⟩).2 = .established ∧
    (art98ComplaintTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art98ComplaintTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art98ComplaintTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art98ComplaintTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第98条第二款：因受强制、威吓无法告诉时的其他告诉主体 -/

@[legal_model] structure AlternativeComplaintFacts where
  /-- 被害人因受强制、威吓。 -/
  victimCoercedOrIntimidated : FactStatus
  /-- 被害人无法告诉。 -/
  victimUnableToComplain : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98AlternativeComplaint :
    LegalModel (AlternativeComplaintFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 98 "2"
       "如果被害人因受强制、威吓无法告诉的，人民检察院和被害人的近亲属也可以告诉。"
     methods := [.literal]
     conclusion := "被害人因受强制、威吓 ∧ 无法告诉的，第98条第二款人民检察院和被害人的近亲属也可以告诉；二要件之一不成立的不成立。"
     scopeNote := "只核第98条第二款“人民检察院和被害人的近亲属也可以告诉”的要件：“因受强制、威吓”“无法告诉”的认定由外部事实或有权解释核定。"
     externalFacts := ["被害人是否因受强制、威吓，是否无法告诉。"] },
   fun f => f.victimCoercedOrIntimidated.and f.victimUnableToComplain⟩

theorem art98_alternative_complaint_iff (f : AlternativeComplaintFacts) :
    art98AlternativeComplaint.expected f = .established ↔
      f.victimCoercedOrIntimidated = .established ∧
        f.victimUnableToComplain = .established := by
  unfold art98AlternativeComplaint
  simp only [FactStatus.and_eq_established_iff]

theorem art98_alternative_complaint_negated_iff (f : AlternativeComplaintFacts) :
    art98AlternativeComplaint.expected f = .negated ↔
      f.victimCoercedOrIntimidated = .negated ∨
        f.victimUnableToComplain = .negated := by
  unfold art98AlternativeComplaint
  simp only [FactStatus.and_eq_negated_iff]

theorem art98_alternative_complaint_edges :
    art98AlternativeComplaint.expected ⟨.established, .established⟩ = .established ∧
    art98AlternativeComplaint.expected ⟨.negated, .established⟩ = .negated ∧
    art98AlternativeComplaint.expected ⟨.established, .negated⟩ = .negated ∧
    art98AlternativeComplaint.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art98ComplaintTiers.reading.source.provision.article.base,
        art98ComplaintTiers.reading.source.provision.paragraph),
      (art98AlternativeComplaint.reading.source.provision.article.base,
        art98AlternativeComplaint.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(98, "1"), (98, "2")] := rfl

end CnLaw.Semantics.CriminalComplaintOnlyOffenses
