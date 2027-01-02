import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十条：盗窃、骗取增值税专用发票

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十条：

第一款：盗窃增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十四条的规定定罪处罚。

第二款：使用欺骗手段骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十六条的规定定罪处罚。

本模块按「构成要件 → 罪名转致」核验第210条：
第一款构成要件为“盗窃 ∧ 增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”，定罪处罚依照第264条（盗窃罪）；
第二款构成要件为“使用欺骗手段 ∧ 骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”，定罪处罚依照第266条（诈骗罪）。
第264条、第266条的定量标准与量刑不在本模型。

本模块不认定立法缺陷。“盗窃”“使用欺骗手段骗取”“增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalStealingInvoices

open CnLaw CnLaw.Organization

/-! ## 一、第210条第一款：盗窃增值税专用发票 -/

@[legal_model] structure StealingInvoicesFacts where
  /-- 盗窃。 -/
  steals : FactStatus
  /-- 增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票。 -/
  vatSpecialOrOtherDeductibleInvoices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art210ParagraphOneElements :
    LegalModel (StealingInvoicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 210 "1"
       "盗窃增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十四条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "盗窃 ∧ 增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，第210条第一款依照第264条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第210条第一款的构成要件（依照第264条定罪处罚）：“盗窃”“增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”的认定由外部事实或有权解释核定；第264条的量刑不在本模型。"
     externalFacts := ["是否盗窃，是否盗窃增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票。"] },
   fun f => f.steals.and f.vatSpecialOrOtherDeductibleInvoices⟩

theorem art210_paragraph_one_elements_iff (f : StealingInvoicesFacts) :
    art210ParagraphOneElements.expected f = .established ↔
      f.steals = .established ∧ f.vatSpecialOrOtherDeductibleInvoices = .established := by
  unfold art210ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]

theorem art210_paragraph_one_elements_negated_iff (f : StealingInvoicesFacts) :
    art210ParagraphOneElements.expected f = .negated ↔
      f.steals = .negated ∨ f.vatSpecialOrOtherDeductibleInvoices = .negated := by
  unfold art210ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art210_paragraph_one_elements_edges :
    art210ParagraphOneElements.expected ⟨.established, .established⟩ = .established ∧
    art210ParagraphOneElements.expected ⟨.negated, .established⟩ = .negated ∧
    art210ParagraphOneElements.expected ⟨.established, .negated⟩ = .negated ∧
    art210ParagraphOneElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第210条第二款：骗取增值税专用发票 -/

@[legal_model] structure ObtainingInvoicesByDeceptionFacts where
  /-- 使用欺骗手段。 -/
  usesDeception : FactStatus
  /-- 骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票。 -/
  obtainsVatSpecialOrOtherDeductibleInvoices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art210ParagraphTwoElements :
    LegalModel (ObtainingInvoicesByDeceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 210 "2"
       "使用欺骗手段骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十六条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "使用欺骗手段 ∧ 骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，第210条第二款依照第266条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第210条第二款的构成要件（依照第266条定罪处罚）：“使用欺骗手段骗取”“增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”的认定由外部事实或有权解释核定；第266条的量刑不在本模型。"
     externalFacts := ["是否使用欺骗手段，是否骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票。"] },
   fun f => f.usesDeception.and f.obtainsVatSpecialOrOtherDeductibleInvoices⟩

theorem art210_paragraph_two_elements_iff (f : ObtainingInvoicesByDeceptionFacts) :
    art210ParagraphTwoElements.expected f = .established ↔
      f.usesDeception = .established ∧
        f.obtainsVatSpecialOrOtherDeductibleInvoices = .established := by
  unfold art210ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art210_paragraph_two_elements_negated_iff (f : ObtainingInvoicesByDeceptionFacts) :
    art210ParagraphTwoElements.expected f = .negated ↔
      f.usesDeception = .negated ∨
        f.obtainsVatSpecialOrOtherDeductibleInvoices = .negated := by
  unfold art210ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art210_paragraph_two_elements_edges :
    art210ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art210ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art210ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art210ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art210ParagraphOneElements.reading.source.provision.article.base,
        art210ParagraphOneElements.reading.source.provision.paragraph),
      (art210ParagraphTwoElements.reading.source.provision.article.base,
        art210ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(210, "1"), (210, "2")] := rfl

end CnLaw.Semantics.CriminalStealingInvoices
