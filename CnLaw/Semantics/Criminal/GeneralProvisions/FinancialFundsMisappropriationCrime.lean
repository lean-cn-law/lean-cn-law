import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十五条：金融机构工作人员挪用资金

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十五条：

第一款：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的工作人员利用职务上的便利，挪用本单位或者客户资金的，依照本法第二百七十二条的规定定罪处罚。

第二款：国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构的工作人员和国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构委派到前款规定中的非国有机构从事公务的人员有前款行为的，依照本法第三百八十四条的规定定罪处罚。

本模块按「构成要件 → 罪名转致」核验第185条：
第一款构成要件为“商业银行等金融机构的工作人员 ∧ 利用职务上的便利 ∧ 挪用本单位或者客户资金”，定罪处罚依照第272条（挪用资金罪）；
第二款构成要件为“国有金融机构的工作人员或者国有金融机构委派到非国有机构从事公务的人员 ∧ 有前款行为”，定罪处罚依照第384条（挪用公款罪）。
第272条、第384条的定量标准与量刑不在本模型。

本模块不认定立法缺陷。“金融机构的工作人员”“利用职务上的便利”“挪用本单位或者客户资金”“从事公务的人员”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFinancialFundsMisappropriation

open CnLaw CnLaw.Organization

/-! ## 一、第185条第一款：金融机构工作人员挪用资金 -/

@[legal_model] structure FinancialFundsMisappropriationFacts where
  /-- 商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的工作人员。 -/
  isFinancialInstitutionEmployee : FactStatus
  /-- 利用职务上的便利。 -/
  takesAdvantageOfPosition : FactStatus
  /-- 挪用本单位或者客户资金。 -/
  misappropriatesUnitOrClientFunds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185Elements :
    LegalModel (FinancialFundsMisappropriationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 185 "1"
       "商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的工作人员利用职务上的便利，挪用本单位或者客户资金的，依照本法第二百七十二条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "商业银行等金融机构的工作人员 ∧ 利用职务上的便利 ∧ 挪用本单位或者客户资金的，第185条第一款依照第272条的规定定罪处罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第185条第一款的构成要件（依照第272条定罪处罚）：“金融机构的工作人员”“利用职务上的便利”“挪用本单位或者客户资金”的认定由外部事实或有权解释核定；第272条的量刑不在本模型。"
     externalFacts := ["是否为商业银行等金融机构的工作人员，是否利用职务上的便利，是否挪用本单位或者客户资金。"] },
   fun f =>
     (f.isFinancialInstitutionEmployee.and f.takesAdvantageOfPosition).and
       f.misappropriatesUnitOrClientFunds⟩

theorem art185_elements_iff (f : FinancialFundsMisappropriationFacts) :
    art185Elements.expected f = .established ↔
      (f.isFinancialInstitutionEmployee = .established ∧
        f.takesAdvantageOfPosition = .established ∧
        f.misappropriatesUnitOrClientFunds = .established) := by
  unfold art185Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art185_elements_negated_iff (f : FinancialFundsMisappropriationFacts) :
    art185Elements.expected f = .negated ↔
      (f.isFinancialInstitutionEmployee = .negated ∨
        f.takesAdvantageOfPosition = .negated ∨
        f.misappropriatesUnitOrClientFunds = .negated) := by
  unfold art185Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art185_elements_edges :
    art185Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art185Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art185Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art185Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art185Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art185Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第185条第二款：国有金融机构工作人员及委派从事公务人员 -/

@[legal_model] structure StateFinancialInstitutionOfficialFacts where
  /-- 国有金融机构的工作人员和国有金融机构委派到非国有机构从事公务的人员。 -/
  isStateFinancialOfficialOrDelegated : FactStatus
  /-- 有前款行为。 -/
  commitsParagraphOneAct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185ParagraphTwoElements :
    LegalModel (StateFinancialInstitutionOfficialFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 185 "2"
       "国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构的工作人员和国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构委派到前款规定中的非国有机构从事公务的人员有前款行为的，依照本法第三百八十四条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "国有金融机构的工作人员和国有金融机构委派到非国有机构从事公务的人员 ∧ 有前款行为的，第185条第二款依照第384条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第185条第二款的构成要件（依照第384条定罪处罚）：“国有金融机构的工作人员”“委派到非国有机构从事公务的人员”“有前款行为”的认定由外部事实或有权解释核定；第384条的量刑不在本模型。"
     externalFacts := ["是否为国有金融机构的工作人员或者国有金融机构委派到非国有机构从事公务的人员，是否有前款行为。"] },
   fun f =>
     f.isStateFinancialOfficialOrDelegated.and f.commitsParagraphOneAct⟩

theorem art185_paragraph_two_elements_iff (f : StateFinancialInstitutionOfficialFacts) :
    art185ParagraphTwoElements.expected f = .established ↔
      f.isStateFinancialOfficialOrDelegated = .established ∧
        f.commitsParagraphOneAct = .established := by
  unfold art185ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art185_paragraph_two_elements_negated_iff (f : StateFinancialInstitutionOfficialFacts) :
    art185ParagraphTwoElements.expected f = .negated ↔
      f.isStateFinancialOfficialOrDelegated = .negated ∨
        f.commitsParagraphOneAct = .negated := by
  unfold art185ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art185_paragraph_two_elements_edges :
    art185ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art185ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art185ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art185ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art185Elements.reading.source.provision.article.base,
        art185Elements.reading.source.provision.paragraph),
      (art185ParagraphTwoElements.reading.source.provision.article.base,
        art185ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(185, "1"), (185, "2")] := rfl

end CnLaw.Semantics.CriminalFinancialFundsMisappropriation
