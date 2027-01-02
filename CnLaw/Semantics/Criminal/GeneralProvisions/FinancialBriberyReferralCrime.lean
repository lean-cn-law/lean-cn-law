import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十四条：金融机构工作人员受贿

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十四条：

第一款：银行或者其他金融机构的工作人员在金融业务活动中索取他人财物或者非法收受他人财物，为他人谋取利益的，或者违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照本法第一百六十三条的规定定罪处罚。

第二款：国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员有前款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。

本模块按「构成要件 → 罪名转致」核验第184条：
第一款构成要件为“银行或者其他金融机构的工作人员 ∧ 在金融业务活动中 ∧ 实施索取、非法收受他人财物为他人谋取利益或者违反国家规定收受回扣、手续费归个人所有的行为（聚合条文明列的行为方式）”，定罪处罚依照第163条（非国家工作人员受贿罪）；
第二款构成要件为“国有金融机构工作人员或者国有金融机构委派到非国有金融机构从事公务的人员 ∧ 有前款行为”，定罪处罚依照第385条、第386条（受贿罪）。
第163条、第385条、第386条的定量标准与量刑不在本模型。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“金融业务活动”“索取他人财物/非法收受他人财物，为他人谋取利益”“回扣、手续费，归个人所有”
“国有金融机构工作人员”“委派到非国有金融机构从事公务的人员”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFinancialBriberyReferral

open CnLaw CnLaw.Organization

/-! ## 一、第184条第一款：金融机构工作人员受贿 -/

@[legal_model] structure FinancialBriberyReferralFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  isBankOrFinancialInstitutionEmployee : FactStatus
  /-- 在金融业务活动中。 -/
  inFinancialActivities : FactStatus
  /-- 索取他人财物或者非法收受他人财物为他人谋取利益，或者违反国家规定收受各种名义的回扣、手续费归个人所有（聚合条文明列的行为方式）。 -/
  solicitsOrTakesPropertyOrKickbacksForSelf : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art184Elements :
    LegalModel (FinancialBriberyReferralFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 184 "1"
       "银行或者其他金融机构的工作人员在金融业务活动中索取他人财物或者非法收受他人财物，为他人谋取利益的，或者违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照本法第一百六十三条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员 ∧ 在金融业务活动中 ∧ 实施索取、非法收受他人财物为他人谋取利益或者违反国家规定收受回扣、手续费归个人所有行为的，第184条第一款依照第163条的规定定罪处罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第184条第一款的构成要件（依照第163条定罪处罚）：“银行或者其他金融机构的工作人员”“金融业务活动”“索取/非法收受财物”“回扣、手续费归个人所有”的认定由外部事实或有权解释核定；第163条的量刑不在本模型。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否在金融业务活动中，是否实施索取、非法收受他人财物为他人谋取利益或者收受回扣、手续费归个人所有的行为。"] },
   fun f =>
     (f.isBankOrFinancialInstitutionEmployee.and f.inFinancialActivities).and
       f.solicitsOrTakesPropertyOrKickbacksForSelf⟩

theorem art184_elements_iff (f : FinancialBriberyReferralFacts) :
    art184Elements.expected f = .established ↔
      (f.isBankOrFinancialInstitutionEmployee = .established ∧
        f.inFinancialActivities = .established ∧
        f.solicitsOrTakesPropertyOrKickbacksForSelf = .established) := by
  unfold art184Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art184_elements_negated_iff (f : FinancialBriberyReferralFacts) :
    art184Elements.expected f = .negated ↔
      (f.isBankOrFinancialInstitutionEmployee = .negated ∨
        f.inFinancialActivities = .negated ∨
        f.solicitsOrTakesPropertyOrKickbacksForSelf = .negated) := by
  unfold art184Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art184_elements_edges :
    art184Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art184Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art184Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art184Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art184Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art184Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第184条第二款：国有金融机构工作人员及委派从事公务人员 -/

@[legal_model] structure StateFinancialBriberyFacts where
  /-- 国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员。 -/
  isStateFinancialOfficialOrDelegated : FactStatus
  /-- 有前款行为。 -/
  commitsParagraphOneAct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art184ParagraphTwoElements :
    LegalModel (StateFinancialBriberyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 184 "2"
       "国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员有前款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员 ∧ 有前款行为的，第184条第二款依照第385条、第386条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第184条第二款的构成要件（依照第385条、第386条定罪处罚）：“国有金融机构工作人员”“委派到非国有金融机构从事公务的人员”“有前款行为”的认定由外部事实或有权解释核定；第385条、第386条的量刑不在本模型。"
     externalFacts := ["是否为国有金融机构工作人员或者国有金融机构委派到非国有金融机构从事公务的人员，是否有前款行为。"] },
   fun f =>
     f.isStateFinancialOfficialOrDelegated.and f.commitsParagraphOneAct⟩

theorem art184_paragraph_two_elements_iff (f : StateFinancialBriberyFacts) :
    art184ParagraphTwoElements.expected f = .established ↔
      f.isStateFinancialOfficialOrDelegated = .established ∧
        f.commitsParagraphOneAct = .established := by
  unfold art184ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art184_paragraph_two_elements_negated_iff (f : StateFinancialBriberyFacts) :
    art184ParagraphTwoElements.expected f = .negated ↔
      f.isStateFinancialOfficialOrDelegated = .negated ∨
        f.commitsParagraphOneAct = .negated := by
  unfold art184ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art184_paragraph_two_elements_edges :
    art184ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art184ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art184ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art184ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art184Elements.reading.source.provision.article.base,
        art184Elements.reading.source.provision.paragraph),
      (art184ParagraphTwoElements.reading.source.provision.article.base,
        art184ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(184, "1"), (184, "2")] := rfl

end CnLaw.Semantics.CriminalFinancialBriberyReferral
