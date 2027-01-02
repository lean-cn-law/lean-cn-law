import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十三条：保险公司工作人员虚假理赔

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十三条：

第一款：保险公司的工作人员利用职务上的便利，故意编造未曾发生的保险事故进行虚假理赔，骗取保险金归自己所有的，依照本法第二百七十一条的规定定罪处罚。

第二款：国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员有前款行为的，依照本法第三百八十二条、第三百八十三条的规定定罪处罚。

本模块按「构成要件 → 罪名转致」核验第183条：
第一款构成要件为“保险公司的工作人员 ∧ 利用职务上的便利 ∧ 故意编造未曾发生的保险事故进行虚假理赔 ∧ 骗取保险金归自己所有”，定罪处罚依照第271条（职务侵占罪）；
第二款构成要件为“国有保险公司工作人员或者国有保险公司委派到非国有保险公司从事公务的人员 ∧ 有前款行为”，定罪处罚依照第382条、第383条（贪污罪）。
第271条、第382条、第383条的定量标准与量刑不在本模型。

本模块不认定立法缺陷。“保险公司的工作人员”“利用职务上的便利”“故意编造未曾发生的保险事故进行虚假理赔”“骗取保险金归自己所有”
“国有保险公司工作人员”“从事公务的人员”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInsuranceFalseClaims

open CnLaw CnLaw.Organization

/-! ## 一、第183条第一款：保险公司工作人员虚假理赔 -/

@[legal_model] structure InsuranceFalseClaimsFacts where
  /-- 保险公司的工作人员。 -/
  isInsuranceCompanyEmployee : FactStatus
  /-- 利用职务上的便利。 -/
  takesAdvantageOfPosition : FactStatus
  /-- 故意编造未曾发生的保险事故进行虚假理赔。 -/
  fabricatesInsuranceAccidentForFalseClaim : FactStatus
  /-- 骗取保险金归自己所有。 -/
  obtainsInsuranceMoneyForSelf : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art183Elements :
    LegalModel (InsuranceFalseClaimsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 183 "1"
       "保险公司的工作人员利用职务上的便利，故意编造未曾发生的保险事故进行虚假理赔，骗取保险金归自己所有的，依照本法第二百七十一条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "保险公司的工作人员 ∧ 利用职务上的便利 ∧ 故意编造未曾发生的保险事故进行虚假理赔 ∧ 骗取保险金归自己所有的，第183条第一款依照第271条的规定定罪处罚的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第183条第一款的构成要件（依照第271条定罪处罚）：“保险公司的工作人员”“利用职务上的便利”“虚假理赔”“骗取保险金归自己所有”的认定由外部事实或有权解释核定；第271条的量刑不在本模型。"
     externalFacts := ["是否为保险公司的工作人员，是否利用职务上的便利，是否故意编造未曾发生的保险事故进行虚假理赔，是否骗取保险金归自己所有。"] },
   fun f =>
     (((f.isInsuranceCompanyEmployee.and f.takesAdvantageOfPosition).and
       f.fabricatesInsuranceAccidentForFalseClaim).and f.obtainsInsuranceMoneyForSelf)⟩

theorem art183_elements_iff (f : InsuranceFalseClaimsFacts) :
    art183Elements.expected f = .established ↔
      (f.isInsuranceCompanyEmployee = .established ∧
        f.takesAdvantageOfPosition = .established ∧
        f.fabricatesInsuranceAccidentForFalseClaim = .established ∧
        f.obtainsInsuranceMoneyForSelf = .established) := by
  unfold art183Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art183_elements_negated_iff (f : InsuranceFalseClaimsFacts) :
    art183Elements.expected f = .negated ↔
      (f.isInsuranceCompanyEmployee = .negated ∨
        f.takesAdvantageOfPosition = .negated ∨
        f.fabricatesInsuranceAccidentForFalseClaim = .negated ∨
        f.obtainsInsuranceMoneyForSelf = .negated) := by
  unfold art183Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art183_elements_edges :
    art183Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art183Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art183Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art183Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art183Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art183Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art183Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第183条第二款：国有保险公司工作人员及委派从事公务人员 -/

@[legal_model] structure StateInsuranceOfficialFacts where
  /-- 国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员。 -/
  isStateInsuranceOfficialOrDelegated : FactStatus
  /-- 有前款行为。 -/
  commitsParagraphOneAct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art183ParagraphTwoElements :
    LegalModel (StateInsuranceOfficialFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 183 "2"
       "国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员有前款行为的，依照本法第三百八十二条、第三百八十三条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员 ∧ 有前款行为的，第183条第二款依照第382条、第383条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第183条第二款的构成要件（依照第382条、第383条定罪处罚）：“国有保险公司工作人员”“委派到非国有保险公司从事公务的人员”“有前款行为”的认定由外部事实或有权解释核定；第382条、第383条的量刑不在本模型。"
     externalFacts := ["是否为国有保险公司工作人员或者国有保险公司委派到非国有保险公司从事公务的人员，是否有前款行为。"] },
   fun f =>
     f.isStateInsuranceOfficialOrDelegated.and f.commitsParagraphOneAct⟩

theorem art183_paragraph_two_elements_iff (f : StateInsuranceOfficialFacts) :
    art183ParagraphTwoElements.expected f = .established ↔
      f.isStateInsuranceOfficialOrDelegated = .established ∧
        f.commitsParagraphOneAct = .established := by
  unfold art183ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art183_paragraph_two_elements_negated_iff (f : StateInsuranceOfficialFacts) :
    art183ParagraphTwoElements.expected f = .negated ↔
      f.isStateInsuranceOfficialOrDelegated = .negated ∨
        f.commitsParagraphOneAct = .negated := by
  unfold art183ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art183_paragraph_two_elements_edges :
    art183ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art183ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art183ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art183ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art183Elements.reading.source.provision.article.base,
        art183Elements.reading.source.provision.paragraph),
      (art183ParagraphTwoElements.reading.source.provision.article.base,
        art183ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(183, "1"), (183, "2")] := rfl

end CnLaw.Semantics.CriminalInsuranceFalseClaims
