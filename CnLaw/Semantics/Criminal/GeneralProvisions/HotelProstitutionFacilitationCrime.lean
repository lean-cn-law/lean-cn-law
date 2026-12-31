import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十一条：旅馆业等单位人员组织、强迫、引诱、容留、介绍卖淫

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百六十一条：

第一款：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，利用本单位的条件，组织、强迫、引诱、容留、介绍他人卖淫的，依照本法第三百五十八条、第三百五十九条的规定定罪处罚。

第二款：前款所列单位的主要负责人，犯前款罪的，从重处罚。

本模块核验第361条的两项规则：
第一款：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 利用本单位的条件 ∧ 组织、强迫、引诱、容留、介绍他人卖淫的，依照第358条、第359条的规定定罪处罚；
第二款：前款所列单位的主要负责人 ∧ 犯前款罪的，从重处罚。
第358条、第359条的构成要件与量刑，“利用本单位的条件”“组织、强迫、引诱、容留、介绍他人卖淫”“从重处罚”的具体幅度，不在本模型。

本模块不认定立法缺陷。“单位的人员”“利用本单位的条件”“组织、强迫、引诱、容留、介绍他人卖淫”“单位的主要负责人”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalHotelProstitutionFacilitation

open CnLaw CnLaw.Organization

/-! ## 一、第361条第一款：利用本单位条件组织、强迫、引诱、容留、介绍卖淫 -/

@[legal_model] structure HotelProstitutionFacilitationFacts where
  /-- 旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员。 -/
  isPersonnelOfListedUnits : FactStatus
  /-- 利用本单位的条件。 -/
  usesUnitConditions : FactStatus
  /-- 组织、强迫、引诱、容留、介绍他人卖淫。 -/
  organizesForcesInducesHarborsOrIntroducesProstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art361ParagraphOneElements :
    LegalModel (HotelProstitutionFacilitationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 361 "1"
       "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，利用本单位的条件，组织、强迫、引诱、容留、介绍他人卖淫的，依照本法第三百五十八条、第三百五十九条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 利用本单位的条件 ∧ 组织、强迫、引诱、容留、介绍他人卖淫的，第361条第一款依照第358条、第359条的规定定罪处罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第361条第一款的构成要件（依照第358条、第359条定罪处罚）：“单位的人员”“利用本单位的条件”“组织、强迫、引诱、容留、介绍他人卖淫”的认定由外部事实或有权解释核定；第358条、第359条的构成要件与量刑不在本模型。"
     externalFacts := ["是否旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，是否利用本单位的条件，是否组织、强迫、引诱、容留、介绍他人卖淫。"] },
   fun f =>
     (f.isPersonnelOfListedUnits.and f.usesUnitConditions).and
       f.organizesForcesInducesHarborsOrIntroducesProstitution⟩

theorem art361_paragraph_one_elements_iff (f : HotelProstitutionFacilitationFacts) :
    art361ParagraphOneElements.expected f = .established ↔
      (f.isPersonnelOfListedUnits = .established ∧
        f.usesUnitConditions = .established ∧
        f.organizesForcesInducesHarborsOrIntroducesProstitution = .established) := by
  unfold art361ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art361_paragraph_one_elements_negated_iff (f : HotelProstitutionFacilitationFacts) :
    art361ParagraphOneElements.expected f = .negated ↔
      (f.isPersonnelOfListedUnits = .negated ∨
        f.usesUnitConditions = .negated ∨
        f.organizesForcesInducesHarborsOrIntroducesProstitution = .negated) := by
  unfold art361ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art361_paragraph_one_elements_edges :
    art361ParagraphOneElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art361ParagraphOneElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art361ParagraphOneElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art361ParagraphOneElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art361ParagraphOneElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art361ParagraphOneElements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第361条第二款：单位主要负责人犯前款罪从重处罚 -/

@[legal_model] structure UnitPrincipalAggravationFacts where
  /-- 前款所列单位的主要负责人。 -/
  isPrincipalOfListedUnit : FactStatus
  /-- 犯前款罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art361ParagraphTwoAggravation :
    LegalModel (UnitPrincipalAggravationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 361 "2"
       "前款所列单位的主要负责人，犯前款罪的，从重处罚。"
     methods := [.literal]
     conclusion := "前款所列单位的主要负责人 ∧ 犯前款罪的，第361条第二款从重处罚的要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第361条第二款从重处罚的要件：“前款所列单位的主要负责人”“犯前款罪”的认定由外部事实或有权解释核定；“从重处罚”的具体幅度不在本模型。"
     externalFacts := ["是否为前款所列单位的主要负责人，是否犯前款罪。"] },
   fun f => f.isPrincipalOfListedUnit.and f.commitsParagraphOneCrime⟩

theorem art361_paragraph_two_aggravation_iff (f : UnitPrincipalAggravationFacts) :
    art361ParagraphTwoAggravation.expected f = .established ↔
      f.isPrincipalOfListedUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art361ParagraphTwoAggravation
  simp only [FactStatus.and_eq_established_iff]

theorem art361_paragraph_two_aggravation_negated_iff (f : UnitPrincipalAggravationFacts) :
    art361ParagraphTwoAggravation.expected f = .negated ↔
      f.isPrincipalOfListedUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art361ParagraphTwoAggravation
  simp only [FactStatus.and_eq_negated_iff]

theorem art361_paragraph_two_aggravation_edges :
    art361ParagraphTwoAggravation.expected ⟨.established, .established⟩ = .established ∧
    art361ParagraphTwoAggravation.expected ⟨.negated, .established⟩ = .negated ∧
    art361ParagraphTwoAggravation.expected ⟨.established, .negated⟩ = .negated ∧
    art361ParagraphTwoAggravation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art361ParagraphOneElements.reading.source.provision.article.base,
        art361ParagraphOneElements.reading.source.provision.paragraph),
      (art361ParagraphTwoAggravation.reading.source.provision.article.base,
        art361ParagraphTwoAggravation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(361, "1"), (361, "2")] := rfl

end CnLaw.Semantics.CriminalHotelProstitutionFacilitation
