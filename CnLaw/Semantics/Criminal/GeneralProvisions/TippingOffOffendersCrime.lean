import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十二条：为违法犯罪分子通风报信

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百六十二条：

旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处卖淫、嫖娼活动时，为违法犯罪分子通风报信，情节严重的，依照本法第三百一十条的规定定罪处罚。

本模块核验第362条的构成要件：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 在公安机关查处卖淫、嫖娼活动时 ∧ 为违法犯罪分子通风报信 ∧ 情节严重的 → 依照第310条（窝藏、包庇罪）的规定定罪处罚。
第310条的构成要件与量刑、“单位的人员”“通风报信”“情节严重”的认定，不在本模型。

本模块不认定立法缺陷。“旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员”“在公安机关查处卖淫、嫖娼活动时”“通风报信”“情节严重”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTippingOffOffenders

open CnLaw CnLaw.Organization

/-! ## 第362条：为违法犯罪分子通风报信罪的构成要件 -/

@[legal_model] structure TippingOffOffendersFacts where
  /-- 旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员。 -/
  isPersonnelOfListedUnits : FactStatus
  /-- 在公安机关查处卖淫、嫖娼活动时。 -/
  duringPoliceInvestigation : FactStatus
  /-- 为违法犯罪分子通风报信。 -/
  tipsOffOffenders : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art362Elements :
    LegalModel (TippingOffOffendersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 362 "1"
       "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处卖淫、嫖娼活动时，为违法犯罪分子通风报信，情节严重的，依照本法第三百一十条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 在公安机关查处卖淫、嫖娼活动时 ∧ 为违法犯罪分子通风报信 ∧ 情节严重的，第362条依照第310条的规定定罪处罚的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第362条的构成要件（依照第310条定罪处罚）：“旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员”“在公安机关查处卖淫、嫖娼活动时”“通风报信”“情节严重”的认定由外部事实或有权解释核定；第310条的构成要件与量刑不在本模型。"
     externalFacts := ["是否旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，是否在公安机关查处卖淫、嫖娼活动时，是否为违法犯罪分子通风报信，是否情节严重。"] },
   fun f =>
     ((f.isPersonnelOfListedUnits.and f.duringPoliceInvestigation).and
        f.tipsOffOffenders).and
       f.seriousCircumstances⟩

theorem art362_elements_iff (f : TippingOffOffendersFacts) :
    art362Elements.expected f = .established ↔
      (f.isPersonnelOfListedUnits = .established ∧
        f.duringPoliceInvestigation = .established ∧
        f.tipsOffOffenders = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art362Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art362_elements_negated_iff (f : TippingOffOffendersFacts) :
    art362Elements.expected f = .negated ↔
      (f.isPersonnelOfListedUnits = .negated ∨
        f.duringPoliceInvestigation = .negated ∨
        f.tipsOffOffenders = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art362Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art362_elements_edges :
    art362Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art362Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art362Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art362Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art362Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art362Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art362Elements.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art362Elements.reading.source.provision.article.base,
        art362Elements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(362, "1")] := rfl

end CnLaw.Semantics.CriminalTippingOffOffenders
