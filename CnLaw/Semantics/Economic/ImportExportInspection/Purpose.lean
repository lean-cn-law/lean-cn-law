import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第一条：立法目的

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第一条：

为了加强进出口商品检验工作，规范进出口商品检验行为，维护社会公共利益和进出口贸易有关各方的合法权益，促进对外经济贸易关系的顺利发展，制定本法。

本模块核验第1条四项目的：加强进出口商品检验工作 ∧ 规范进出口商品检验行为 ∧ 维护社会公共利益和进出口贸易有关各方合法权益 ∧ 促进对外经济贸易关系顺利发展 → 第1条目的要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 加强进出口商品检验工作。 -/
  strengthenImportExportCommodityInspectionWork : FactStatus
  /-- 规范进出口商品检验行为。 -/
  standardizeImportExportCommodityInspectionConduct : FactStatus
  /-- 维护社会公共利益和进出口贸易有关各方的合法权益。 -/
  safeguardPublicInterestAndLawfulRightsOfInterestedParties : FactStatus
  /-- 促进对外经济贸易关系的顺利发展。 -/
  promoteSoundDevelopmentOfForeignEconomicAndTradeRelations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 1 "1"
       "为了加强进出口商品检验工作，规范进出口商品检验行为，维护社会公共利益和进出口贸易有关各方的合法权益，促进对外经济贸易关系的顺利发展，制定本法。"
     methods := [.literal]
     conclusion := "加强检验工作 ∧ 规范检验行为 ∧ 维护公共利益与各方合法权益 ∧ 促进对外经贸关系顺利发展四项均成立时，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条四项目的：加强检验、规范行为、维护利益及促进发展的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强进出口商品检验工作，是否规范进出口商品检验行为，是否维护社会公共利益和进出口贸易有关各方的合法权益，是否促进对外经济贸易关系的顺利发展。"] },
   fun f =>
     ((f.strengthenImportExportCommodityInspectionWork.and
        f.standardizeImportExportCommodityInspectionConduct).and
        f.safeguardPublicInterestAndLawfulRightsOfInterestedParties).and
        f.promoteSoundDevelopmentOfForeignEconomicAndTradeRelations⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.strengthenImportExportCommodityInspectionWork = .established ∧
        f.standardizeImportExportCommodityInspectionConduct = .established ∧
        f.safeguardPublicInterestAndLawfulRightsOfInterestedParties = .established ∧
        f.promoteSoundDevelopmentOfForeignEconomicAndTradeRelations = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.strengthenImportExportCommodityInspectionWork = .negated ∨
        f.standardizeImportExportCommodityInspectionConduct = .negated ∨
        f.safeguardPublicInterestAndLawfulRightsOfInterestedParties = .negated ∨
        f.promoteSoundDevelopmentOfForeignEconomicAndTradeRelations = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.Purpose
