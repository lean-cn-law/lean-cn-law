import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第三十条：格式条款的解释规则

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第三十条：

采用保险人提供的格式条款订立的保险合同，保险人与投保人、被保险人或者受益人对合同条款有争议的，应当按照通常理解予以解释。对合同条款有两种以上解释的，人民法院或者仲裁机构应当作出有利于被保险人和受益人的解释。

本模块分句核验第30条：
- 第一句：采用保险人提供的格式条款 ∧ 对合同条款有争议 ∧ 按照通常理解予以解释 → 第一句要求成立。
- 第二句：采用保险人提供的格式条款 ∧ 对合同条款有两种以上解释 ∧ 人民法院或者仲裁机构作出有利于被保险人和受益人的解释 → 第二句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 30, "1"⟩
  quotation := "采用保险人提供的格式条款订立的保险合同，保险人与投保人、被保险人或者受益人对合同条款有争议的，应当按照通常理解予以解释。对合同条款有两种以上解释的，人民法院或者仲裁机构应当作出有利于被保险人和受益人的解释。"

@[legal_model] structure OrdinaryUnderstandingFacts where
  /-- 采用保险人提供的格式条款订立保险合同。 -/
  contractUsesInsurerStandardTerms : FactStatus
  /-- 保险人与投保人、被保险人或者受益人对合同条款有争议。 -/
  disputeOverContractClause : FactStatus
  /-- 按照通常理解予以解释。 -/
  interpretedPerOrdinaryUnderstanding : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30OrdinaryUnderstanding :
    LegalModel (OrdinaryUnderstandingFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "采用保险人提供的格式条款 ∧ 对合同条款有争议 ∧ 按照通常理解予以解释的，第30条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第30条第一句三要件：格式条款、争议及通常理解解释的认定由外部事实或有权解释核定。"
     externalFacts := ["是否采用保险人提供的格式条款订立保险合同，当事人对合同条款是否有争议，是否按照通常理解予以解释。"] },
   fun f =>
     (f.contractUsesInsurerStandardTerms.and f.disputeOverContractClause).and
       f.interpretedPerOrdinaryUnderstanding⟩

theorem art30_ordinary_understanding_iff (f : OrdinaryUnderstandingFacts) :
    art30OrdinaryUnderstanding.expected f = .established ↔
      (f.contractUsesInsurerStandardTerms = .established ∧
        f.disputeOverContractClause = .established ∧
        f.interpretedPerOrdinaryUnderstanding = .established) := by
  unfold art30OrdinaryUnderstanding
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art30_ordinary_understanding_negated_iff (f : OrdinaryUnderstandingFacts) :
    art30OrdinaryUnderstanding.expected f = .negated ↔
      (f.contractUsesInsurerStandardTerms = .negated ∨
        f.disputeOverContractClause = .negated ∨
        f.interpretedPerOrdinaryUnderstanding = .negated) := by
  unfold art30OrdinaryUnderstanding
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art30_ordinary_understanding_edges :
    art30OrdinaryUnderstanding.expected ⟨.established, .established, .established⟩ = .established ∧
    art30OrdinaryUnderstanding.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art30OrdinaryUnderstanding.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art30OrdinaryUnderstanding.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art30OrdinaryUnderstanding.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure FavorableInterpretationFacts where
  /-- 采用保险人提供的格式条款订立保险合同。 -/
  contractUsesInsurerStandardTerms : FactStatus
  /-- 对合同条款有两种以上解释。 -/
  twoOrMoreClauseInterpretations : FactStatus
  /-- 人民法院或者仲裁机构作出有利于被保险人和受益人的解释。 -/
  courtOrArbitrationFavorsInsuredAndBeneficiary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30FavorableInterpretation :
    LegalModel (FavorableInterpretationFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "采用保险人提供的格式条款 ∧ 对合同条款有两种以上解释 ∧ 人民法院或者仲裁机构作出有利于被保险人和受益人解释的，第30条第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第30条第二句三要件：格式条款、两种以上解释及有利解释的认定由外部事实或有权解释核定。"
     externalFacts := ["是否采用保险人提供的格式条款订立保险合同，合同条款是否有两种以上解释，人民法院或者仲裁机构是否作出有利于被保险人和受益人的解释。"] },
   fun f =>
     (f.contractUsesInsurerStandardTerms.and f.twoOrMoreClauseInterpretations).and
       f.courtOrArbitrationFavorsInsuredAndBeneficiary⟩

theorem art30_favorable_interpretation_iff (f : FavorableInterpretationFacts) :
    art30FavorableInterpretation.expected f = .established ↔
      (f.contractUsesInsurerStandardTerms = .established ∧
        f.twoOrMoreClauseInterpretations = .established ∧
        f.courtOrArbitrationFavorsInsuredAndBeneficiary = .established) := by
  unfold art30FavorableInterpretation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art30_favorable_interpretation_negated_iff (f : FavorableInterpretationFacts) :
    art30FavorableInterpretation.expected f = .negated ↔
      (f.contractUsesInsurerStandardTerms = .negated ∨
        f.twoOrMoreClauseInterpretations = .negated ∨
        f.courtOrArbitrationFavorsInsuredAndBeneficiary = .negated) := by
  unfold art30FavorableInterpretation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art30_favorable_interpretation_edges :
    art30FavorableInterpretation.expected ⟨.established, .established, .established⟩ = .established ∧
    art30FavorableInterpretation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art30FavorableInterpretation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art30FavorableInterpretation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art30FavorableInterpretation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30OrdinaryUnderstanding.reading.source.provision.article.base,
        art30OrdinaryUnderstanding.reading.source.provision.paragraph),
     (art30FavorableInterpretation.reading.source.provision.article.base,
        art30FavorableInterpretation.reading.source.provision.paragraph)] =
      [(30, "1"), (30, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation
