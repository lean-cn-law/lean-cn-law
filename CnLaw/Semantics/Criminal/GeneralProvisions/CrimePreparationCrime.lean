import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十二条：犯罪预备

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二十二条：

第一款：为了犯罪，准备工具、制造条件的，是犯罪预备。

第二款：对于预备犯，可以比照既遂犯从轻、减轻处罚或者免除处罚。

本模块按「构成要件」核验第22条：为了犯罪 ∧ （准备工具 ∨ 制造条件）的，构成犯罪预备。
第二款“对于预备犯，可以比照既遂犯从轻、减轻处罚或者免除处罚”的从宽裁量，以及预备与未遂、中止的界分，不在本模型。

本模块不认定立法缺陷。“为了犯罪”“准备工具”“制造条件”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCrimePreparation

open CnLaw CnLaw.Organization

/-! ## 第22条第一款：犯罪预备的构成要件 -/

@[legal_model] structure CrimePreparationFacts where
  /-- 为了犯罪。 -/
  forThePurposeOfCrime : FactStatus
  /-- 准备工具。 -/
  preparesTools : FactStatus
  /-- 制造条件。 -/
  createsConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22Preparation :
    LegalModel (CrimePreparationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 22 "1"
       "为了犯罪，准备工具、制造条件的，是犯罪预备。"
     methods := [.literal]
     conclusion := "为了犯罪 ∧ （准备工具 ∨ 制造条件）的，第22条第一款犯罪预备成立；二要件之一不成立的不成立。"
     scopeNote := "只核第22条第一款犯罪预备的构成要件：“为了犯罪”“准备工具”“制造条件”的认定由外部事实或有权解释核定；第二款从宽裁量不在本模型。"
     externalFacts := ["是否为了犯罪，是否准备工具或者制造条件。"] },
   fun f => f.forThePurposeOfCrime.and (f.preparesTools.or f.createsConditions)⟩

theorem art22_preparation_iff (f : CrimePreparationFacts) :
    art22Preparation.expected f = .established ↔
      (f.forThePurposeOfCrime = .established ∧
        (f.preparesTools = .established ∨ f.createsConditions = .established)) := by
  unfold art22Preparation
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art22_preparation_negated_iff (f : CrimePreparationFacts) :
    art22Preparation.expected f = .negated ↔
      (f.forThePurposeOfCrime = .negated ∨
        (f.preparesTools = .negated ∧ f.createsConditions = .negated)) := by
  unfold art22Preparation
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art22_preparation_edges :
    art22Preparation.expected ⟨.established, .established, .negated⟩ = .established ∧
    art22Preparation.expected ⟨.established, .negated, .established⟩ = .established ∧
    art22Preparation.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art22Preparation.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art22Preparation.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art22Preparation.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22Preparation.reading.source.provision.article.base,
        art22Preparation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.CriminalCrimePreparation
