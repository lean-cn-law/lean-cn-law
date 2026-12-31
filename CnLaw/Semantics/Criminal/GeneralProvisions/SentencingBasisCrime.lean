import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十一条：量刑的根据

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第六十一条：

对于犯罪分子决定刑罚的时候，应当根据犯罪的事实、犯罪的性质、情节和对于社会的危害程度，依照本法的有关规定判处。

本模块核验第61条量刑根据的四项要素：决定刑罚时应当根据犯罪的事实 ∧ 犯罪的性质 ∧ 情节 ∧ 对于社会的危害程度，依照本法的有关规定判处。
“犯罪的事实”“犯罪的性质”“情节”“对于社会的危害程度”的认定，“依照本法的有关规定”的具体条文适用，均不在本模型。

本模块不认定立法缺陷。“犯罪的事实”“犯罪的性质”“情节”“对于社会的危害程度”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSentencingBasis

open CnLaw CnLaw.Organization

/-! ## 第61条：量刑根据的四项要素 -/

@[legal_model] structure SentencingBasisFacts where
  /-- 犯罪的事实。 -/
  factsOfCrime : FactStatus
  /-- 犯罪的性质。 -/
  natureOfCrime : FactStatus
  /-- 情节。 -/
  circumstancesOfCrime : FactStatus
  /-- 对于社会的危害程度。 -/
  degreeOfSocialHarm : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61SentencingBasis :
    LegalModel (SentencingBasisFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 61 "1"
       "对于犯罪分子决定刑罚的时候，应当根据犯罪的事实、犯罪的性质、情节和对于社会的危害程度，依照本法的有关规定判处。"
     methods := [.literal]
     conclusion := "决定刑罚时根据犯罪的事实 ∧ 犯罪的性质 ∧ 情节 ∧ 对于社会的危害程度的，第61条量刑根据的要求获得满足；四要素之一不成立的不满足。"
     scopeNote := "只核第61条量刑根据的四项要素：“犯罪的事实”“犯罪的性质”“情节”“对于社会的危害程度”的认定与“依照本法的有关规定”的具体条文适用由外部事实或有权解释核定。"
     externalFacts := ["是否考量犯罪的事实、犯罪的性质、情节和对于社会的危害程度。"] },
   fun f =>
     ((f.factsOfCrime.and f.natureOfCrime).and f.circumstancesOfCrime).and
       f.degreeOfSocialHarm⟩

theorem art61_sentencing_basis_iff (f : SentencingBasisFacts) :
    art61SentencingBasis.expected f = .established ↔
      (f.factsOfCrime = .established ∧
        f.natureOfCrime = .established ∧
        f.circumstancesOfCrime = .established ∧
        f.degreeOfSocialHarm = .established) := by
  unfold art61SentencingBasis
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art61_sentencing_basis_negated_iff (f : SentencingBasisFacts) :
    art61SentencingBasis.expected f = .negated ↔
      (f.factsOfCrime = .negated ∨
        f.natureOfCrime = .negated ∨
        f.circumstancesOfCrime = .negated ∨
        f.degreeOfSocialHarm = .negated) := by
  unfold art61SentencingBasis
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art61_sentencing_basis_edges :
    art61SentencingBasis.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art61SentencingBasis.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art61SentencingBasis.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art61SentencingBasis.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art61SentencingBasis.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art61SentencingBasis.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art61SentencingBasis.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art61SentencingBasis.reading.source.provision.article.base,
        art61SentencingBasis.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(61, "1")] := rfl

end CnLaw.Semantics.CriminalSentencingBasis
