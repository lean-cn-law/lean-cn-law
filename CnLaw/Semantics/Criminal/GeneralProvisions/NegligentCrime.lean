import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十五条：过失犯罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十五条：

应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。

过失犯罪，法律有规定的才负刑事责任。

本模块核验第15条的两项规则：
过失犯罪的定义：应当预见自己的行为可能发生危害社会的结果 ∧ （因为疏忽大意而没有预见 或者 已经预见而轻信能够避免） ∧ 以致发生这种结果的 → 是过失犯罪；
过失犯罪的刑事责任：过失犯罪 ∧ 法律有规定的 → 才负刑事责任。
“应当预见”“疏忽大意而没有预见”“轻信能够避免”“危害社会的结果”“法律有规定”的认定，具体罪名的构成要件，不在本模型。

本模块不认定立法缺陷。“应当预见”“疏忽大意而没有预见”“轻信能够避免”“危害社会的结果”“法律有规定”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalNegligentCrime

open CnLaw CnLaw.Organization

/-! ## 一、第15条第一款：过失犯罪的定义（疏忽大意与过于自信） -/

@[legal_model] structure NegligenceDefinitionFacts where
  /-- 应当预见自己的行为可能发生危害社会的结果。 -/
  shouldHaveForeseen : FactStatus
  /-- 因为疏忽大意而没有预见。 -/
  failsToForeseeDueToNegligence : FactStatus
  /-- 已经预见而轻信能够避免。 -/
  foreseesButBelievesCanAvoid : FactStatus
  /-- 以致发生这种结果。 -/
  harmResultOccurs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15NegligentCrimeDefinition :
    LegalModel (NegligenceDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "1"
       "应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。"
     methods := [.literal]
     conclusion := "应当预见自己的行为可能发生危害社会的结果 ∧ （因为疏忽大意而没有预见 或者 已经预见而轻信能够避免） ∧ 以致发生这种结果的，第15条第一款属于过失犯罪；三要件之一不成立的不属于。"
     scopeNote := "只核第15条第一款过失犯罪的定义：“应当预见”“疏忽大意而没有预见”“轻信能够避免”“危害社会的结果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否应当预见自己的行为可能发生危害社会的结果，是否因为疏忽大意而没有预见，是否已经预见而轻信能够避免，是否以致发生这种结果。"] },
   fun f =>
     (f.shouldHaveForeseen.and
        (f.failsToForeseeDueToNegligence.or f.foreseesButBelievesCanAvoid)).and
       f.harmResultOccurs⟩

theorem art15_negligent_crime_definition_iff (f : NegligenceDefinitionFacts) :
    art15NegligentCrimeDefinition.expected f = .established ↔
      (f.shouldHaveForeseen = .established ∧
        (f.failsToForeseeDueToNegligence = .established ∨
          f.foreseesButBelievesCanAvoid = .established) ∧
        f.harmResultOccurs = .established) := by
  unfold art15NegligentCrimeDefinition
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art15_negligent_crime_definition_negated_iff (f : NegligenceDefinitionFacts) :
    art15NegligentCrimeDefinition.expected f = .negated ↔
      ((f.shouldHaveForeseen = .negated ∨
        (f.failsToForeseeDueToNegligence = .negated ∧
          f.foreseesButBelievesCanAvoid = .negated)) ∨
        f.harmResultOccurs = .negated) := by
  unfold art15NegligentCrimeDefinition
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art15_negligent_crime_definition_edges :
    art15NegligentCrimeDefinition.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art15NegligentCrimeDefinition.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art15NegligentCrimeDefinition.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art15NegligentCrimeDefinition.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art15NegligentCrimeDefinition.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art15NegligentCrimeDefinition.expected ⟨.undetermined, .established, .negated, .established⟩ = .undetermined ∧
    art15NegligentCrimeDefinition.expected ⟨.established, .undetermined, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第15条第二款：过失犯罪法律有规定的才负刑事责任 -/

@[legal_model] structure NegligentCrimeLiabilityFacts where
  /-- 过失犯罪。 -/
  commitsNegligentCrime : FactStatus
  /-- 法律有规定。 -/
  lawProvidesForIt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15NegligentCrimeLiability :
    LegalModel (NegligentCrimeLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "2"
       "过失犯罪，法律有规定的才负刑事责任。"
     methods := [.literal]
     conclusion := "过失犯罪 ∧ 法律有规定的，第15条第二款才负刑事责任的要件成立；二要件之一不成立的不适用。"
     scopeNote := "只核第15条第二款“过失犯罪，法律有规定的才负刑事责任”：“法律有规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否过失犯罪，法律是否有规定。"] },
   fun f => f.commitsNegligentCrime.and f.lawProvidesForIt⟩

theorem art15_negligent_crime_liability_iff (f : NegligentCrimeLiabilityFacts) :
    art15NegligentCrimeLiability.expected f = .established ↔
      f.commitsNegligentCrime = .established ∧ f.lawProvidesForIt = .established := by
  unfold art15NegligentCrimeLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art15_negligent_crime_liability_negated_iff (f : NegligentCrimeLiabilityFacts) :
    art15NegligentCrimeLiability.expected f = .negated ↔
      f.commitsNegligentCrime = .negated ∨ f.lawProvidesForIt = .negated := by
  unfold art15NegligentCrimeLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art15_negligent_crime_liability_edges :
    art15NegligentCrimeLiability.expected ⟨.established, .established⟩ = .established ∧
    art15NegligentCrimeLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art15NegligentCrimeLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art15NegligentCrimeLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art15NegligentCrimeDefinition.reading.source.provision.article.base,
        art15NegligentCrimeDefinition.reading.source.provision.paragraph),
      (art15NegligentCrimeLiability.reading.source.provision.article.base,
        art15NegligentCrimeLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(15, "1"), (15, "2")] := rfl

end CnLaw.Semantics.CriminalNegligentCrime
