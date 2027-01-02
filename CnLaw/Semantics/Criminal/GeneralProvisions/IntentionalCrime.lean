import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十四条：故意犯罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十四条：

明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。

故意犯罪，应当负刑事责任。

本模块核验第14条的两项规则：
故意犯罪的定义：明知自己的行为会发生危害社会的结果 ∧ 希望或者放任这种结果发生 ∧ 因而构成犯罪的 → 是故意犯罪；
故意犯罪的刑事责任：故意犯罪的 → 应当负刑事责任。
“明知”“希望或者放任”“危害社会的结果”“因而构成犯罪”的认定，第13条犯罪定义与具体罪名的构成要件，不在本模型。

本模块不认定立法缺陷。“明知”“希望或者放任”“危害社会的结果”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIntentionalCrime

open CnLaw CnLaw.Organization

/-! ## 一、第14条第一款：故意犯罪的定义 -/

@[legal_model] structure IntentionalCrimeDefinitionFacts where
  /-- 明知自己的行为会发生危害社会的结果。 -/
  knowsResultWillOccur : FactStatus
  /-- 希望或者放任这种结果发生。 -/
  hopesOrAllowsResult : FactStatus
  /-- 因而构成犯罪。 -/
  constitutesCrimeDueToIt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14IntentionalCrimeDefinition :
    LegalModel (IntentionalCrimeDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "1"
       "明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。"
     methods := [.literal]
     conclusion := "明知自己的行为会发生危害社会的结果 ∧ 希望或者放任这种结果发生 ∧ 因而构成犯罪的，第14条第一款属于故意犯罪；三要件之一不成立的不属于。"
     scopeNote := "只核第14条第一款故意犯罪的定义：“明知”“希望或者放任”“危害社会的结果”“因而构成犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否明知自己的行为会发生危害社会的结果，是否希望或者放任这种结果发生，是否因而构成犯罪。"] },
   fun f =>
     (f.knowsResultWillOccur.and f.hopesOrAllowsResult).and
       f.constitutesCrimeDueToIt⟩

theorem art14_intentional_crime_definition_iff (f : IntentionalCrimeDefinitionFacts) :
    art14IntentionalCrimeDefinition.expected f = .established ↔
      (f.knowsResultWillOccur = .established ∧
        f.hopesOrAllowsResult = .established ∧
        f.constitutesCrimeDueToIt = .established) := by
  unfold art14IntentionalCrimeDefinition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_intentional_crime_definition_negated_iff (f : IntentionalCrimeDefinitionFacts) :
    art14IntentionalCrimeDefinition.expected f = .negated ↔
      (f.knowsResultWillOccur = .negated ∨
        f.hopesOrAllowsResult = .negated ∨
        f.constitutesCrimeDueToIt = .negated) := by
  unfold art14IntentionalCrimeDefinition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_intentional_crime_definition_edges :
    art14IntentionalCrimeDefinition.expected ⟨.established, .established, .established⟩ = .established ∧
    art14IntentionalCrimeDefinition.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art14IntentionalCrimeDefinition.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art14IntentionalCrimeDefinition.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art14IntentionalCrimeDefinition.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art14IntentionalCrimeDefinition.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第14条第二款：故意犯罪应当负刑事责任 -/

@[legal_model] structure IntentionalCrimeLiabilityFacts where
  /-- 故意犯罪。 -/
  commitsIntentionalCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14IntentionalCrimeLiability :
    LegalModel (IntentionalCrimeLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "2"
       "故意犯罪，应当负刑事责任。"
     methods := [.literal]
     conclusion := "故意犯罪的，第14条第二款应当负刑事责任的适用条件成立；否则不适用。"
     scopeNote := "只核第14条第二款“故意犯罪，应当负刑事责任”的适用条件：“故意犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否故意犯罪。"] },
   fun f => f.commitsIntentionalCrime⟩

theorem art14_intentional_crime_liability_iff (f : IntentionalCrimeLiabilityFacts) :
    art14IntentionalCrimeLiability.expected f = .established ↔
      f.commitsIntentionalCrime = .established := by
  unfold art14IntentionalCrimeLiability
  rfl

theorem art14_intentional_crime_liability_negated_iff (f : IntentionalCrimeLiabilityFacts) :
    art14IntentionalCrimeLiability.expected f = .negated ↔
      f.commitsIntentionalCrime = .negated := by
  unfold art14IntentionalCrimeLiability
  rfl

theorem art14_intentional_crime_liability_edges :
    art14IntentionalCrimeLiability.expected ⟨.established⟩ = .established ∧
    art14IntentionalCrimeLiability.expected ⟨.negated⟩ = .negated ∧
    art14IntentionalCrimeLiability.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14IntentionalCrimeDefinition.reading.source.provision.article.base,
        art14IntentionalCrimeDefinition.reading.source.provision.paragraph),
      (art14IntentionalCrimeLiability.reading.source.provision.article.base,
        art14IntentionalCrimeLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1"), (14, "2")] := rfl

end CnLaw.Semantics.CriminalIntentionalCrime
