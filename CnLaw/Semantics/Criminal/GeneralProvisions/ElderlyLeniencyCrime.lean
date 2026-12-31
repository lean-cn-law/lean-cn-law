import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十七条之一：已满七十五周岁的人的从宽处罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十七条之一：

已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚；过失犯罪的，应当从轻或者减轻处罚。

本模块按「年龄 + 故意/过失犯罪 → 从宽处理」核验第17条之一：
已满七十五周岁（75 ≤ 年龄）∧ 故意犯罪 → 可以从轻或者减轻处罚；
已满七十五周岁（75 ≤ 年龄）∧ 过失犯罪 → 应当从轻或者减轻处罚。

本模块不认定立法缺陷。“故意犯罪”“过失犯罪”“从轻或者减轻处罚”的具体裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalElderlyLeniency

open CnLaw CnLaw.Organization

/-! ## 一、第17条之一：已满七十五周岁的人故意犯罪 -/

@[legal_model] structure ElderlyIntentionalCrimeFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 故意犯罪。 -/
  commitsIntentionalCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17_1IntentionalCrime :
    LegalModel (ElderlyIntentionalCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 17 1) "1"
       "已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚；过失犯罪的，应当从轻或者减轻处罚。"
     methods := [.literal]
     conclusion := "已满七十五周岁（75 ≤ 年龄）∧ 故意犯罪的，第17条之一可以从轻或者减轻处罚；二要件之一不成立的不适用本款。"
     scopeNote := "只核第17条之一“已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚”：“故意犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否故意犯罪。"] },
   fun f =>
     f.commitsIntentionalCrime.and (FactStatus.ofBool (decide (75 ≤ f.ageYears)))⟩

theorem art17_1_intentional_crime_iff (f : ElderlyIntentionalCrimeFacts) :
    art17_1IntentionalCrime.expected f = .established ↔
      f.commitsIntentionalCrime = .established ∧ 75 ≤ f.ageYears := by
  unfold art17_1IntentionalCrime
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_1_intentional_crime_negated_iff (f : ElderlyIntentionalCrimeFacts) :
    art17_1IntentionalCrime.expected f = .negated ↔
      f.commitsIntentionalCrime = .negated ∨ f.ageYears < 75 := by
  unfold art17_1IntentionalCrime
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_1_intentional_crime_edges :
    art17_1IntentionalCrime.expected ⟨74, .established⟩ = .negated ∧
    art17_1IntentionalCrime.expected ⟨75, .established⟩ = .established ∧
    art17_1IntentionalCrime.expected ⟨76, .established⟩ = .established ∧
    art17_1IntentionalCrime.expected ⟨75, .negated⟩ = .negated := by
  decide

/-! ## 二、第17条之一：已满七十五周岁的人过失犯罪 -/

@[legal_model] structure ElderlyNegligentCrimeFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 过失犯罪。 -/
  commitsNegligentCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17_1NegligentCrime :
    LegalModel (ElderlyNegligentCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 17 1) "1"
       "过失犯罪的，应当从轻或者减轻处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 17 1) "1"
         "已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚",
         .relatedProvision,
         "第17条之一前半句规定已满七十五周岁的人故意犯罪可以从宽；后半句规定过失犯罪应当从宽。"⟩]
     methods := [.literal]
     conclusion := "已满七十五周岁（75 ≤ 年龄）∧ 过失犯罪的，第17条之一应当从轻或者减轻处罚；二要件之一不成立的不适用本款。"
     scopeNote := "只核第17条之一“已满七十五周岁的人过失犯罪的，应当从轻或者减轻处罚”：“过失犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否过失犯罪。"] },
   fun f =>
     f.commitsNegligentCrime.and (FactStatus.ofBool (decide (75 ≤ f.ageYears)))⟩

theorem art17_1_negligent_crime_iff (f : ElderlyNegligentCrimeFacts) :
    art17_1NegligentCrime.expected f = .established ↔
      f.commitsNegligentCrime = .established ∧ 75 ≤ f.ageYears := by
  unfold art17_1NegligentCrime
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_1_negligent_crime_negated_iff (f : ElderlyNegligentCrimeFacts) :
    art17_1NegligentCrime.expected f = .negated ↔
      f.commitsNegligentCrime = .negated ∨ f.ageYears < 75 := by
  unfold art17_1NegligentCrime
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_1_negligent_crime_edges :
    art17_1NegligentCrime.expected ⟨74, .established⟩ = .negated ∧
    art17_1NegligentCrime.expected ⟨75, .established⟩ = .established ∧
    art17_1NegligentCrime.expected ⟨76, .established⟩ = .established ∧
    art17_1NegligentCrime.expected ⟨75, .negated⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17_1IntentionalCrime.reading.source.provision.article,
        art17_1IntentionalCrime.reading.source.provision.paragraph),
      (art17_1NegligentCrime.reading.source.provision.article,
        art17_1NegligentCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 17 1 : ArticleId), "1"), ((.inserted 17 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（同条前半句），防止辅助法源条文错位。
example : art17_1NegligentCrime.supporting.map
    (fun s => s.provision.article) = [.inserted 17 1] := rfl

end CnLaw.Semantics.CriminalElderlyLeniency
