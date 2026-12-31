import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十二条：刑法溯及力（从旧兼从轻）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十二条：

中华人民共和国成立以后本法施行以前的行为，如果当时的法律不认为是犯罪的，适用当时的法律；如果当时的法律认为是犯罪的，依照本法总则第四章第八节的规定应当追诉的，按照当时的法律追究刑事责任，但是如果本法不认为是犯罪或者处刑较轻的，适用本法。

本法施行以前，依照当时的法律已经作出的生效判决，继续有效。

本模块核验第12条的两款三项规则：
第一款第一种情形：中华人民共和国成立以后本法施行以前的行为 ∧ 当时的法律不认为是犯罪的 → 适用当时的法律；
第一款第二种情形（从旧兼从轻）：中华人民共和国成立以后本法施行以前的行为 ∧ 当时的法律认为是犯罪的 ∧ 依照本法总则第四章第八节的规定应当追诉的 ∧ 本法不认为是犯罪或者处刑较轻的 → 适用本法；否则（本法不认为是犯罪或者处刑较轻不成立）→ 按照当时的法律追究刑事责任；两档互斥；
第二款：本法施行以前，依照当时的法律已经作出的生效判决 → 继续有效。
“当时的法律”“本法总则第四章第八节的规定应当追诉”“处刑较轻”的认定，不在本模型。

本模块不认定立法缺陷。“当时的法律”“依照本法总则第四章第八节的规定应当追诉”“处刑较轻”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRetroactivity

open CnLaw CnLaw.Organization

/-! ## 一、第12条第一款第一句：当时的法律不认为是犯罪的 -/

@[legal_model] structure OldLawNotCrimeFacts where
  /-- 中华人民共和国成立以后本法施行以前的行为。 -/
  actBetweenFoundingAndEffectiveDate : FactStatus
  /-- 当时的法律不认为是犯罪。 -/
  oldLawDeemedNotCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12OldLawNotCrime :
    LegalModel (OldLawNotCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 12 "1"
       "中华人民共和国成立以后本法施行以前的行为，如果当时的法律不认为是犯罪的，适用当时的法律"
     methods := [.literal]
     conclusion := "中华人民共和国成立以后本法施行以前的行为 ∧ 当时的法律不认为是犯罪的，第12条第一款适用当时的法律；二要件之一不成立的不适用。"
     scopeNote := "只核第12条第一款第一种情形的二要件：“当时的法律”及其“不认为是犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中华人民共和国成立以后本法施行以前的行为，是否当时的法律不认为是犯罪。"] },
   fun f => f.actBetweenFoundingAndEffectiveDate.and f.oldLawDeemedNotCrime⟩

theorem art12_old_law_not_crime_iff (f : OldLawNotCrimeFacts) :
    art12OldLawNotCrime.expected f = .established ↔
      f.actBetweenFoundingAndEffectiveDate = .established ∧
        f.oldLawDeemedNotCrime = .established := by
  unfold art12OldLawNotCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art12_old_law_not_crime_negated_iff (f : OldLawNotCrimeFacts) :
    art12OldLawNotCrime.expected f = .negated ↔
      f.actBetweenFoundingAndEffectiveDate = .negated ∨
        f.oldLawDeemedNotCrime = .negated := by
  unfold art12OldLawNotCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_old_law_not_crime_edges :
    art12OldLawNotCrime.expected ⟨.established, .established⟩ = .established ∧
    art12OldLawNotCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art12OldLawNotCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art12OldLawNotCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第12条第一款第二句：从旧兼从轻 -/

@[legal_model] structure OldLawCrimeFacts where
  /-- 中华人民共和国成立以后本法施行以前的行为。 -/
  actBetweenFoundingAndEffectiveDate : FactStatus
  /-- 当时的法律认为是犯罪。 -/
  oldLawDeemedCrime : FactStatus
  /-- 依照本法总则第四章第八节的规定应当追诉。 -/
  prosecutableUnderSectionEight : FactStatus
  /-- 本法不认为是犯罪或者处刑较轻。 -/
  newLawDeemedNotCrimeOrLighter : FactStatus
  deriving DecidableEq, Repr

/-- 第12条第一款第二种情形的两档分量：第一分量为“本法不认为是犯罪或者处刑较轻的，适用本法”（从新从轻），
第二分量为“否则，按照当时的法律追究刑事责任”（从旧）；两档互斥。 -/
@[legal_model] def art12OldLawCrimeTiers :
    LegalModel (OldLawCrimeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 12 "1"
       "如果当时的法律认为是犯罪的，依照本法总则第四章第八节的规定应当追诉的，按照当时的法律追究刑事责任，但是如果本法不认为是犯罪或者处刑较轻的，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "行为发生于中华人民共和国成立以后本法施行以前 ∧ 当时的法律认为是犯罪 ∧ 依照本法总则第四章第八节的规定应当追诉 ∧ 本法不认为是犯罪或者处刑较轻的 → 适用本法；否则 → 按照当时的法律追究刑事责任；两档互斥。"
     scopeNote := "只核第12条第一款第二种情形的两档选择（从旧兼从轻）：“当时的法律”“应当追诉”“处刑较轻”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否行为发生于中华人民共和国成立以后本法施行以前，是否当时的法律认为是犯罪，是否依照本法总则第四章第八节的规定应当追诉，是否本法不认为是犯罪或者处刑较轻。"] },
   fun f =>
     ((((f.actBetweenFoundingAndEffectiveDate.and f.oldLawDeemedCrime).and
        f.prosecutableUnderSectionEight).and f.newLawDeemedNotCrimeOrLighter),
      (((f.actBetweenFoundingAndEffectiveDate.and f.oldLawDeemedCrime).and
        f.prosecutableUnderSectionEight).and f.newLawDeemedNotCrimeOrLighter.not))⟩

theorem art12_old_law_crime_tiers_iff (f : OldLawCrimeFacts) :
    ((art12OldLawCrimeTiers.expected f).1 = .established ↔
      (f.actBetweenFoundingAndEffectiveDate = .established ∧
        f.oldLawDeemedCrime = .established ∧
        f.prosecutableUnderSectionEight = .established ∧
        f.newLawDeemedNotCrimeOrLighter = .established)) ∧
    ((art12OldLawCrimeTiers.expected f).2 = .established ↔
      (f.actBetweenFoundingAndEffectiveDate = .established ∧
        f.oldLawDeemedCrime = .established ∧
        f.prosecutableUnderSectionEight = .established ∧
        f.newLawDeemedNotCrimeOrLighter = .negated)) := by
  unfold art12OldLawCrimeTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art12_old_law_crime_tiers_negated_iff (f : OldLawCrimeFacts) :
    ((art12OldLawCrimeTiers.expected f).1 = .negated ↔
      (f.actBetweenFoundingAndEffectiveDate = .negated ∨
        f.oldLawDeemedCrime = .negated ∨
        f.prosecutableUnderSectionEight = .negated ∨
        f.newLawDeemedNotCrimeOrLighter = .negated)) ∧
    ((art12OldLawCrimeTiers.expected f).2 = .negated ↔
      (f.actBetweenFoundingAndEffectiveDate = .negated ∨
        f.oldLawDeemedCrime = .negated ∨
        f.prosecutableUnderSectionEight = .negated ∨
        f.newLawDeemedNotCrimeOrLighter = .established)) := by
  unfold art12OldLawCrimeTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art12_old_law_crime_tiers_exclusive (f : OldLawCrimeFacts) :
    ¬ ((art12OldLawCrimeTiers.expected f).1 = .established ∧
        (art12OldLawCrimeTiers.expected f).2 = .established) := by
  cases f with
  | mk a o p n => cases a <;> cases o <;> cases p <;> cases n <;> decide

theorem art12_old_law_crime_tiers_edges :
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .established⟩).1 = .established ∧
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .established⟩).2 = .negated ∧
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .negated⟩).1 = .negated ∧
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .negated⟩).2 = .established ∧
    (art12OldLawCrimeTiers.expected ⟨.negated, .established, .established, .established⟩).1 = .negated ∧
    (art12OldLawCrimeTiers.expected ⟨.negated, .established, .established, .established⟩).2 = .negated ∧
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .undetermined⟩).1 = .undetermined ∧
    (art12OldLawCrimeTiers.expected ⟨.established, .established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第12条第二款：已生效判决继续有效 -/

@[legal_model] structure EffectiveJudgmentFacts where
  /-- 本法施行以前，依照当时的法律已经作出的生效判决。 -/
  effectiveJudgmentBeforeEffectiveDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12EffectiveJudgment :
    LegalModel (EffectiveJudgmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 12 "2"
       "本法施行以前，依照当时的法律已经作出的生效判决，继续有效。"
     methods := [.literal]
     conclusion := "本法施行以前，依照当时的法律已经作出的生效判决的，第12条第二款继续有效的适用条件成立；否则不适用。"
     scopeNote := "只核第12条第二款“本法施行以前，依照当时的法律已经作出的生效判决”的适用条件：“生效判决”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否本法施行以前，依照当时的法律已经作出的生效判决。"] },
   fun f => f.effectiveJudgmentBeforeEffectiveDate⟩

theorem art12_effective_judgment_iff (f : EffectiveJudgmentFacts) :
    art12EffectiveJudgment.expected f = .established ↔
      f.effectiveJudgmentBeforeEffectiveDate = .established := by
  unfold art12EffectiveJudgment
  rfl

theorem art12_effective_judgment_negated_iff (f : EffectiveJudgmentFacts) :
    art12EffectiveJudgment.expected f = .negated ↔
      f.effectiveJudgmentBeforeEffectiveDate = .negated := by
  unfold art12EffectiveJudgment
  rfl

theorem art12_effective_judgment_edges :
    art12EffectiveJudgment.expected ⟨.established⟩ = .established ∧
    art12EffectiveJudgment.expected ⟨.negated⟩ = .negated ∧
    art12EffectiveJudgment.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12OldLawNotCrime.reading.source.provision.article.base,
        art12OldLawNotCrime.reading.source.provision.paragraph),
      (art12OldLawCrimeTiers.reading.source.provision.article.base,
        art12OldLawCrimeTiers.reading.source.provision.paragraph),
      (art12EffectiveJudgment.reading.source.provision.article.base,
        art12EffectiveJudgment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1"), (12, "1"), (12, "2")] := rfl

end CnLaw.Semantics.CriminalRetroactivity
