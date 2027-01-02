import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十四条：接送不合格兵员罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章第三百七十四条：

在征兵工作中徇私舞弊，接送不合格兵员，情节严重的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第374条：
构成要件为“在征兵工作中徇私舞弊 ∧ 接送不合格兵员 ∧ 情节严重”；
法定刑分基本档与造成特别严重后果档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“征兵工作”“徇私舞弊”“不合格兵员”“情节严重”“特别严重后果”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalConscriptionMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第374条：接送不合格兵员罪的构成要件 -/

@[legal_model] structure ConscriptionMalpracticeFacts where
  /-- 在征兵工作中徇私舞弊。 -/
  engagesInFavoritismAndMalpracticeInConscription : FactStatus
  /-- 接送不合格兵员。 -/
  acceptsOrTransportsUnqualifiedRecruits : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art374Elements :
    LegalModel (ConscriptionMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 374 "1"
       "在征兵工作中徇私舞弊，接送不合格兵员，情节严重的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "在征兵工作中徇私舞弊 ∧ 接送不合格兵员 ∧ 情节严重的，第374条接送不合格兵员罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第374条的构成要件：“征兵工作”“徇私舞弊”“不合格兵员”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在征兵工作中徇私舞弊，是否接送不合格兵员，是否情节严重。"] },
   fun f =>
     (f.engagesInFavoritismAndMalpracticeInConscription.and
       f.acceptsOrTransportsUnqualifiedRecruits).and f.seriousCircumstances⟩

theorem art374_elements_iff (f : ConscriptionMalpracticeFacts) :
    art374Elements.expected f = .established ↔
      (f.engagesInFavoritismAndMalpracticeInConscription = .established ∧
        f.acceptsOrTransportsUnqualifiedRecruits = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art374Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art374_elements_negated_iff (f : ConscriptionMalpracticeFacts) :
    art374Elements.expected f = .negated ↔
      (f.engagesInFavoritismAndMalpracticeInConscription = .negated ∨
        f.acceptsOrTransportsUnqualifiedRecruits = .negated ∨
          f.seriousCircumstances = .negated) := by
  unfold art374Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art374_elements_edges :
    art374Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art374Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art374Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art374Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art374Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art374Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第374条两档法定刑：基本档与造成特别严重后果档 -/

@[legal_model] structure ConscriptionMalpracticePenaltyFacts where
  /-- 第374条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成特别严重后果。 -/
  causesParticularlySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第374条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“造成特别严重后果的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art374PenaltyTiers :
    LegalModel (ConscriptionMalpracticePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 374 "1"
       "造成特别严重后果的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 374 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第374条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定造成特别严重后果的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成特别严重后果的，处三年以下有期徒刑或者拘役；构成要件成立且造成特别严重后果的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第374条的基本档与造成特别严重后果档选择；“特别严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第374条构成要件是否成立，是否造成特别严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesParticularlySeriousConsequences.not,
      f.elementsEstablished.and f.causesParticularlySeriousConsequences)⟩

theorem art374_penalty_tiers_iff (f : ConscriptionMalpracticePenaltyFacts) :
    ((art374PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesParticularlySeriousConsequences = .negated) ∧
    ((art374PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesParticularlySeriousConsequences = .established) := by
  unfold art374PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art374_penalty_tiers_negated_iff (f : ConscriptionMalpracticePenaltyFacts) :
    ((art374PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesParticularlySeriousConsequences = .established) ∧
    ((art374PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesParticularlySeriousConsequences = .negated) := by
  unfold art374PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art374_penalty_tiers_exclusive (f : ConscriptionMalpracticePenaltyFacts) :
    ¬ ((art374PenaltyTiers.expected f).1 = .established ∧
        (art374PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art374_penalty_tiers_edges :
    (art374PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art374PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art374PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art374PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art374PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art374PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art374PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art374PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第374条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ConscriptionMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art374BasicFixedTermBounds :
    LegalModel (ConscriptionMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 374 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第374条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第374条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第374条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art374_basic_fixed_term_bounds_iff (f : ConscriptionMalpracticeFixedTermFacts) :
    art374BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art374BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art374_basic_fixed_term_bounds_negated_iff (f : ConscriptionMalpracticeFixedTermFacts) :
    art374BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art374BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art374_basic_fixed_term_bounds_edges :
    art374BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art374BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art374BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art374BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art374AggravatedFixedTermBounds :
    LegalModel (ConscriptionMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 374 "1"
       "造成特别严重后果的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第374条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第374条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art374_aggravated_fixed_term_bounds_iff (f : ConscriptionMalpracticeFixedTermFacts) :
    art374AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art374AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art374_aggravated_fixed_term_bounds_negated_iff
    (f : ConscriptionMalpracticeFixedTermFacts) :
    art374AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art374AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art374_aggravated_fixed_term_bounds_edges :
    art374AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art374AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art374AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art374AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art374Elements.reading.source.provision.article.base,
        art374Elements.reading.source.provision.paragraph),
      (art374PenaltyTiers.reading.source.provision.article.base,
        art374PenaltyTiers.reading.source.provision.paragraph),
      (art374BasicFixedTermBounds.reading.source.provision.article.base,
        art374BasicFixedTermBounds.reading.source.provision.paragraph),
      (art374AggravatedFixedTermBounds.reading.source.provision.article.base,
        art374AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(374, "1"), (374, "1"), (374, "1"), (374, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art374BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art374AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art374PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [374] := rfl

end CnLaw.Semantics.CriminalConscriptionMalpractice
