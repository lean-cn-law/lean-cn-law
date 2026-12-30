import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零四条：徇私舞弊不征、少征税款罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零四条：

税务机关的工作人员徇私舞弊，不征或者少征应征税款，致使国家税收遭受重大损失的，处五年以下有期徒刑或者拘役；造成特别重大损失的，处五年以上有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第404条：
构成要件为“税务机关的工作人员徇私舞弊 ∧ （不征应征税款 ∨ 少征应征税款） ∧ 致使国家税收遭受重大损失”；
法定刑分基本档与造成特别重大损失档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“税务机关的工作人员”“徇私舞弊”“应征税款”“重大损失”“特别重大损失”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTaxUnderlevyMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第404条：徇私舞弊不征、少征税款罪的构成要件 -/

@[legal_model] structure TaxUnderlevyMalpracticeFacts where
  /-- 税务机关的工作人员徇私舞弊。 -/
  taxOfficerEngagesInFavoritismAndMalpractice : FactStatus
  /-- 不征应征税款。 -/
  failsToLevyTaxDue : FactStatus
  /-- 少征应征税款。 -/
  leviesLessThanTaxDue : FactStatus
  /-- 致使国家税收遭受重大损失。 -/
  causesMajorLossToStateTaxRevenue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art404Elements :
    LegalModel (TaxUnderlevyMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 404 "1"
       "税务机关的工作人员徇私舞弊，不征或者少征应征税款，致使国家税收遭受重大损失的，处五年以下有期徒刑或者拘役；造成特别重大损失的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "税务机关的工作人员徇私舞弊 ∧ （不征应征税款 ∨ 少征应征税款） ∧ 致使国家税收遭受重大损失的，第404条徇私舞弊不征、少征税款罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第404条的构成要件：“税务机关的工作人员”“徇私舞弊”“应征税款”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否税务机关工作人员徇私舞弊，是否不征或者少征应征税款，是否致使国家税收遭受重大损失。"] },
   fun f =>
     (f.taxOfficerEngagesInFavoritismAndMalpractice.and
       (f.failsToLevyTaxDue.or f.leviesLessThanTaxDue)).and
       f.causesMajorLossToStateTaxRevenue⟩

theorem art404_elements_iff (f : TaxUnderlevyMalpracticeFacts) :
    art404Elements.expected f = .established ↔
      (f.taxOfficerEngagesInFavoritismAndMalpractice = .established ∧
        (f.failsToLevyTaxDue = .established ∨ f.leviesLessThanTaxDue = .established) ∧
        f.causesMajorLossToStateTaxRevenue = .established) := by
  unfold art404Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art404_elements_negated_iff (f : TaxUnderlevyMalpracticeFacts) :
    art404Elements.expected f = .negated ↔
      (f.taxOfficerEngagesInFavoritismAndMalpractice = .negated ∨
        (f.failsToLevyTaxDue = .negated ∧ f.leviesLessThanTaxDue = .negated) ∨
        f.causesMajorLossToStateTaxRevenue = .negated) := by
  unfold art404Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art404_elements_edges :
    art404Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art404Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art404Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art404Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art404Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art404Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art404Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art404Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第404条两档法定刑：基本档与造成特别重大损失档 -/

@[legal_model] structure TaxUnderlevyMalpracticePenaltyFacts where
  /-- 第404条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成特别重大损失。 -/
  causesEspeciallyMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第404条两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“造成特别重大损失的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art404PenaltyTiers :
    LegalModel (TaxUnderlevyMalpracticePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 404 "1"
       "造成特别重大损失的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 404 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第404条前半句规定基本档五年以下有期徒刑或者拘役；后半句规定造成特别重大损失的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成特别重大损失的，处五年以下有期徒刑或者拘役；构成要件成立且造成特别重大损失的，处五年以上有期徒刑。"
     scopeNote := "只核第404条的基本档与造成特别重大损失档选择；“特别重大损失”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第404条构成要件是否成立，是否造成特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLoss.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLoss)⟩

theorem art404_penalty_tiers_iff (f : TaxUnderlevyMalpracticePenaltyFacts) :
    ((art404PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallyMajorLoss = .negated) ∧
    ((art404PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallyMajorLoss = .established) := by
  unfold art404PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art404_penalty_tiers_negated_iff (f : TaxUnderlevyMalpracticePenaltyFacts) :
    ((art404PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallyMajorLoss = .established) ∧
    ((art404PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallyMajorLoss = .negated) := by
  unfold art404PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art404_penalty_tiers_exclusive (f : TaxUnderlevyMalpracticePenaltyFacts) :
    ¬ ((art404PenaltyTiers.expected f).1 = .established ∧
        (art404PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art404_penalty_tiers_edges :
    (art404PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art404PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art404PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art404PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art404PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art404PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art404PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art404PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第404条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure TaxUnderlevyMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art404BasicFixedTermBounds :
    LegalModel (TaxUnderlevyMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 404 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第404条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第404条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第404条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art404_basic_fixed_term_bounds_iff (f : TaxUnderlevyMalpracticeFixedTermFacts) :
    art404BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art404BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art404_basic_fixed_term_bounds_negated_iff (f : TaxUnderlevyMalpracticeFixedTermFacts) :
    art404BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art404BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art404_basic_fixed_term_bounds_edges :
    art404BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art404BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art404BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art404BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art404AggravatedFixedTermBounds :
    LegalModel (TaxUnderlevyMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 404 "1"
       "造成特别重大损失的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第404条加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第404条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art404_aggravated_fixed_term_bounds_iff (f : TaxUnderlevyMalpracticeFixedTermFacts) :
    art404AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art404AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art404_aggravated_fixed_term_bounds_negated_iff (f : TaxUnderlevyMalpracticeFixedTermFacts) :
    art404AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art404AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art404_aggravated_fixed_term_bounds_edges :
    art404AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art404AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art404AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art404AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art404Elements.reading.source.provision.article.base,
        art404Elements.reading.source.provision.paragraph),
      (art404PenaltyTiers.reading.source.provision.article.base,
        art404PenaltyTiers.reading.source.provision.paragraph),
      (art404BasicFixedTermBounds.reading.source.provision.article.base,
        art404BasicFixedTermBounds.reading.source.provision.paragraph),
      (art404AggravatedFixedTermBounds.reading.source.provision.article.base,
        art404AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(404, "1"), (404, "1"), (404, "1"), (404, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art404BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art404AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art404PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [404] := rfl

end CnLaw.Semantics.CriminalTaxUnderlevyMalpractice
