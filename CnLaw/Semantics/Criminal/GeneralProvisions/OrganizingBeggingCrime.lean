import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十二条之一：组织残疾人、儿童乞讨罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百六十二条之一：

以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

本模块按「两档法定刑 → 年龄要件 → 有期徒刑幅度」核验第262条之一：
构成要件：以暴力、胁迫手段 ∧ 组织残疾人或者不满十四周岁的未成年人乞讨；
两档法定刑：情节未达严重 → 三年以下有期徒刑或者拘役，并处罚金；情节严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥；
“不满十四周岁”以年龄数值模型核（年龄 < 14）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）。

本模块不认定立法缺陷。“暴力、胁迫手段”“组织乞讨”“残疾人”“情节严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganizingBegging

open CnLaw CnLaw.Organization

/-! ## 一、第262条之一：两档法定刑 -/

@[legal_model] structure OrganizingBeggingFacts where
  /-- 以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨。 -/
  organizesDisabledOrMinorToBeg : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第262条之一两档法定刑：第一分量为“（情节未达严重的）处三年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art262_1PenaltyTiers :
    LegalModel (OrganizingBeggingFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 1) "1"
       "以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨 ∧ 情节未达严重的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第262条之一基本档与情节严重档的选择：“暴力、胁迫手段”“组织乞讨”“残疾人”“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨，是否情节严重。"] },
   fun f =>
     (f.organizesDisabledOrMinorToBeg.and f.seriousCircumstances.not,
      f.organizesDisabledOrMinorToBeg.and f.seriousCircumstances)⟩

theorem art262_1_penalty_tiers_iff (f : OrganizingBeggingFacts) :
    ((art262_1PenaltyTiers.expected f).1 = .established ↔
      f.organizesDisabledOrMinorToBeg = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art262_1PenaltyTiers.expected f).2 = .established ↔
      f.organizesDisabledOrMinorToBeg = .established ∧ f.seriousCircumstances = .established) := by
  unfold art262_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art262_1_penalty_tiers_negated_iff (f : OrganizingBeggingFacts) :
    ((art262_1PenaltyTiers.expected f).1 = .negated ↔
      f.organizesDisabledOrMinorToBeg = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art262_1PenaltyTiers.expected f).2 = .negated ↔
      f.organizesDisabledOrMinorToBeg = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art262_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art262_1_penalty_tiers_exclusive (f : OrganizingBeggingFacts) :
    ¬ ((art262_1PenaltyTiers.expected f).1 = .established ∧
        (art262_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk o s => cases o <;> cases s <;> decide

theorem art262_1_penalty_tiers_edges :
    (art262_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art262_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art262_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art262_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art262_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art262_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art262_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第262条之一：不满十四周岁的未成年人（年龄数值模型） -/

@[legal_model] structure MinorBeggarAgeFacts where
  /-- 被组织乞讨者年龄（周岁）。 -/
  beggarAgeYears : Nat
  /-- 组织其乞讨。 -/
  organizesBegging : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art262_1MinorBeggingAge :
    LegalModel (MinorBeggarAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 1) "1"
       "不满十四周岁的未成年人"
     methods := [.literal]
     conclusion := "组织乞讨 ∧ 被组织者年龄 < 14 周岁的，属于第262条之一“不满十四周岁的未成年人”要件；二要件之一不成立的不属于。"
     scopeNote := "只核第262条之一“不满十四周岁的未成年人”的年龄要件；被组织者身份与组织行为由外部事实或有权解释核定。"
     externalFacts := ["被组织乞讨者年龄（周岁），是否组织其乞讨。"] },
   fun f =>
     f.organizesBegging.and (FactStatus.ofBool (decide (f.beggarAgeYears < 14)))⟩

theorem art262_1_minor_begging_age_iff (f : MinorBeggarAgeFacts) :
    art262_1MinorBeggingAge.expected f = .established ↔
      f.organizesBegging = .established ∧ f.beggarAgeYears < 14 := by
  unfold art262_1MinorBeggingAge
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art262_1_minor_begging_age_negated_iff (f : MinorBeggarAgeFacts) :
    art262_1MinorBeggingAge.expected f = .negated ↔
      f.organizesBegging = .negated ∨ 14 ≤ f.beggarAgeYears := by
  unfold art262_1MinorBeggingAge
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art262_1_minor_begging_age_edges :
    art262_1MinorBeggingAge.expected ⟨13, .established⟩ = .established ∧
    art262_1MinorBeggingAge.expected ⟨14, .established⟩ = .negated ∧
    art262_1MinorBeggingAge.expected ⟨13, .negated⟩ = .negated := by
  decide

/-! ## 三、第262条之一有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure OrganizingBeggingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art262_1BasicFixedTermBounds :
    LegalModel (OrganizingBeggingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第262条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第262条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第262条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art262_1_basic_fixed_term_bounds_iff (f : OrganizingBeggingFixedTermFacts) :
    art262_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art262_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_1_basic_fixed_term_bounds_negated_iff (f : OrganizingBeggingFixedTermFacts) :
    art262_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art262_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_1_basic_fixed_term_bounds_edges :
    art262_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art262_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art262_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art262_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art262_1AggravatedFixedTermBounds :
    LegalModel (OrganizingBeggingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 1) "1"
       "处三年以上七年以下有期徒刑"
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
     conclusion := "第262条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第262条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art262_1_aggravated_fixed_term_bounds_iff (f : OrganizingBeggingFixedTermFacts) :
    art262_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art262_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_1_aggravated_fixed_term_bounds_negated_iff (f : OrganizingBeggingFixedTermFacts) :
    art262_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art262_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_1_aggravated_fixed_term_bounds_edges :
    art262_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art262_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art262_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art262_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art262_1PenaltyTiers.reading.source.provision.article,
        art262_1PenaltyTiers.reading.source.provision.paragraph),
      (art262_1MinorBeggingAge.reading.source.provision.article,
        art262_1MinorBeggingAge.reading.source.provision.paragraph),
      (art262_1BasicFixedTermBounds.reading.source.provision.article,
        art262_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art262_1AggravatedFixedTermBounds.reading.source.provision.article,
        art262_1AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 262 1 : ArticleId), "1"), ((.inserted 262 1 : ArticleId), "1"),
       ((.inserted 262 1 : ArticleId), "1"), ((.inserted 262 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art262_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art262_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalOrganizingBegging
