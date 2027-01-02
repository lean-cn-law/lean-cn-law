import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百九十九条之一：枉法仲裁罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百九十九条之一：

依法承担仲裁职责的人员，在仲裁活动中故意违背事实和法律作枉法裁决，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑。

本模块按「两档法定刑 → 有期徒刑幅度」核验第399条之一：
构成要件：依法承担仲裁职责的人员在仲裁活动中故意违背事实和法律作枉法裁决；
两档法定刑：情节严重（未达特别严重）→ 三年以下有期徒刑或者拘役；情节特别严重 → 三年以上七年以下有期徒刑；两档互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）；拘役不在本模型。

本模块不认定立法缺陷。“依法承担仲裁职责的人员”“仲裁活动”“故意违背事实和法律作枉法裁决”“情节严重”“情节特别严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalArbitrationMisconduct

open CnLaw CnLaw.Organization

/-! ## 一、第399条之一：两档法定刑 -/

@[legal_model] structure ArbitrationMisconductFacts where
  /-- 依法承担仲裁职责的人员，在仲裁活动中故意违背事实和法律作枉法裁决。 -/
  arbitratorPervertsLawInArbitration : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第399条之一两档法定刑：第一分量为“情节严重的（未达特别严重），处三年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art399_1PenaltyTiers :
    LegalModel (ArbitrationMisconductFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 399 1) "1"
       "依法承担仲裁职责的人员，在仲裁活动中故意违背事实和法律作枉法裁决，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "依法承担仲裁职责的人员在仲裁活动中故意违背事实和法律作枉法裁决 ∧ 情节严重 ∧ 未达特别严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑；两档互斥。"
     scopeNote := "只核第399条之一基本档与情节特别严重档的选择：“依法承担仲裁职责的人员”“仲裁活动”“故意违背事实和法律作枉法裁决”“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“情节特别严重”按第399条之一两档法定刑文义视为与“情节严重”互斥的独立档次。"]
     externalFacts := ["是否依法承担仲裁职责的人员在仲裁活动中故意违背事实和法律作枉法裁决，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.arbitratorPervertsLawInArbitration.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances.not,
      f.arbitratorPervertsLawInArbitration.and f.especiallySeriousCircumstances)⟩

theorem art399_1_penalty_tiers_iff (f : ArbitrationMisconductFacts) :
    ((art399_1PenaltyTiers.expected f).1 = .established ↔
      (f.arbitratorPervertsLawInArbitration = .established ∧
        f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated)) ∧
    ((art399_1PenaltyTiers.expected f).2 = .established ↔
      (f.arbitratorPervertsLawInArbitration = .established ∧
        f.especiallySeriousCircumstances = .established)) := by
  unfold art399_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art399_1_penalty_tiers_negated_iff (f : ArbitrationMisconductFacts) :
    ((art399_1PenaltyTiers.expected f).1 = .negated ↔
      (f.arbitratorPervertsLawInArbitration = .negated ∨
        f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established)) ∧
    ((art399_1PenaltyTiers.expected f).2 = .negated ↔
      (f.arbitratorPervertsLawInArbitration = .negated ∨
        f.especiallySeriousCircumstances = .negated)) := by
  unfold art399_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art399_1_penalty_tiers_exclusive (f : ArbitrationMisconductFacts) :
    ¬ ((art399_1PenaltyTiers.expected f).1 = .established ∧
        (art399_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk a s t => cases a <;> cases s <;> cases t <;> decide

theorem art399_1_penalty_tiers_edges :
    (art399_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art399_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art399_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art399_1PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art399_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .negated ∧
    (art399_1PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art399_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art399_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第399条之一有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ArbitrationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art399_1BasicFixedTermBounds :
    LegalModel (ArbitrationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 399 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第399条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第399条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第399条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art399_1_basic_fixed_term_bounds_iff (f : ArbitrationFixedTermFacts) :
    art399_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art399_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art399_1_basic_fixed_term_bounds_negated_iff (f : ArbitrationFixedTermFacts) :
    art399_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art399_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art399_1_basic_fixed_term_bounds_edges :
    art399_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art399_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art399_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art399_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art399_1AggravatedFixedTermBounds :
    LegalModel (ArbitrationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 399 1) "1"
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
     conclusion := "第399条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第399条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art399_1_aggravated_fixed_term_bounds_iff (f : ArbitrationFixedTermFacts) :
    art399_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art399_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art399_1_aggravated_fixed_term_bounds_negated_iff (f : ArbitrationFixedTermFacts) :
    art399_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art399_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art399_1_aggravated_fixed_term_bounds_edges :
    art399_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art399_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art399_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art399_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art399_1PenaltyTiers.reading.source.provision.article,
        art399_1PenaltyTiers.reading.source.provision.paragraph),
      (art399_1BasicFixedTermBounds.reading.source.provision.article,
        art399_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art399_1AggravatedFixedTermBounds.reading.source.provision.article,
        art399_1AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 399 1 : ArticleId), "1"), ((.inserted 399 1 : ArticleId), "1"),
       ((.inserted 399 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art399_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art399_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalArbitrationMisconduct
