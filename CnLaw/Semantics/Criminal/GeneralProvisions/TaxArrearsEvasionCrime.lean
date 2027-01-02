import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百零三条：逃避追缴欠税罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百零三条：

纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。

本模块按「构成要件 → 数额档次 → 有期徒刑幅度 → 罚金倍数幅度」核验第203条：
构成要件为“纳税人欠缴应纳税款 ∧ 采取转移或者隐匿财产的手段 ∧ 致使税务机关无法追缴欠缴的税款”；
数额档次：数额在一万元以上不满十万元（10,000 ≤ 数额 < 100,000 元）为基本档；数额在十万元以上（100,000 ≤ 数额）为加重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。拘役不在本模型；
罚金幅度为“欠缴税款一倍以上五倍以下”，即 欠缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 欠缴税款（以分为单位）。

本模块不认定立法缺陷。“转移或者隐匿财产的手段”“致使税务机关无法追缴”“数额”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTaxArrearsEvasion

open CnLaw CnLaw.Organization

/-! ## 一、第203条：逃避追缴欠税罪的构成要件 -/

@[legal_model] structure TaxArrearsEvasionFacts where
  /-- 纳税人欠缴应纳税款。 -/
  owesTax : FactStatus
  /-- 采取转移或者隐匿财产的手段。 -/
  transfersOrConcealsProperty : FactStatus
  /-- 致使税务机关无法追缴欠缴的税款。 -/
  causesUnableToRecover : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art203Elements :
    LegalModel (TaxArrearsEvasionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "纳税人欠缴应纳税款 ∧ 采取转移或者隐匿财产的手段 ∧ 致使税务机关无法追缴欠缴的税款的，第203条逃避追缴欠税罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第203条的构成要件：“欠缴应纳税款”“转移或者隐匿财产的手段”“致使税务机关无法追缴”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否欠缴应纳税款，是否采取转移或者隐匿财产的手段，是否致使税务机关无法追缴欠缴的税款。"] },
   fun f =>
     (f.owesTax.and f.transfersOrConcealsProperty).and f.causesUnableToRecover⟩

theorem art203_elements_iff (f : TaxArrearsEvasionFacts) :
    art203Elements.expected f = .established ↔
      (f.owesTax = .established ∧
        f.transfersOrConcealsProperty = .established ∧
        f.causesUnableToRecover = .established) := by
  unfold art203Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art203_elements_negated_iff (f : TaxArrearsEvasionFacts) :
    art203Elements.expected f = .negated ↔
      (f.owesTax = .negated ∨
        f.transfersOrConcealsProperty = .negated ∨
        f.causesUnableToRecover = .negated) := by
  unfold art203Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art203_elements_edges :
    art203Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art203Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art203Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art203Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art203Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art203Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第203条两档数额：一万元以上不满十万元与十万元以上 -/

@[legal_model] structure TaxArrearsAmountFacts where
  /-- 欠缴的税款数额（元）。 -/
  amountYuan : Nat
  deriving DecidableEq, Repr

@[legal_model] def art203BasicAmountTier :
    LegalModel (TaxArrearsAmountFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役"
     methods := [.literal, .systematic]
     conclusion := "欠缴的税款数额在一万元以上不满十万元（10,000 ≤ 数额 < 100,000 元）的，属第203条基本档数额；否则不属于。"
     scopeNote := "只核第203条基本档数额区间“一万元以上不满十万元”（10,000 ≤ 数额 < 100,000 元）。"
     externalFacts := ["欠缴的税款数额（元）。"] },
   fun f => FactStatus.ofBool (decide (10_000 ≤ f.amountYuan ∧ f.amountYuan < 100_000))⟩

theorem art203_basic_amount_tier_iff (f : TaxArrearsAmountFacts) :
    art203BasicAmountTier.expected f = .established ↔
      10_000 ≤ f.amountYuan ∧ f.amountYuan < 100_000 := by
  unfold art203BasicAmountTier
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_basic_amount_tier_negated_iff (f : TaxArrearsAmountFacts) :
    art203BasicAmountTier.expected f = .negated ↔
      f.amountYuan < 10_000 ∨ 100_000 ≤ f.amountYuan := by
  unfold art203BasicAmountTier
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_basic_amount_tier_edges :
    art203BasicAmountTier.expected ⟨9_999⟩ = .negated ∧
    art203BasicAmountTier.expected ⟨10_000⟩ = .established ∧
    art203BasicAmountTier.expected ⟨99_999⟩ = .established ∧
    art203BasicAmountTier.expected ⟨100_000⟩ = .negated := by
  decide

@[legal_model] def art203AggravatedAmountTier :
    LegalModel (TaxArrearsAmountFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "数额在十万元以上的，处三年以上七年以下有期徒刑"
     methods := [.literal, .systematic]
     conclusion := "欠缴的税款数额在十万元以上（100,000 ≤ 数额 元）的，属第203条加重档数额；否则不属于。"
     scopeNote := "只核第203条加重档数额区间“十万元以上”（100,000 ≤ 数额 元）。"
     externalFacts := ["欠缴的税款数额（元）。"] },
   fun f => FactStatus.ofBool (decide (100_000 ≤ f.amountYuan))⟩

theorem art203_aggravated_amount_tier_iff (f : TaxArrearsAmountFacts) :
    art203AggravatedAmountTier.expected f = .established ↔
      100_000 ≤ f.amountYuan := by
  unfold art203AggravatedAmountTier
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_aggravated_amount_tier_negated_iff (f : TaxArrearsAmountFacts) :
    art203AggravatedAmountTier.expected f = .negated ↔
      f.amountYuan < 100_000 := by
  unfold art203AggravatedAmountTier
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_aggravated_amount_tier_edges :
    art203AggravatedAmountTier.expected ⟨99_999⟩ = .negated ∧
    art203AggravatedAmountTier.expected ⟨100_000⟩ = .established ∧
    art203AggravatedAmountTier.expected ⟨100_001⟩ = .established := by
  decide

theorem art203_amount_tiers_exclusive (f : TaxArrearsAmountFacts) :
    ¬ (art203BasicAmountTier.expected f = .established ∧
        art203AggravatedAmountTier.expected f = .established) := by
  unfold art203BasicAmountTier art203AggravatedAmountTier
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]
  omega

/-! ## 三、第203条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure TaxArrearsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art203BasicFixedTermBounds :
    LegalModel (TaxArrearsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第203条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第203条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第203条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art203_basic_fixed_term_bounds_iff (f : TaxArrearsFixedTermFacts) :
    art203BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art203BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_basic_fixed_term_bounds_negated_iff (f : TaxArrearsFixedTermFacts) :
    art203BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art203BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_basic_fixed_term_bounds_edges :
    art203BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art203BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art203BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art203BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art203AggravatedFixedTermBounds :
    LegalModel (TaxArrearsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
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
     conclusion := "第203条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第203条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art203_aggravated_fixed_term_bounds_iff (f : TaxArrearsFixedTermFacts) :
    art203AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art203AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_aggravated_fixed_term_bounds_negated_iff (f : TaxArrearsFixedTermFacts) :
    art203AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art203AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_aggravated_fixed_term_bounds_edges :
    art203AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art203AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art203AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art203AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第203条罚金倍数幅度：欠缴税款一倍以上五倍以下 -/

@[legal_model] structure TaxArrearsFineFacts where
  /-- 欠缴税款金额（分，1 元 = 100 分）。 -/
  unpaidTaxFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art203FineRatioBounds :
    LegalModel (TaxArrearsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "并处或者单处欠缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金为欠缴税款一倍以上五倍以下（[欠缴税款, 5 × 欠缴税款]）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第203条罚金数额须满足：欠缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 欠缴税款（一倍以上五倍以下，含两端，以分为单位）。"
     scopeNote := "只核第203条罚金占欠缴税款 1 倍至 5 倍的闭区间（第99条以上以下包括本数）。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["欠缴税款金额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (f.unpaidTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.unpaidTaxFen))⟩

theorem art203_fine_ratio_bounds_iff (f : TaxArrearsFineFacts) :
    art203FineRatioBounds.expected f = .established ↔
      f.unpaidTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.unpaidTaxFen := by
  unfold art203FineRatioBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_fine_ratio_bounds_negated_iff (f : TaxArrearsFineFacts) :
    art203FineRatioBounds.expected f = .negated ↔
      f.fineFen < f.unpaidTaxFen ∨ 5 * f.unpaidTaxFen < f.fineFen := by
  unfold art203FineRatioBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_fine_ratio_bounds_edges :
    art203FineRatioBounds.expected ⟨10_000_000, 9_999_999⟩ = .negated ∧
    art203FineRatioBounds.expected ⟨10_000_000, 10_000_000⟩ = .established ∧
    art203FineRatioBounds.expected ⟨10_000_000, 50_000_000⟩ = .established ∧
    art203FineRatioBounds.expected ⟨10_000_000, 50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art203Elements.reading.source.provision.article.base,
        art203Elements.reading.source.provision.paragraph),
      (art203BasicAmountTier.reading.source.provision.article.base,
        art203BasicAmountTier.reading.source.provision.paragraph),
      (art203AggravatedAmountTier.reading.source.provision.article.base,
        art203AggravatedAmountTier.reading.source.provision.paragraph),
      (art203BasicFixedTermBounds.reading.source.provision.article.base,
        art203BasicFixedTermBounds.reading.source.provision.paragraph),
      (art203AggravatedFixedTermBounds.reading.source.provision.article.base,
        art203AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art203FineRatioBounds.reading.source.provision.article.base,
        art203FineRatioBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(203, "1"), (203, "1"), (203, "1"), (203, "1"), (203, "1"), (203, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art203BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art203AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art203FineRatioBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalTaxArrearsEvasion
