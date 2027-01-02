import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百零二条：抗税罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百零二条：

以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金倍数幅度」核验第202条：
构成要件为“以暴力、威胁方法 ∧ 拒不缴纳税款”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。拘役不在本模型；
罚金幅度为“拒缴税款一倍以上五倍以下”，即 拒缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 拒缴税款（以分为单位）。

本模块不认定立法缺陷。“暴力、威胁方法”“拒不缴纳税款”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTaxResistance

open CnLaw CnLaw.Organization

/-! ## 一、第202条：抗税罪的构成要件 -/

@[legal_model] structure TaxResistanceFacts where
  /-- 以暴力、威胁方法。 -/
  usesViolenceOrThreats : FactStatus
  /-- 拒不缴纳税款。 -/
  refusesToPayTax : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art202Elements :
    LegalModel (TaxResistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "以暴力、威胁方法 ∧ 拒不缴纳税款的，第202条抗税罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第202条的构成要件：“暴力、威胁方法”“拒不缴纳税款”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以暴力、威胁方法，是否拒不缴纳税款。"] },
   fun f => f.usesViolenceOrThreats.and f.refusesToPayTax⟩

theorem art202_elements_iff (f : TaxResistanceFacts) :
    art202Elements.expected f = .established ↔
      f.usesViolenceOrThreats = .established ∧ f.refusesToPayTax = .established := by
  unfold art202Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art202_elements_negated_iff (f : TaxResistanceFacts) :
    art202Elements.expected f = .negated ↔
      f.usesViolenceOrThreats = .negated ∨ f.refusesToPayTax = .negated := by
  unfold art202Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art202_elements_edges :
    art202Elements.expected ⟨.established, .established⟩ = .established ∧
    art202Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art202Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art202Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第202条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure TaxResistancePenaltyFacts where
  /-- 第202条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第202条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金”加重档。 -/
@[legal_model] def art202PenaltyTiers :
    LegalModel (TaxResistancePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
         "处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金",
         .relatedProvision,
         "第202条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定情节严重的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达严重的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；构成要件成立且情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。"
     scopeNote := "只核第202条基本档与情节严重档的选择；“情节严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     externalFacts := ["第202条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art202_penalty_tiers_iff (f : TaxResistancePenaltyFacts) :
    ((art202PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art202PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art202PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art202_penalty_tiers_negated_iff (f : TaxResistancePenaltyFacts) :
    ((art202PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art202PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art202PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art202_penalty_tiers_exclusive (f : TaxResistancePenaltyFacts) :
    ¬ ((art202PenaltyTiers.expected f).1 = .established ∧
        (art202PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art202_penalty_tiers_edges :
    (art202PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art202PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art202PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art202PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art202PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第202条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure TaxResistanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art202BasicFixedTermBounds :
    LegalModel (TaxResistanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第202条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第202条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第202条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art202_basic_fixed_term_bounds_iff (f : TaxResistanceFixedTermFacts) :
    art202BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art202BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_basic_fixed_term_bounds_negated_iff (f : TaxResistanceFixedTermFacts) :
    art202BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art202BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_basic_fixed_term_bounds_edges :
    art202BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art202BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art202BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art202BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art202AggravatedFixedTermBounds :
    LegalModel (TaxResistanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第202条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第202条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art202_aggravated_fixed_term_bounds_iff (f : TaxResistanceFixedTermFacts) :
    art202AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art202AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_aggravated_fixed_term_bounds_negated_iff (f : TaxResistanceFixedTermFacts) :
    art202AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art202AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_aggravated_fixed_term_bounds_edges :
    art202AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art202AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art202AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art202AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第202条罚金倍数幅度：拒缴税款一倍以上五倍以下 -/

@[legal_model] structure TaxResistanceFineFacts where
  /-- 拒缴税款金额（分，1 元 = 100 分）。 -/
  unpaidTaxFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art202FineRatioBounds :
    LegalModel (TaxResistanceFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "并处拒缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金为一倍以上五倍以下（[拒缴税款, 5 × 拒缴税款]）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第202条罚金数额须满足：拒缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 拒缴税款（一倍以上五倍以下，含两端，以分为单位）。"
     scopeNote := "只核第202条罚金占拒缴税款 1 倍至 5 倍的闭区间（第99条以上以下包括本数）。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["拒缴税款金额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (f.unpaidTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.unpaidTaxFen))⟩

theorem art202_fine_ratio_bounds_iff (f : TaxResistanceFineFacts) :
    art202FineRatioBounds.expected f = .established ↔
      f.unpaidTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.unpaidTaxFen := by
  unfold art202FineRatioBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_fine_ratio_bounds_negated_iff (f : TaxResistanceFineFacts) :
    art202FineRatioBounds.expected f = .negated ↔
      f.fineFen < f.unpaidTaxFen ∨ 5 * f.unpaidTaxFen < f.fineFen := by
  unfold art202FineRatioBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_fine_ratio_bounds_edges :
    art202FineRatioBounds.expected ⟨10_000_000, 9_999_999⟩ = .negated ∧
    art202FineRatioBounds.expected ⟨10_000_000, 10_000_000⟩ = .established ∧
    art202FineRatioBounds.expected ⟨10_000_000, 50_000_000⟩ = .established ∧
    art202FineRatioBounds.expected ⟨10_000_000, 50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art202Elements.reading.source.provision.article.base,
        art202Elements.reading.source.provision.paragraph),
      (art202PenaltyTiers.reading.source.provision.article.base,
        art202PenaltyTiers.reading.source.provision.paragraph),
      (art202BasicFixedTermBounds.reading.source.provision.article.base,
        art202BasicFixedTermBounds.reading.source.provision.paragraph),
      (art202AggravatedFixedTermBounds.reading.source.provision.article.base,
        art202AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art202FineRatioBounds.reading.source.provision.article.base,
        art202FineRatioBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(202, "1"), (202, "1"), (202, "1"), (202, "1"), (202, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art202BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art202AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art202FineRatioBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art202PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [202] := rfl

end CnLaw.Semantics.CriminalTaxResistance
