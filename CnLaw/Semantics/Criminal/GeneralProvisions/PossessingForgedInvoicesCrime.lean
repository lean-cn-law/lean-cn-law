import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十条之一：持有伪造的发票罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十条之一：

明知是伪造的发票而持有，数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金。

本模块按「两档法定刑 → 有期徒刑幅度」核验第210条之一：
构成要件：明知是伪造的发票而持有；
两档法定刑：数量较大（未达巨大）→ 二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大 → 二年以上七年以下有期徒刑，并处罚金；两档互斥；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6–24 个月；二年以上七年以下 = 24–84 个月）；拘役、管制不在本模型。

本模块不认定立法缺陷。“明知是伪造的发票而持有”“数量较大”“数量巨大”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPossessingForgedInvoices

open CnLaw CnLaw.Organization

/-! ## 一、第210条之一：两档法定刑 -/

@[legal_model] structure PossessingForgedInvoicesFacts where
  /-- 明知是伪造的发票而持有。 -/
  knowinglyPossessesForgedInvoices : FactStatus
  /-- 数量较大。 -/
  quantityLarge : FactStatus
  /-- 数量巨大。 -/
  quantityHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第210条之一两档法定刑：第一分量为“数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金”基本档，
第二分量为“数量巨大的，处二年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art210_1PenaltyTiers :
    LegalModel (PossessingForgedInvoicesFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 210 1) "1"
       "明知是伪造的发票而持有，数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "明知是伪造的发票而持有 ∧ 数量较大 ∧ 未达数量巨大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第210条之一基本档与数量巨大档的选择：“明知是伪造的发票而持有”“数量较大”“数量巨大”的认定与宣告刑裁量由外部核定；拘役、管制不在本模型。"
     assumptions := ["“数量巨大”按第210条之一两档法定刑文义视为与“数量较大”互斥的独立档次。"]
     externalFacts := ["是否明知是伪造的发票而持有，是否数量较大，是否数量巨大。"] },
   fun f =>
     ((f.knowinglyPossessesForgedInvoices.and f.quantityLarge).and
        f.quantityHuge.not,
      f.knowinglyPossessesForgedInvoices.and f.quantityHuge)⟩

theorem art210_1_penalty_tiers_iff (f : PossessingForgedInvoicesFacts) :
    ((art210_1PenaltyTiers.expected f).1 = .established ↔
      (f.knowinglyPossessesForgedInvoices = .established ∧
        f.quantityLarge = .established ∧ f.quantityHuge = .negated)) ∧
    ((art210_1PenaltyTiers.expected f).2 = .established ↔
      (f.knowinglyPossessesForgedInvoices = .established ∧
        f.quantityHuge = .established)) := by
  unfold art210_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art210_1_penalty_tiers_negated_iff (f : PossessingForgedInvoicesFacts) :
    ((art210_1PenaltyTiers.expected f).1 = .negated ↔
      (f.knowinglyPossessesForgedInvoices = .negated ∨
        f.quantityLarge = .negated ∨ f.quantityHuge = .established)) ∧
    ((art210_1PenaltyTiers.expected f).2 = .negated ↔
      (f.knowinglyPossessesForgedInvoices = .negated ∨
        f.quantityHuge = .negated)) := by
  unfold art210_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art210_1_penalty_tiers_exclusive (f : PossessingForgedInvoicesFacts) :
    ¬ ((art210_1PenaltyTiers.expected f).1 = .established ∧
        (art210_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk k l h => cases k <;> cases l <;> cases h <;> decide

theorem art210_1_penalty_tiers_edges :
    (art210_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art210_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art210_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art210_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art210_1PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art210_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art210_1PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art210_1PenaltyTiers.expected ⟨.negated, .established, .negated⟩).2 = .negated ∧
    (art210_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art210_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第210条之一有期徒刑幅度：基本档 6–24 月、加重档 24–84 月（第45条、第99条） -/

@[legal_model] structure PossessingForgedInvoicesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art210_1BasicFixedTermBounds :
    LegalModel (PossessingForgedInvoicesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 210 1) "1"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第210条之一基本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月（2 × 12）为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第210条之一基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第210条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12))⟩

theorem art210_1_basic_fixed_term_bounds_iff (f : PossessingForgedInvoicesFixedTermFacts) :
    art210_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12 := by
  unfold art210_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art210_1_basic_fixed_term_bounds_negated_iff (f : PossessingForgedInvoicesFixedTermFacts) :
    art210_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 2 * 12 < f.sentencedMonths := by
  unfold art210_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art210_1_basic_fixed_term_bounds_edges :
    art210_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art210_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art210_1BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art210_1BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art210_1AggravatedFixedTermBounds :
    LegalModel (PossessingForgedInvoicesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 210 1) "1"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二年以上七年以下为闭区间 24 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第210条之一加重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第210条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art210_1_aggravated_fixed_term_bounds_iff (f : PossessingForgedInvoicesFixedTermFacts) :
    art210_1AggravatedFixedTermBounds.expected f = .established ↔
      2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art210_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art210_1_aggravated_fixed_term_bounds_negated_iff (f : PossessingForgedInvoicesFixedTermFacts) :
    art210_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 2 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art210_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art210_1_aggravated_fixed_term_bounds_edges :
    art210_1AggravatedFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art210_1AggravatedFixedTermBounds.expected ⟨24⟩ = .established ∧
    art210_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art210_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 三、第210条之一第二款：单位犯罪 -/

@[legal_model] structure PossessingForgedInvoicesUnitFacts where
  /-- 单位犯前款罪。 -/
  unitCommitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art210_1UnitCrime :
    LegalModel (PossessingForgedInvoicesUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 210 1) "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯前款罪的，第210条之一第二款对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚；否则不适用。"
     scopeNote := "只核第210条之一第二款单位犯罪的适用对象：“单位”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位犯前款罪。"] },
   fun f => f.unitCommitsCrime⟩

theorem art210_1_unit_crime_iff (f : PossessingForgedInvoicesUnitFacts) :
    art210_1UnitCrime.expected f = .established ↔
      f.unitCommitsCrime = .established := by
  unfold art210_1UnitCrime
  rfl

theorem art210_1_unit_crime_negated_iff (f : PossessingForgedInvoicesUnitFacts) :
    art210_1UnitCrime.expected f = .negated ↔
      f.unitCommitsCrime = .negated := by
  unfold art210_1UnitCrime
  rfl

theorem art210_1_unit_crime_edges :
    art210_1UnitCrime.expected ⟨.established⟩ = .established ∧
    art210_1UnitCrime.expected ⟨.negated⟩ = .negated ∧
    art210_1UnitCrime.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art210_1PenaltyTiers.reading.source.provision.article,
        art210_1PenaltyTiers.reading.source.provision.paragraph),
      (art210_1BasicFixedTermBounds.reading.source.provision.article,
        art210_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art210_1AggravatedFixedTermBounds.reading.source.provision.article,
        art210_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art210_1UnitCrime.reading.source.provision.article,
        art210_1UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 210 1 : ArticleId), "1"), ((.inserted 210 1 : ArticleId), "1"),
       ((.inserted 210 1 : ArticleId), "1"), ((.inserted 210 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art210_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art210_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPossessingForgedInvoices
