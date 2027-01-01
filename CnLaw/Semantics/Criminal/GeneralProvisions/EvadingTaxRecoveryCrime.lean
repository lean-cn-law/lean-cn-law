import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百零三条：逃避追缴欠税罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第六节
危害税收征管罪：
第二百零三条：纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，
数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；
数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。
第二百一十一条：单位犯本节第二百零一条、第二百零三条、第二百零四条、第二百零七条、第二百零八条、
第二百零九条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

本模块按「第203条构成要件 → 第203条两档法定刑（按无法追缴的欠缴税款数额） →
基本档有期徒刑幅度 → 数额十万元以上档有期徒刑幅度 → 一倍以上五倍以下罚金幅度 →
第211条单位犯罪转致」核验第203条：
构成要件为“纳税人 ∧ 欠缴应纳税款 ∧ 采取转移或者隐匿财产的手段 ∧ 致使税务机关无法追缴欠缴的税款”；
两档法定刑按无法追缴的欠缴税款数额划分：一万元以上不满十万元（`1_000_000 ≤ 数额 < 10_000_000` 分）为基本档，
十万元以上（`10_000_000 ≤ 数额` 分）为第二档，互斥；
基本档“三年以下”有期徒刑幅度为 6–36 个月，第二档“三年以上七年以下”为 36–84 个月（第45条、第99条）；
罚金以欠缴税款为基数，为“一倍以上五倍以下”（欠缴税款大于零，欠缴税款 ≤ 罚金 ≤ 5 × 欠缴税款）；
第211条规定单位犯第203条之罪的，对单位判处罚金并对直接负责的主管人员和其他直接责任人员依第203条处罚。

本模块不认定立法缺陷。“纳税人”“欠缴应纳税款”“转移或者隐匿财产”“致使税务机关无法追缴”的认定，
第211条中“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、基本档“并处或者单处”与
第二档“并处”罚金的具体适用、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEvadingTaxRecovery

open CnLaw CnLaw.Organization

/-! ## 一、第203条：逃避追缴欠税罪的构成要件 -/

@[legal_model] structure EvadingTaxRecoveryFacts where
  /-- 主体为纳税人。 -/
  isTaxpayer : FactStatus
  /-- 欠缴应纳税款。 -/
  owesTax : FactStatus
  /-- 采取转移或者隐匿财产的手段。 -/
  transfersOrConcealsProperty : FactStatus
  /-- 致使税务机关无法追缴欠缴的税款。 -/
  causesUnableToRecover : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art203Elements :
    LegalModel (EvadingTaxRecoveryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴税款的，第203条构成要件成立；四项之一不成立的不成立。"
     scopeNote := "只核第203条的构成要件（纳税人 ∧ 欠缴应纳税款 ∧ 转移或者隐匿财产 ∧ 致使无法追缴）；数额门槛在本条法定刑分档模型中核验。"
     externalFacts := ["是否为纳税人，是否欠缴应纳税款，是否采取转移或者隐匿财产的手段，是否致使税务机关无法追缴欠缴的税款。"] },
   fun f =>
     f.isTaxpayer.and
       (f.owesTax.and (f.transfersOrConcealsProperty.and f.causesUnableToRecover))⟩

theorem art203_elements_iff (f : EvadingTaxRecoveryFacts) :
    art203Elements.expected f = .established ↔
      f.isTaxpayer = .established ∧
        f.owesTax = .established ∧
        f.transfersOrConcealsProperty = .established ∧
        f.causesUnableToRecover = .established := by
  unfold art203Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art203_elements_negated_iff (f : EvadingTaxRecoveryFacts) :
    art203Elements.expected f = .negated ↔
      f.isTaxpayer = .negated ∨
        f.owesTax = .negated ∨
        f.transfersOrConcealsProperty = .negated ∨
        f.causesUnableToRecover = .negated := by
  unfold art203Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art203_elements_edges :
    art203Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art203Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art203Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art203Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art203Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art203Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第203条两档法定刑：按无法追缴的欠缴税款数额划分 -/

@[legal_model] structure EvadingTaxRecoveryTierFacts where
  /-- 第203条构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 税务机关无法追缴的欠缴税款（单位：分，1元=100分）。 -/
  unrecoveredTaxFen : Nat
  deriving DecidableEq, Repr

/-- 第203条两档法定刑分量：第一分量为“数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，
并处或者单处欠缴税款一倍以上五倍以下罚金”基本档；第二分量为“数额在十万元以上的，
处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金”第二档。
金额以整数分表示：1万元=1_000_000分，10万元=10_000_000分。 -/
@[legal_model] def art203PenaltyTiers :
    LegalModel (EvadingTaxRecoveryTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "第203条构成要件成立且无法追缴的欠缴税款在一万元以上不满十万元（1_000_000 ≤ 数额 < 10_000_000 分）的，入基本档；在十万元以上（10_000_000 分以上）的，入三年以上七年以下档；两档互斥。"
     scopeNote := "只核第203条两档法定刑选择（数额以分计，一万元整归基本档，十万元整归第二档）；拘役、罚金适用方式与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["第203条构成要件是否成立，税务机关无法追缴的欠缴税款数额。"] },
   fun f =>
     (f.elementsEstablished.and
        (FactStatus.ofBool (decide (1_000_000 ≤ f.unrecoveredTaxFen ∧ f.unrecoveredTaxFen < 10_000_000))),
      f.elementsEstablished.and
        (FactStatus.ofBool (decide (10_000_000 ≤ f.unrecoveredTaxFen))))⟩

theorem art203_penalty_tiers_iff (f : EvadingTaxRecoveryTierFacts) :
    ((art203PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        1_000_000 ≤ f.unrecoveredTaxFen ∧ f.unrecoveredTaxFen < 10_000_000) ∧
    ((art203PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        10_000_000 ≤ f.unrecoveredTaxFen) := by
  unfold art203PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  simp

theorem art203_penalty_tiers_negated_iff (f : EvadingTaxRecoveryTierFacts) :
    ((art203PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.unrecoveredTaxFen < 1_000_000 ∨ 10_000_000 ≤ f.unrecoveredTaxFen)) ∧
    ((art203PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.unrecoveredTaxFen < 10_000_000) := by
  unfold art203PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  constructor
  · constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · intro h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  · constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · intro h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

theorem art203_penalty_tiers_exclusive (f : EvadingTaxRecoveryTierFacts) :
    ¬ ((art203PenaltyTiers.expected f).1 = .established ∧
        (art203PenaltyTiers.expected f).2 = .established) := by
  unfold art203PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  omega

theorem art203_penalty_tiers_edges :
    (art203PenaltyTiers.expected ⟨.established, 999_999⟩).1 = .negated ∧
    (art203PenaltyTiers.expected ⟨.established, 999_999⟩).2 = .negated ∧
    (art203PenaltyTiers.expected ⟨.established, 1_000_000⟩).1 = .established ∧
    (art203PenaltyTiers.expected ⟨.established, 1_000_000⟩).2 = .negated ∧
    (art203PenaltyTiers.expected ⟨.established, 9_999_999⟩).1 = .established ∧
    (art203PenaltyTiers.expected ⟨.established, 9_999_999⟩).2 = .negated ∧
    (art203PenaltyTiers.expected ⟨.established, 10_000_000⟩).1 = .negated ∧
    (art203PenaltyTiers.expected ⟨.established, 10_000_000⟩).2 = .established ∧
    (art203PenaltyTiers.expected ⟨.negated, 10_000_000⟩).1 = .negated ∧
    (art203PenaltyTiers.expected ⟨.negated, 10_000_000⟩).2 = .negated ∧
    (art203PenaltyTiers.expected ⟨.undetermined, 1_000_000⟩).1 = .undetermined ∧
    (art203PenaltyTiers.expected ⟨.undetermined, 1_000_000⟩).2 = .negated := by
  decide

/-! ## 三、第203条基本档有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure EvadingTaxRecoveryFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art203BasicFixedTermBounds :
    LegalModel (EvadingTaxRecoveryFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第203条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第203条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第203条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art203_basic_fixed_term_bounds_iff (f : EvadingTaxRecoveryFixedTermFacts) :
    art203BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art203BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_basic_fixed_term_bounds_negated_iff (f : EvadingTaxRecoveryFixedTermFacts) :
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

/-! ## 四、第203条数额十万元以上档有期徒刑幅度：三年以上七年以下 = 36–84 个月（第45条、第99条） -/

@[legal_model] def art203SeriousFixedTermBounds :
    LegalModel (EvadingTaxRecoveryFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第203条第二档“三年以上七年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第203条第二档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第203条第二档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art203_serious_fixed_term_bounds_iff (f : EvadingTaxRecoveryFixedTermFacts) :
    art203SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art203SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_serious_fixed_term_bounds_negated_iff (f : EvadingTaxRecoveryFixedTermFacts) :
    art203SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art203SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_serious_fixed_term_bounds_edges :
    art203SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art203SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art203SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art203SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 五、第203条罚金幅度：欠缴税款一倍以上五倍以下 -/

@[legal_model] structure EvadingTaxRecoveryFineFacts where
  /-- 欠缴税款（单位：分，1元=100分）。 -/
  owedTaxFen : Nat
  /-- 拟判处的罚金（单位：分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art203FineRange :
    LegalModel (EvadingTaxRecoveryFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
       "并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金"
     methods := [.literal]
     conclusion := "第203条两档罚金均以欠缴税款为基数，为“一倍以上五倍以下”：欠缴税款须大于零，罚金不低于欠缴税款且不超过欠缴税款的五倍。"
     scopeNote := "只核第203条“欠缴税款一倍以上五倍以下”的罚金幅度；基本档“并处或者单处”与第二档“并处”的具体适用、罚款与罚金的竞合、宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分；欠缴税款须大于零。"]
     externalFacts := ["欠缴税款金额与拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool
     (decide (0 < f.owedTaxFen ∧ f.owedTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.owedTaxFen))⟩

theorem art203_fine_range_iff (f : EvadingTaxRecoveryFineFacts) :
    art203FineRange.expected f = .established ↔
      0 < f.owedTaxFen ∧ f.owedTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.owedTaxFen := by
  unfold art203FineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art203_fine_range_negated_iff (f : EvadingTaxRecoveryFineFacts) :
    art203FineRange.expected f = .negated ↔
      f.owedTaxFen = 0 ∨ f.fineFen < f.owedTaxFen ∨ 5 * f.owedTaxFen < f.fineFen := by
  unfold art203FineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art203_fine_range_edges :
    art203FineRange.expected ⟨0, 0⟩ = .negated ∧
    art203FineRange.expected ⟨10_000, 9_999⟩ = .negated ∧
    art203FineRange.expected ⟨10_000, 10_000⟩ = .established ∧
    art203FineRange.expected ⟨10_000, 50_000⟩ = .established ∧
    art203FineRange.expected ⟨10_000, 50_001⟩ = .negated := by
  decide

/-! ## 六、第211条：单位犯第203条之罪的转致 -/

@[legal_model] structure EvadingTaxRecoveryUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第203条规定之罪。 -/
  commitsArt203Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art211UnitCrimeForArt203 :
    LegalModel (EvadingTaxRecoveryUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 211 "1"
       "单位犯本节第二百零一条、第二百零三条、第二百零四条、第二百零七条、第二百零八条、第二百零九条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 203 "1"
         "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。",
         .relatedProvision,
         "第211条将单位犯第203条规定之罪纳入双罚制，直接负责的主管人员和其他直接责任人员依照第203条规定处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位犯第203条规定之罪的，第211条转致成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第203条的规定处罚。"
     scopeNote := "只核第211条对第203条单位犯罪的转致适用条件：单位 ∧ 犯第203条规定之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第203条规定之罪。"] },
   fun f => f.isUnit.and f.commitsArt203Crime⟩

theorem art211_1_unit_crime_for_art203_iff (f : EvadingTaxRecoveryUnitFacts) :
    art211UnitCrimeForArt203.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsArt203Crime = .established := by
  unfold art211UnitCrimeForArt203
  simp only [FactStatus.and_eq_established_iff]

theorem art211_1_unit_crime_for_art203_negated_iff (f : EvadingTaxRecoveryUnitFacts) :
    art211UnitCrimeForArt203.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsArt203Crime = .negated := by
  unfold art211UnitCrimeForArt203
  simp only [FactStatus.and_eq_negated_iff]

theorem art211_1_unit_crime_for_art203_edges :
    art211UnitCrimeForArt203.expected ⟨.established, .established⟩ = .established ∧
    art211UnitCrimeForArt203.expected ⟨.negated, .established⟩ = .negated ∧
    art211UnitCrimeForArt203.expected ⟨.established, .negated⟩ = .negated ∧
    art211UnitCrimeForArt203.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art203Elements.reading.source.provision.article.base,
        art203Elements.reading.source.provision.paragraph),
      (art203PenaltyTiers.reading.source.provision.article.base,
        art203PenaltyTiers.reading.source.provision.paragraph),
      (art203BasicFixedTermBounds.reading.source.provision.article.base,
        art203BasicFixedTermBounds.reading.source.provision.paragraph),
      (art203SeriousFixedTermBounds.reading.source.provision.article.base,
        art203SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art203FineRange.reading.source.provision.article.base,
        art203FineRange.reading.source.provision.paragraph),
      (art211UnitCrimeForArt203.reading.source.provision.article.base,
        art211UnitCrimeForArt203.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(203, "1"), (203, "1"), (203, "1"), (203, "1"), (203, "1"), (211, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条、第203条），防止辅助法源条文错位。
example :
    art203BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art203SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art211UnitCrimeForArt203.supporting.map (fun s => s.provision.article.base) =
      [203] := rfl

end CnLaw.Semantics.CriminalEvadingTaxRecovery
