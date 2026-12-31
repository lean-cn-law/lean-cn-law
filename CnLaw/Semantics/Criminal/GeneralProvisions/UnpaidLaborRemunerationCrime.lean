import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百七十六条之一：拒不支付劳动报酬罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百七十六条之一：

以转移财产、逃匿等方法逃避支付劳动者的劳动报酬或者有能力支付而不支付劳动者的劳动报酬，数额较大，经政府有关部门责令支付仍不支付的，处三年以下有期徒刑或者拘役，并处或者单处罚金；造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

有前两款行为，尚未造成严重后果，在提起公诉前支付劳动者的劳动报酬，并依法承担相应赔偿责任的，可以减轻或者免除处罚。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 单位犯罪 → 从宽情形」核验第276条之一：
第一款构成要件：以转移财产、逃匿等方法逃避支付 ∨ 有能力支付而不支付 ∧ 数额较大 ∧ 经政府有关部门责令支付仍不支付；
两档法定刑：未造成严重后果（基本档 三年以下，并处或者单处罚金）与造成严重后果（加重档 三年以上七年以下，并处罚金）互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）；
第二款：单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款处罚；
第三款：有前两款行为 ∧ 尚未造成严重后果 ∧ 在提起公诉前支付劳动者的劳动报酬 ∧ 并依法承担相应赔偿责任 → 可以减轻或者免除处罚。

本模块不认定立法缺陷。“数额较大”“经政府有关部门责令支付”“造成严重后果”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnpaidLaborRemuneration

open CnLaw CnLaw.Organization

/-! ## 一、第276条之一第一款：构成要件 -/

@[legal_model] structure UnpaidLaborRemunerationFacts where
  /-- 以转移财产、逃匿等方法逃避支付 ∨ 有能力支付而不支付劳动者的劳动报酬。 -/
  evadesOrRefusesPayment : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  /-- 经政府有关部门责令支付仍不支付。 -/
  failsAfterGovernmentOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art276_1Elements :
    LegalModel (UnpaidLaborRemunerationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "1"
       "以转移财产、逃匿等方法逃避支付劳动者的劳动报酬或者有能力支付而不支付劳动者的劳动报酬，数额较大，经政府有关部门责令支付仍不支付的，处三年以下有期徒刑或者拘役，并处或者单处罚金；造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "（以转移财产、逃匿等方法逃避支付或者有能力支付而不支付劳动者的劳动报酬） ∧ 数额较大 ∧ 经政府有关部门责令支付仍不支付的，第276条之一第一款拒不支付劳动报酬罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第276条之一第一款的构成要件：“以转移财产、逃匿等方法逃避支付”“有能力支付而不支付”“数额较大”“经政府有关部门责令支付”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以转移财产、逃匿等方法逃避支付或者有能力支付而不支付劳动者的劳动报酬，是否数额较大，是否经政府有关部门责令支付仍不支付。"] },
   fun f =>
     (f.evadesOrRefusesPayment.and f.amountRelativelyLarge).and
       f.failsAfterGovernmentOrder⟩

theorem art276_1_elements_iff (f : UnpaidLaborRemunerationFacts) :
    art276_1Elements.expected f = .established ↔
      (f.evadesOrRefusesPayment = .established ∧
        f.amountRelativelyLarge = .established ∧
        f.failsAfterGovernmentOrder = .established) := by
  unfold art276_1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art276_1_elements_negated_iff (f : UnpaidLaborRemunerationFacts) :
    art276_1Elements.expected f = .negated ↔
      (f.evadesOrRefusesPayment = .negated ∨
        f.amountRelativelyLarge = .negated ∨
        f.failsAfterGovernmentOrder = .negated) := by
  unfold art276_1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art276_1_elements_edges :
    art276_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art276_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art276_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art276_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art276_1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art276_1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第276条之一第一款：两档法定刑 -/

@[legal_model] structure UnpaidLaborPenaltyFacts where
  /-- 第276条之一第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第276条之一第一款两档法定刑：第一分量为“（未造成严重后果的）处三年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“造成严重后果的，处三年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art276_1PenaltyTiers :
    LegalModel (UnpaidLaborPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "1"
       "造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "1"
         "处三年以下有期徒刑或者拘役，并处或者单处罚金",
         .relatedProvision,
         "第276条之一第一款前半句规定基本档：处三年以下有期徒刑或者拘役，并处或者单处罚金；后半句规定造成严重后果的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 未造成严重后果的，处三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立 ∧ 造成严重后果的，处三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第276条之一第一款基本档与造成严重后果档的选择：“造成严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第一款构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousConsequences.not,
      f.elementsEstablished.and f.seriousConsequences)⟩

theorem art276_1_penalty_tiers_iff (f : UnpaidLaborPenaltyFacts) :
    ((art276_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .negated) ∧
    ((art276_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .established) := by
  unfold art276_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art276_1_penalty_tiers_negated_iff (f : UnpaidLaborPenaltyFacts) :
    ((art276_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .established) ∧
    ((art276_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .negated) := by
  unfold art276_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art276_1_penalty_tiers_exclusive (f : UnpaidLaborPenaltyFacts) :
    ¬ ((art276_1PenaltyTiers.expected f).1 = .established ∧
        (art276_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art276_1_penalty_tiers_edges :
    (art276_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art276_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art276_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art276_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art276_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art276_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art276_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第276条之一第一款有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure UnpaidLaborFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art276_1BasicFixedTermBounds :
    LegalModel (UnpaidLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第276条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第276条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第276条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art276_1_basic_fixed_term_bounds_iff (f : UnpaidLaborFixedTermFacts) :
    art276_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art276_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art276_1_basic_fixed_term_bounds_negated_iff (f : UnpaidLaborFixedTermFacts) :
    art276_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art276_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art276_1_basic_fixed_term_bounds_edges :
    art276_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art276_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art276_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art276_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art276_1AggravatedFixedTermBounds :
    LegalModel (UnpaidLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "1"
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
     conclusion := "第276条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第276条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art276_1_aggravated_fixed_term_bounds_iff (f : UnpaidLaborFixedTermFacts) :
    art276_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art276_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art276_1_aggravated_fixed_term_bounds_negated_iff (f : UnpaidLaborFixedTermFacts) :
    art276_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art276_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art276_1_aggravated_fixed_term_bounds_edges :
    art276_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art276_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art276_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art276_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第276条之一第二款：单位犯罪 -/

@[legal_model] structure UnpaidLaborUnitFacts where
  /-- 单位犯前款罪。 -/
  unitCommitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art276_1UnitCrime :
    LegalModel (UnpaidLaborUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯前款罪的，第276条之一第二款对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚；否则不适用。"
     scopeNote := "只核第276条之一第二款单位犯罪的适用对象：“单位”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位犯前款罪。"] },
   fun f => f.unitCommitsCrime⟩

theorem art276_1_unit_crime_iff (f : UnpaidLaborUnitFacts) :
    art276_1UnitCrime.expected f = .established ↔
      f.unitCommitsCrime = .established := by
  unfold art276_1UnitCrime
  rfl

theorem art276_1_unit_crime_negated_iff (f : UnpaidLaborUnitFacts) :
    art276_1UnitCrime.expected f = .negated ↔
      f.unitCommitsCrime = .negated := by
  unfold art276_1UnitCrime
  rfl

theorem art276_1_unit_crime_edges :
    art276_1UnitCrime.expected ⟨.established⟩ = .established ∧
    art276_1UnitCrime.expected ⟨.negated⟩ = .negated ∧
    art276_1UnitCrime.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 五、第276条之一第三款：提起公诉前支付并承担赔偿责任可从宽 -/

@[legal_model] structure UnpaidLaborMitigationFacts where
  /-- 有前两款行为。 -/
  commitsActsUnderFirstTwoParagraphs : FactStatus
  /-- 尚未造成严重后果。 -/
  noSeriousConsequencesYet : FactStatus
  /-- 在提起公诉前支付劳动者的劳动报酬。 -/
  paysRemunerationBeforeProsecution : FactStatus
  /-- 并依法承担相应赔偿责任。 -/
  bearsCompensationLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art276_1Mitigation :
    LegalModel (UnpaidLaborMitigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 276 1) "3"
       "有前两款行为，尚未造成严重后果，在提起公诉前支付劳动者的劳动报酬，并依法承担相应赔偿责任的，可以减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "有前两款行为 ∧ 尚未造成严重后果 ∧ 在提起公诉前支付劳动者的劳动报酬 ∧ 并依法承担相应赔偿责任的，第276条之一第三款可以减轻或者免除处罚；四要件之一不成立的不适用。"
     scopeNote := "只核第276条之一第三款“可以减轻或者免除处罚”的四要件：“造成严重后果”“提起公诉前”“相应赔偿责任”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有前两款行为，是否尚未造成严重后果，是否在提起公诉前支付劳动者的劳动报酬，是否依法承担相应赔偿责任。"] },
   fun f =>
     ((f.commitsActsUnderFirstTwoParagraphs.and f.noSeriousConsequencesYet).and
        f.paysRemunerationBeforeProsecution).and
       f.bearsCompensationLiability⟩

theorem art276_1_mitigation_iff (f : UnpaidLaborMitigationFacts) :
    art276_1Mitigation.expected f = .established ↔
      (f.commitsActsUnderFirstTwoParagraphs = .established ∧
        f.noSeriousConsequencesYet = .established ∧
        f.paysRemunerationBeforeProsecution = .established ∧
        f.bearsCompensationLiability = .established) := by
  unfold art276_1Mitigation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art276_1_mitigation_negated_iff (f : UnpaidLaborMitigationFacts) :
    art276_1Mitigation.expected f = .negated ↔
      (f.commitsActsUnderFirstTwoParagraphs = .negated ∨
        f.noSeriousConsequencesYet = .negated ∨
        f.paysRemunerationBeforeProsecution = .negated ∨
        f.bearsCompensationLiability = .negated) := by
  unfold art276_1Mitigation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art276_1_mitigation_edges :
    art276_1Mitigation.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art276_1Mitigation.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art276_1Mitigation.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art276_1Mitigation.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art276_1Mitigation.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art276_1Mitigation.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art276_1Mitigation.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art276_1Elements.reading.source.provision.article,
        art276_1Elements.reading.source.provision.paragraph),
      (art276_1PenaltyTiers.reading.source.provision.article,
        art276_1PenaltyTiers.reading.source.provision.paragraph),
      (art276_1BasicFixedTermBounds.reading.source.provision.article,
        art276_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art276_1AggravatedFixedTermBounds.reading.source.provision.article,
        art276_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art276_1UnitCrime.reading.source.provision.article,
        art276_1UnitCrime.reading.source.provision.paragraph),
      (art276_1Mitigation.reading.source.provision.article,
        art276_1Mitigation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 276 1 : ArticleId), "1"), ((.inserted 276 1 : ArticleId), "1"),
       ((.inserted 276 1 : ArticleId), "1"), ((.inserted 276 1 : ArticleId), "1"),
       ((.inserted 276 1 : ArticleId), "2"), ((.inserted 276 1 : ArticleId), "3")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art276_1PenaltyTiers.supporting.map
    (fun s => s.provision.article) = [(.inserted 276 1 : ArticleId)] := rfl
example : art276_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art276_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalUnpaidLaborRemuneration
