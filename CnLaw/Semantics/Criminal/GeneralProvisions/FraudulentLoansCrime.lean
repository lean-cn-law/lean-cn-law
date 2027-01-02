import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十五条之一：骗取贷款、票据承兑、金融票证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百七十五条之一：

以欺骗手段取得银行或者其他金融机构贷款、票据承兑、信用证、保函等，给银行或者其他金融机构造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 单位犯罪」核验第175条之一：
第一款构成要件：以欺骗手段 ∧ 取得银行或者其他金融机构贷款、票据承兑、信用证、保函等；
两档法定刑：造成重大损失（未达特别重大损失或特别严重情节）→ 三年以下有期徒刑或者拘役，并处或者单处罚金；造成特别重大损失或者有其他特别严重情节 → 三年以上七年以下有期徒刑，并处罚金；两档互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）；
第二款：单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款的规定处罚。

本模块不认定立法缺陷。“欺骗手段”“银行或者其他金融机构”“特别重大损失”“其他特别严重情节”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFraudulentLoans

open CnLaw CnLaw.Organization

/-! ## 一、第175条之一第一款：构成要件 -/

@[legal_model] structure FraudulentLoansFacts where
  /-- 以欺骗手段。 -/
  usesDeception : FactStatus
  /-- 取得银行或者其他金融机构贷款、票据承兑、信用证、保函等。 -/
  obtainsBankLoansOrInstruments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175_1Elements :
    LegalModel (FraudulentLoansFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "1"
       "以欺骗手段取得银行或者其他金融机构贷款、票据承兑、信用证、保函等，给银行或者其他金融机构造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "以欺骗手段 ∧ 取得银行或者其他金融机构贷款、票据承兑、信用证、保函等的，第175条之一第一款骗取贷款、票据承兑、金融票证罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第175条之一第一款的构成要件：“欺骗手段”“银行或者其他金融机构”“贷款、票据承兑、信用证、保函等”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以欺骗手段，是否取得银行或者其他金融机构贷款、票据承兑、信用证、保函等。"] },
   fun f => f.usesDeception.and f.obtainsBankLoansOrInstruments⟩

theorem art175_1_elements_iff (f : FraudulentLoansFacts) :
    art175_1Elements.expected f = .established ↔
      f.usesDeception = .established ∧ f.obtainsBankLoansOrInstruments = .established := by
  unfold art175_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art175_1_elements_negated_iff (f : FraudulentLoansFacts) :
    art175_1Elements.expected f = .negated ↔
      f.usesDeception = .negated ∨ f.obtainsBankLoansOrInstruments = .negated := by
  unfold art175_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art175_1_elements_edges :
    art175_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art175_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art175_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art175_1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第175条之一第一款：两档法定刑 -/

@[legal_model] structure FraudulentLoansPenaltyFacts where
  /-- 第175条之一第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 给银行或者其他金融机构造成重大损失。 -/
  causesMajorLoss : FactStatus
  /-- 给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节。 -/
  especiallyMajorLossOrOtherEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第175条之一第一款两档法定刑：第一分量为“造成重大损失（未达特别重大损失或特别严重情节）的，处三年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art175_1PenaltyTiers :
    LegalModel (FraudulentLoansPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "1"
       "给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "1"
         "给银行或者其他金融机构造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金",
         .relatedProvision,
         "第175条之一第一款前半句规定基本档：造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；后半句规定特别重大损失或者特别严重情节的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 造成重大损失 ∧ 未达特别重大损失或特别严重情节的，处三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立 ∧ 造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第175条之一第一款基本档与加重档的选择：“特别重大损失”“其他特别严重情节”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“造成特别重大损失或者有其他特别严重情节”按第175条之一第一款两档法定刑文义视为与基本档互斥的加重档次。"],
     externalFacts := ["第一款构成要件是否成立，是否造成重大损失，是否造成特别重大损失或者有其他特别严重情节。"] },
   fun f =>
     ((f.elementsEstablished.and f.causesMajorLoss).and
        f.especiallyMajorLossOrOtherEspeciallySerious.not,
      f.elementsEstablished.and f.especiallyMajorLossOrOtherEspeciallySerious)⟩

theorem art175_1_penalty_tiers_iff (f : FraudulentLoansPenaltyFacts) :
    ((art175_1PenaltyTiers.expected f).1 = .established ↔
      (f.elementsEstablished = .established ∧ f.causesMajorLoss = .established ∧
        f.especiallyMajorLossOrOtherEspeciallySerious = .negated)) ∧
    ((art175_1PenaltyTiers.expected f).2 = .established ↔
      (f.elementsEstablished = .established ∧
        f.especiallyMajorLossOrOtherEspeciallySerious = .established)) := by
  unfold art175_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art175_1_penalty_tiers_negated_iff (f : FraudulentLoansPenaltyFacts) :
    ((art175_1PenaltyTiers.expected f).1 = .negated ↔
      (f.elementsEstablished = .negated ∨ f.causesMajorLoss = .negated ∨
        f.especiallyMajorLossOrOtherEspeciallySerious = .established)) ∧
    ((art175_1PenaltyTiers.expected f).2 = .negated ↔
      (f.elementsEstablished = .negated ∨
        f.especiallyMajorLossOrOtherEspeciallySerious = .negated)) := by
  unfold art175_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art175_1_penalty_tiers_exclusive (f : FraudulentLoansPenaltyFacts) :
    ¬ ((art175_1PenaltyTiers.expected f).1 = .established ∧
        (art175_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e m s => cases e <;> cases m <;> cases s <;> decide

theorem art175_1_penalty_tiers_edges :
    (art175_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art175_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art175_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art175_1PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art175_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .negated ∧
    (art175_1PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art175_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art175_1PenaltyTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第175条之一第一款有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure FraudulentLoansFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art175_1BasicFixedTermBounds :
    LegalModel (FraudulentLoansFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第175条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第175条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第175条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art175_1_basic_fixed_term_bounds_iff (f : FraudulentLoansFixedTermFacts) :
    art175_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art175_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_1_basic_fixed_term_bounds_negated_iff (f : FraudulentLoansFixedTermFacts) :
    art175_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art175_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_1_basic_fixed_term_bounds_edges :
    art175_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art175_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art175_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art175_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art175_1AggravatedFixedTermBounds :
    LegalModel (FraudulentLoansFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "1"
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
     conclusion := "第175条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第175条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art175_1_aggravated_fixed_term_bounds_iff (f : FraudulentLoansFixedTermFacts) :
    art175_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art175_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_1_aggravated_fixed_term_bounds_negated_iff (f : FraudulentLoansFixedTermFacts) :
    art175_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art175_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_1_aggravated_fixed_term_bounds_edges :
    art175_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art175_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art175_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art175_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第175条之一第二款：单位犯罪 -/

@[legal_model] structure FraudulentLoansUnitFacts where
  /-- 单位犯前款罪。 -/
  unitCommitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175_1UnitCrime :
    LegalModel (FraudulentLoansUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 175 1) "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯前款罪的，第175条之一第二款对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚；否则不适用。"
     scopeNote := "只核第175条之一第二款单位犯罪的适用对象：“单位”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位犯前款罪。"] },
   fun f => f.unitCommitsCrime⟩

theorem art175_1_unit_crime_iff (f : FraudulentLoansUnitFacts) :
    art175_1UnitCrime.expected f = .established ↔
      f.unitCommitsCrime = .established := by
  unfold art175_1UnitCrime
  rfl

theorem art175_1_unit_crime_negated_iff (f : FraudulentLoansUnitFacts) :
    art175_1UnitCrime.expected f = .negated ↔
      f.unitCommitsCrime = .negated := by
  unfold art175_1UnitCrime
  rfl

theorem art175_1_unit_crime_edges :
    art175_1UnitCrime.expected ⟨.established⟩ = .established ∧
    art175_1UnitCrime.expected ⟨.negated⟩ = .negated ∧
    art175_1UnitCrime.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art175_1Elements.reading.source.provision.article,
        art175_1Elements.reading.source.provision.paragraph),
      (art175_1PenaltyTiers.reading.source.provision.article,
        art175_1PenaltyTiers.reading.source.provision.paragraph),
      (art175_1BasicFixedTermBounds.reading.source.provision.article,
        art175_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art175_1AggravatedFixedTermBounds.reading.source.provision.article,
        art175_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art175_1UnitCrime.reading.source.provision.article,
        art175_1UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 175 1 : ArticleId), "1"), ((.inserted 175 1 : ArticleId), "1"),
       ((.inserted 175 1 : ArticleId), "1"), ((.inserted 175 1 : ArticleId), "1"),
       ((.inserted 175 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art175_1PenaltyTiers.supporting.map
    (fun s => s.provision.article) = [(.inserted 175 1 : ArticleId)] := rfl
example : art175_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art175_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalFraudulentLoans
