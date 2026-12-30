import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十二条：擅自出卖、转让军队房地产罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十二条：

违反规定，擅自出卖、转让军队房地产，情节严重的，对直接责任人员，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第442条：
构成要件为“违反规定 ∧ （擅自出卖军队房地产 ∨ 擅自转让军队房地产） ∧ 情节严重”；
法定刑分基本档与情节特别严重档（两档互斥）；处罚对象为直接责任人员；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“规定”“军队房地产”“擅自出卖”“擅自转让”“情节严重”“情节特别严重”“直接责任人员”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMilitaryRealEstateDisposal

open CnLaw CnLaw.Organization

/-! ## 一、第442条：擅自出卖、转让军队房地产罪的构成要件 -/

@[legal_model] structure MilitaryRealEstateDisposalFacts where
  /-- 违反规定。 -/
  violatesRegulations : FactStatus
  /-- 擅自出卖军队房地产。 -/
  privatelySellsMilitaryRealEstate : FactStatus
  /-- 擅自转让军队房地产。 -/
  privatelyTransfersMilitaryRealEstate : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art442Elements :
    LegalModel (MilitaryRealEstateDisposalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 442 "1"
       "违反规定，擅自出卖、转让军队房地产，情节严重的，对直接责任人员，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "违反规定 ∧ （擅自出卖军队房地产 ∨ 擅自转让军队房地产） ∧ 情节严重的，第442条擅自出卖、转让军队房地产罪的构成要件成立；不满足任一要件的不成立（处罚对象为直接责任人员）。"
     scopeNote := "只核第442条的构成要件（处罚对象为直接责任人员）：“规定”“军队房地产”“擅自出卖”“擅自转让”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反规定，是否擅自出卖或者擅自转让军队房地产，是否情节严重。"] },
   fun f =>
     (f.violatesRegulations.and
       (f.privatelySellsMilitaryRealEstate.or f.privatelyTransfersMilitaryRealEstate)).and
       f.seriousCircumstances⟩

theorem art442_elements_iff (f : MilitaryRealEstateDisposalFacts) :
    art442Elements.expected f = .established ↔
      (f.violatesRegulations = .established ∧
        (f.privatelySellsMilitaryRealEstate = .established ∨
          f.privatelyTransfersMilitaryRealEstate = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art442Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art442_elements_negated_iff (f : MilitaryRealEstateDisposalFacts) :
    art442Elements.expected f = .negated ↔
      (f.violatesRegulations = .negated ∨
        (f.privatelySellsMilitaryRealEstate = .negated ∧
          f.privatelyTransfersMilitaryRealEstate = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art442Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art442_elements_edges :
    art442Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art442Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art442Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art442Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art442Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art442Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art442Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art442Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第442条两档法定刑：基本档与情节特别严重档 -/

@[legal_model] structure MilitaryRealEstateDisposalPenaltyFacts where
  /-- 第442条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第442条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处三年以上十年以下有期徒刑”情节特别严重档。 -/
@[legal_model] def art442PenaltyTiers :
    LegalModel (MilitaryRealEstateDisposalPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 442 "1"
       "情节特别严重的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 442 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第442条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定情节特别严重的，处三年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节特别严重的，对直接责任人员处三年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第442条的基本档与情节特别严重档选择；“情节特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第442条构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art442_penalty_tiers_iff (f : MilitaryRealEstateDisposalPenaltyFacts) :
    ((art442PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art442PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art442PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art442_penalty_tiers_negated_iff (f : MilitaryRealEstateDisposalPenaltyFacts) :
    ((art442PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art442PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art442PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art442_penalty_tiers_exclusive (f : MilitaryRealEstateDisposalPenaltyFacts) :
    ¬ ((art442PenaltyTiers.expected f).1 = .established ∧
        (art442PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art442_penalty_tiers_edges :
    (art442PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art442PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art442PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art442PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art442PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art442PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art442PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art442PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第442条有期徒刑幅度：基本档 6–36 月、情节特别严重档 36–120 月（第45条、第99条） -/

@[legal_model] structure MilitaryRealEstateDisposalFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art442BasicFixedTermBounds :
    LegalModel (MilitaryRealEstateDisposalFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 442 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第442条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第442条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第442条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art442_basic_fixed_term_bounds_iff (f : MilitaryRealEstateDisposalFixedTermFacts) :
    art442BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art442BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art442_basic_fixed_term_bounds_negated_iff (f : MilitaryRealEstateDisposalFixedTermFacts) :
    art442BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art442BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art442_basic_fixed_term_bounds_edges :
    art442BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art442BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art442BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art442BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art442AggravatedFixedTermBounds :
    LegalModel (MilitaryRealEstateDisposalFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 442 "1"
       "情节特别严重的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第442条情节特别严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第442条情节特别严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art442_aggravated_fixed_term_bounds_iff (f : MilitaryRealEstateDisposalFixedTermFacts) :
    art442AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art442AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art442_aggravated_fixed_term_bounds_negated_iff
    (f : MilitaryRealEstateDisposalFixedTermFacts) :
    art442AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art442AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art442_aggravated_fixed_term_bounds_edges :
    art442AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art442AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art442AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art442AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art442Elements.reading.source.provision.article.base,
        art442Elements.reading.source.provision.paragraph),
      (art442PenaltyTiers.reading.source.provision.article.base,
        art442PenaltyTiers.reading.source.provision.paragraph),
      (art442BasicFixedTermBounds.reading.source.provision.article.base,
        art442BasicFixedTermBounds.reading.source.provision.paragraph),
      (art442AggravatedFixedTermBounds.reading.source.provision.article.base,
        art442AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(442, "1"), (442, "1"), (442, "1"), (442, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art442BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art442AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art442PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [442] := rfl

end CnLaw.Semantics.CriminalMilitaryRealEstateDisposal
