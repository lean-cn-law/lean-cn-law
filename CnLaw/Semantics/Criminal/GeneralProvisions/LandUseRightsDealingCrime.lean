import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十八条：非法转让、倒卖土地使用权罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百二十八条：

以牟利为目的，违反土地管理法规，非法转让、倒卖土地使用权，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金比例幅度」核验第228条：
构成要件为“以牟利为目的 ∧ 违反土地管理法规 ∧ 非法转让、倒卖土地使用权”；
法定刑分两档：情节严重的（未达特别严重）为基本档（三年以下有期徒刑或者拘役），情节特别严重的为加重档（三年以上七年以下有期徒刑），两档互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。拘役不在本模型；
罚金幅度为“价额百分之五以上百分之二十以下”，即 5 × 价额 ≤ 100 × 罚金 ∧ 100 × 罚金 ≤ 20 × 价额（以分为单位）。

本模块不认定立法缺陷。“以牟利为目的”“违反土地管理法规”“非法转让、倒卖土地使用权”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLandUseRightsDealing

open CnLaw CnLaw.Organization

/-! ## 一、第228条：非法转让、倒卖土地使用权罪的构成要件 -/

@[legal_model] structure LandUseRightsDealingFacts where
  /-- 以牟利为目的。 -/
  forProfitPurpose : FactStatus
  /-- 违反土地管理法规。 -/
  violatesLandManagementLaws : FactStatus
  /-- 非法转让、倒卖土地使用权。 -/
  illegallyTransfersOrResellsLandUseRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art228Elements :
    LegalModel (LandUseRightsDealingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 228 "1"
       "以牟利为目的，违反土地管理法规，非法转让、倒卖土地使用权，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金。"
     methods := [.literal]
     conclusion := "以牟利为目的 ∧ 违反土地管理法规 ∧ 非法转让、倒卖土地使用权的，第228条非法转让、倒卖土地使用权罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第228条的构成要件：“以牟利为目的”“违反土地管理法规”“非法转让、倒卖土地使用权”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以牟利为目的，是否违反土地管理法规，是否非法转让、倒卖土地使用权。"] },
   fun f =>
     (f.forProfitPurpose.and f.violatesLandManagementLaws).and
       f.illegallyTransfersOrResellsLandUseRights⟩

theorem art228_elements_iff (f : LandUseRightsDealingFacts) :
    art228Elements.expected f = .established ↔
      (f.forProfitPurpose = .established ∧
        f.violatesLandManagementLaws = .established ∧
        f.illegallyTransfersOrResellsLandUseRights = .established) := by
  unfold art228Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art228_elements_negated_iff (f : LandUseRightsDealingFacts) :
    art228Elements.expected f = .negated ↔
      (f.forProfitPurpose = .negated ∨
        f.violatesLandManagementLaws = .negated ∨
        f.illegallyTransfersOrResellsLandUseRights = .negated) := by
  unfold art228Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art228_elements_edges :
    art228Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art228Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art228Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art228Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art228Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art228Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第228条两档法定刑：情节严重档与情节特别严重档 -/

@[legal_model] structure LandUseRightsPenaltyFacts where
  /-- 第228条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重（未达特别严重）。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第228条两档法定刑分量：第一分量为“情节严重的（未达特别严重），处三年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art228PenaltyTiers :
    LegalModel (LandUseRightsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 228 "1"
       "情节严重的，处三年以下有期徒刑或者拘役，并处或者单处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重未达特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处三年以上七年以下有期徒刑；两档互斥。"
     scopeNote := "只核第228条基本档（情节严重）与加重档（情节特别严重）的选择，按条文文义将“特别严重”作为“严重”之外的独立档次；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“情节特别严重”按第228条两档法定刑文义视为与“情节严重”互斥的独立档次。"]
     externalFacts := ["第228条构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and (f.seriousCircumstances.and
        f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art228_penalty_tiers_iff (f : LandUseRightsPenaltyFacts) :
    ((art228PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art228PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art228PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art228_penalty_tiers_negated_iff (f : LandUseRightsPenaltyFacts) :
    ((art228PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art228PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art228PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art228_penalty_tiers_exclusive (f : LandUseRightsPenaltyFacts) :
    ¬ ((art228PenaltyTiers.expected f).1 = .established ∧
        (art228PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art228_penalty_tiers_edges :
    (art228PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art228PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art228PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art228PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art228PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art228PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art228PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art228PenaltyTiers.expected ⟨.negated, .established, .negated⟩).2 = .negated ∧
    (art228PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined := by
  decide

/-! ## 三、第228条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure LandUseRightsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art228BasicFixedTermBounds :
    LegalModel (LandUseRightsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 228 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第228条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第228条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第228条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art228_basic_fixed_term_bounds_iff (f : LandUseRightsFixedTermFacts) :
    art228BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art228BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art228_basic_fixed_term_bounds_negated_iff (f : LandUseRightsFixedTermFacts) :
    art228BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art228BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art228_basic_fixed_term_bounds_edges :
    art228BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art228BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art228BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art228BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art228AggravatedFixedTermBounds :
    LegalModel (LandUseRightsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 228 "1"
       "情节特别严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第228条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第228条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art228_aggravated_fixed_term_bounds_iff (f : LandUseRightsFixedTermFacts) :
    art228AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art228AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art228_aggravated_fixed_term_bounds_negated_iff (f : LandUseRightsFixedTermFacts) :
    art228AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art228AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art228_aggravated_fixed_term_bounds_edges :
    art228AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art228AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art228AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art228AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第228条罚金比例幅度：价额百分之五以上百分之二十以下 -/

@[legal_model] structure LandUseRightsFineFacts where
  /-- 非法转让、倒卖土地使用权价额（分，1 元 = 100 分）。 -/
  priceFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art228FineRatioBounds :
    LegalModel (LandUseRightsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 228 "1"
       "并处或者单处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故价额百分之五以上百分之二十以下（[5% × 价额, 20% × 价额]）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第228条罚金数额须满足：5 × 价额 ≤ 100 × 罚金 ∧ 100 × 罚金 ≤ 20 × 价额（价额百分之五以上百分之二十以下，含两端，以分为单位）。"
     scopeNote := "只核第228条罚金占价额 5% 至 20% 的闭区间（第99条以上以下包括本数）。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["非法转让、倒卖土地使用权价额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (5 * f.priceFen ≤ 100 * f.fineFen ∧
        100 * f.fineFen ≤ 20 * f.priceFen))⟩

theorem art228_fine_ratio_bounds_iff (f : LandUseRightsFineFacts) :
    art228FineRatioBounds.expected f = .established ↔
      5 * f.priceFen ≤ 100 * f.fineFen ∧ 100 * f.fineFen ≤ 20 * f.priceFen := by
  unfold art228FineRatioBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art228_fine_ratio_bounds_negated_iff (f : LandUseRightsFineFacts) :
    art228FineRatioBounds.expected f = .negated ↔
      100 * f.fineFen < 5 * f.priceFen ∨ 20 * f.priceFen < 100 * f.fineFen := by
  unfold art228FineRatioBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art228_fine_ratio_bounds_edges :
    art228FineRatioBounds.expected ⟨10_000_000, 499_999⟩ = .negated ∧
    art228FineRatioBounds.expected ⟨10_000_000, 500_000⟩ = .established ∧
    art228FineRatioBounds.expected ⟨10_000_000, 2_000_000⟩ = .established ∧
    art228FineRatioBounds.expected ⟨10_000_000, 2_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art228Elements.reading.source.provision.article.base,
        art228Elements.reading.source.provision.paragraph),
      (art228PenaltyTiers.reading.source.provision.article.base,
        art228PenaltyTiers.reading.source.provision.paragraph),
      (art228BasicFixedTermBounds.reading.source.provision.article.base,
        art228BasicFixedTermBounds.reading.source.provision.paragraph),
      (art228AggravatedFixedTermBounds.reading.source.provision.article.base,
        art228AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art228FineRatioBounds.reading.source.provision.article.base,
        art228FineRatioBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(228, "1"), (228, "1"), (228, "1"), (228, "1"), (228, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art228BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art228AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art228FineRatioBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalLandUseRightsDealing
