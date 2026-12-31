import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十二条：故意或者过失泄露军事秘密罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四百三十二条：

第一款：违反保守国家秘密法规，故意或者过失泄露军事秘密，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。

第二款：战时犯前款罪的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第432条：
第一款构成要件为“违反保守国家秘密法规 ∧ 故意或者过失泄露军事秘密 ∧ 情节严重”；
第一款两档：情节严重（未达特别严重）为基本档（五年以下有期徒刑或者拘役），情节特别严重为加重档（五年以上十年以下有期徒刑），两档互斥；
第二款战时两档：战时犯前款罪且情节未达特别严重为基本档（五年以上十年以下有期徒刑），情节特别严重为加重档（十年以上有期徒刑或者无期徒刑；无期徒刑不在本模型）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；十年以上有期徒刑 = 120 至 180 个月）。拘役不在本模型。

本模块不认定立法缺陷。“违反保守国家秘密法规”“故意或者过失泄露军事秘密”“军事秘密”“情节严重”“情节特别严重”“战时”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMilitarySecretsDisclosure

open CnLaw CnLaw.Organization

/-! ## 一、第432条第一款：和平时期构成要件 -/

@[legal_model] structure MilitarySecretsDisclosureFacts where
  /-- 违反保守国家秘密法规。 -/
  violatesSecrecyRegulations : FactStatus
  /-- 故意或者过失泄露军事秘密。 -/
  disclosesMilitarySecretsIntentionallyOrNegligently : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art432Elements :
    LegalModel (MilitarySecretsDisclosureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "1"
       "违反保守国家秘密法规，故意或者过失泄露军事秘密，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "违反保守国家秘密法规 ∧ 故意或者过失泄露军事秘密 ∧ 情节严重的，第432条第一款故意或者过失泄露军事秘密罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第432条第一款的构成要件：“违反保守国家秘密法规”“故意或者过失泄露军事秘密”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反保守国家秘密法规，是否故意或者过失泄露军事秘密，是否情节严重。"] },
   fun f =>
     (f.violatesSecrecyRegulations.and
        f.disclosesMilitarySecretsIntentionallyOrNegligently).and
       f.seriousCircumstances⟩

theorem art432_elements_iff (f : MilitarySecretsDisclosureFacts) :
    art432Elements.expected f = .established ↔
      (f.violatesSecrecyRegulations = .established ∧
        f.disclosesMilitarySecretsIntentionallyOrNegligently = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art432Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art432_elements_negated_iff (f : MilitarySecretsDisclosureFacts) :
    art432Elements.expected f = .negated ↔
      (f.violatesSecrecyRegulations = .negated ∨
        f.disclosesMilitarySecretsIntentionallyOrNegligently = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art432Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art432_elements_edges :
    art432Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art432Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art432Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art432Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art432Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art432Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第432条第一款两档法定刑：情节严重档与特别严重档 -/

@[legal_model] structure PeaceTimePenaltyFacts where
  /-- 第432条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第432条第一款两档法定刑分量：第一分量为“情节严重（未达特别严重）的，处五年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处五年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art432PeacePenaltyTiers :
    LegalModel (PeaceTimePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "1"
         "情节严重的，处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第432条第一款前半句规定基本档：情节严重的，处五年以下有期徒刑或者拘役；后半句规定情节特别严重的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达特别严重的，处五年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处五年以上十年以下有期徒刑；两档互斥。"
     scopeNote := "只核第432条第一款基本档（情节严重）与加重档（情节特别严重）的选择，按条文文义将“情节特别严重”作为“情节严重”之外的独立档次；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“情节特别严重”按第432条第一款两档法定刑文义视为与“情节严重”互斥的独立档次。"]
     externalFacts := ["第432条第一款构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art432_peace_penalty_tiers_iff (f : PeaceTimePenaltyFacts) :
    ((art432PeacePenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art432PeacePenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art432PeacePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art432_peace_penalty_tiers_negated_iff (f : PeaceTimePenaltyFacts) :
    ((art432PeacePenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art432PeacePenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art432PeacePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art432_peace_penalty_tiers_exclusive (f : PeaceTimePenaltyFacts) :
    ¬ ((art432PeacePenaltyTiers.expected f).1 = .established ∧
        (art432PeacePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art432_peace_penalty_tiers_edges :
    (art432PeacePenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art432PeacePenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art432PeacePenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art432PeacePenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art432PeacePenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art432PeacePenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art432PeacePenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第432条第一款有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure MilitarySecretsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art432PeaceBasicFixedTermBounds :
    LegalModel (MilitarySecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第432条第一款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第432条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第432条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art432_peace_basic_fixed_term_bounds_iff (f : MilitarySecretsFixedTermFacts) :
    art432PeaceBasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art432PeaceBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art432_peace_basic_fixed_term_bounds_negated_iff
    (f : MilitarySecretsFixedTermFacts) :
    art432PeaceBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art432PeaceBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art432_peace_basic_fixed_term_bounds_edges :
    art432PeaceBasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art432PeaceBasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art432PeaceBasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art432PeaceBasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art432PeaceAggravatedFixedTermBounds :
    LegalModel (MilitarySecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "1"
       "处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第432条第一款加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第432条第一款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12))⟩

theorem art432_peace_aggravated_fixed_term_bounds_iff (f : MilitarySecretsFixedTermFacts) :
    art432PeaceAggravatedFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12 := by
  unfold art432PeaceAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art432_peace_aggravated_fixed_term_bounds_negated_iff
    (f : MilitarySecretsFixedTermFacts) :
    art432PeaceAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 10 * 12 < f.sentencedMonths := by
  unfold art432PeaceAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art432_peace_aggravated_fixed_term_bounds_edges :
    art432PeaceAggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art432PeaceAggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art432PeaceAggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art432PeaceAggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第432条第二款：战时犯前款罪的两档法定刑 -/

@[legal_model] structure WartimePenaltyFacts where
  /-- 犯前款罪（第432条第一款之罪）。 -/
  commitsParagraphOneCrime : FactStatus
  /-- 战时。 -/
  wartime : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第432条第二款两档法定刑分量：第一分量为“战时犯前款罪（情节未达特别严重）的，处五年以上十年以下有期徒刑”基本档，
第二分量为“情节特别严重的，处十年以上有期徒刑或者无期徒刑”加重档（无期徒刑不在本模型）。 -/
@[legal_model] def art432WartimePenaltyTiers :
    LegalModel (WartimePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "2"
       "战时犯前款罪的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "战时犯前款罪且情节未达特别严重的，处五年以上十年以下有期徒刑；战时犯前款罪且情节特别严重的，处十年以上有期徒刑或者无期徒刑（无期徒刑不在本模型）；两档互斥。"
     scopeNote := "只核第432条第二款战时基本档与情节特别严重档的选择，按条文文义将“情节特别严重”作为前档之外的独立档次；“情节特别严重”“战时”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     assumptions := ["“情节特别严重”按第432条第二款两档法定刑文义视为与前档互斥的独立档次。"]
     externalFacts := ["是否犯前款罪，是否战时，是否情节特别严重。"] },
   fun f =>
     ((f.commitsParagraphOneCrime.and f.wartime).and
        f.especiallySeriousCircumstances.not,
      (f.commitsParagraphOneCrime.and f.wartime).and
        f.especiallySeriousCircumstances)⟩

theorem art432_wartime_penalty_tiers_iff (f : WartimePenaltyFacts) :
    ((art432WartimePenaltyTiers.expected f).1 = .established ↔
      (f.commitsParagraphOneCrime = .established ∧ f.wartime = .established ∧
        f.especiallySeriousCircumstances = .negated)) ∧
    ((art432WartimePenaltyTiers.expected f).2 = .established ↔
      (f.commitsParagraphOneCrime = .established ∧ f.wartime = .established ∧
        f.especiallySeriousCircumstances = .established)) := by
  unfold art432WartimePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art432_wartime_penalty_tiers_negated_iff (f : WartimePenaltyFacts) :
    ((art432WartimePenaltyTiers.expected f).1 = .negated ↔
      (f.commitsParagraphOneCrime = .negated ∨ f.wartime = .negated ∨
        f.especiallySeriousCircumstances = .established)) ∧
    ((art432WartimePenaltyTiers.expected f).2 = .negated ↔
      (f.commitsParagraphOneCrime = .negated ∨ f.wartime = .negated ∨
        f.especiallySeriousCircumstances = .negated)) := by
  unfold art432WartimePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art432_wartime_penalty_tiers_exclusive (f : WartimePenaltyFacts) :
    ¬ ((art432WartimePenaltyTiers.expected f).1 = .established ∧
        (art432WartimePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk c w s => cases c <;> cases w <;> cases s <;> decide

theorem art432_wartime_penalty_tiers_edges :
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .negated ∧
    (art432WartimePenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art432WartimePenaltyTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 五、第432条第二款有期徒刑幅度：战时基本档 60–120 月、特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] def art432WartimeBasicFixedTermBounds :
    LegalModel (MilitarySecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "2"
       "处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第432条第二款战时基本档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第432条第二款战时基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12))⟩

theorem art432_wartime_basic_fixed_term_bounds_iff (f : MilitarySecretsFixedTermFacts) :
    art432WartimeBasicFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12 := by
  unfold art432WartimeBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art432_wartime_basic_fixed_term_bounds_negated_iff
    (f : MilitarySecretsFixedTermFacts) :
    art432WartimeBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 10 * 12 < f.sentencedMonths := by
  unfold art432WartimeBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art432_wartime_basic_fixed_term_bounds_edges :
    art432WartimeBasicFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art432WartimeBasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art432WartimeBasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art432WartimeBasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art432WartimeAggravatedFixedTermBounds :
    LegalModel (MilitarySecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 432 "2"
       "处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故“十年以上有期徒刑”以十五年（15 × 12 个月）为上限。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下界且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第432条第二款特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条以上包括本数）；无期徒刑不在本模型。"
     scopeNote := "只核第432条第二款特别严重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。", "加重档“十年以上有期徒刑”上限按第45条有期徒刑十五年以下的一般上限核定。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (10 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art432_wartime_aggravated_fixed_term_bounds_iff (f : MilitarySecretsFixedTermFacts) :
    art432WartimeAggravatedFixedTermBounds.expected f = .established ↔
      10 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art432WartimeAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art432_wartime_aggravated_fixed_term_bounds_negated_iff
    (f : MilitarySecretsFixedTermFacts) :
    art432WartimeAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 10 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art432WartimeAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art432_wartime_aggravated_fixed_term_bounds_edges :
    art432WartimeAggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art432WartimeAggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art432WartimeAggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art432WartimeAggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art432Elements.reading.source.provision.article.base,
        art432Elements.reading.source.provision.paragraph),
      (art432PeacePenaltyTiers.reading.source.provision.article.base,
        art432PeacePenaltyTiers.reading.source.provision.paragraph),
      (art432PeaceBasicFixedTermBounds.reading.source.provision.article.base,
        art432PeaceBasicFixedTermBounds.reading.source.provision.paragraph),
      (art432PeaceAggravatedFixedTermBounds.reading.source.provision.article.base,
        art432PeaceAggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art432WartimePenaltyTiers.reading.source.provision.article.base,
        art432WartimePenaltyTiers.reading.source.provision.paragraph),
      (art432WartimeBasicFixedTermBounds.reading.source.provision.article.base,
        art432WartimeBasicFixedTermBounds.reading.source.provision.paragraph),
      (art432WartimeAggravatedFixedTermBounds.reading.source.provision.article.base,
        art432WartimeAggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(432, "1"), (432, "1"), (432, "1"), (432, "1"), (432, "2"), (432, "2"), (432, "2")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art432PeacePenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [432] := rfl
example : art432PeaceBasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art432PeaceAggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art432WartimeBasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art432WartimeAggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalMilitarySecretsDisclosure
