import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十条：军人叛逃罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十条（两款）：

第一款：在履行公务期间，擅离岗位，叛逃境外或者在境外叛逃，危害国家军事利益的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上有期徒刑。
第二款：驾驶航空器、舰船叛逃的，或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第430条：
第1款构成要件为“在履行公务期间擅离岗位 ∧ （叛逃境外 ∨ 在境外叛逃） ∧ 危害国家军事利益”；
第1款法定刑分基本档与情节严重档（两档互斥）；
第2款构成要件为“驾驶航空器、舰船叛逃 ∨ 有其他特别严重情节”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月；
十年以上依第45条上限十五年 = 120 至 180 个月）。拘役、无期徒刑与死刑不在本模型。

本模块不认定立法缺陷。“履行公务期间”“擅离岗位”“叛逃境外”“在境外叛逃”“危害国家军事利益”
“情节严重”“驾驶航空器、舰船叛逃”“其他特别严重情节”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMilitaryDefection

open CnLaw CnLaw.Organization

/-! ## 一、第430条第1款：军人叛逃罪的构成要件 -/

@[legal_model] structure MilitaryDefectionFacts where
  /-- 在履行公务期间，擅离岗位。 -/
  leavesPostDuringOfficialDuty : FactStatus
  /-- 叛逃境外。 -/
  defectsToAbroad : FactStatus
  /-- 在境外叛逃。 -/
  defectsWhileOutsideCountry : FactStatus
  /-- 危害国家军事利益。 -/
  harmsStateMilitaryInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art430Para1Elements :
    LegalModel (MilitaryDefectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "1"
       "在履行公务期间，擅离岗位，叛逃境外或者在境外叛逃，危害国家军事利益的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "在履行公务期间擅离岗位 ∧ （叛逃境外 ∨ 在境外叛逃） ∧ 危害国家军事利益的，第430条第1款军人叛逃罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第430条第1款的构成要件：“履行公务期间”“擅离岗位”“叛逃境外”“在境外叛逃”“危害国家军事利益”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在履行公务期间擅离岗位，是否叛逃境外或者在境外叛逃，是否危害国家军事利益。"] },
   fun f =>
     (f.leavesPostDuringOfficialDuty.and
       (f.defectsToAbroad.or f.defectsWhileOutsideCountry)).and
       f.harmsStateMilitaryInterests⟩

theorem art430_para1_elements_iff (f : MilitaryDefectionFacts) :
    art430Para1Elements.expected f = .established ↔
      (f.leavesPostDuringOfficialDuty = .established ∧
        (f.defectsToAbroad = .established ∨ f.defectsWhileOutsideCountry = .established) ∧
        f.harmsStateMilitaryInterests = .established) := by
  unfold art430Para1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art430_para1_elements_negated_iff (f : MilitaryDefectionFacts) :
    art430Para1Elements.expected f = .negated ↔
      (f.leavesPostDuringOfficialDuty = .negated ∨
        (f.defectsToAbroad = .negated ∧ f.defectsWhileOutsideCountry = .negated) ∨
        f.harmsStateMilitaryInterests = .negated) := by
  unfold art430Para1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art430_para1_elements_edges :
    art430Para1Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art430Para1Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art430Para1Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art430Para1Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art430Para1Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art430Para1Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art430Para1Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art430Para1Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第430条第1款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure MilitaryDefectionPenaltyFacts where
  /-- 第430条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第430条第1款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处五年以上有期徒刑”情节严重档。 -/
@[legal_model] def art430PenaltyTiers :
    LegalModel (MilitaryDefectionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "1"
       "情节严重的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第430条第1款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定情节严重的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处五年以下有期徒刑或者拘役；构成要件成立且情节严重的，处五年以上有期徒刑。"
     scopeNote := "只核第430条第1款的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第430条第1款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art430_penalty_tiers_iff (f : MilitaryDefectionPenaltyFacts) :
    ((art430PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art430PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art430PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art430_penalty_tiers_negated_iff (f : MilitaryDefectionPenaltyFacts) :
    ((art430PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art430PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art430PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art430_penalty_tiers_exclusive (f : MilitaryDefectionPenaltyFacts) :
    ¬ ((art430PenaltyTiers.expected f).1 = .established ∧
        (art430PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art430_penalty_tiers_edges :
    (art430PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art430PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art430PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art430PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art430PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art430PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art430PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art430PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第430条第1款有期徒刑幅度：基本档 6–60 月、情节严重档 60–180 月（第45条、第99条） -/

@[legal_model] structure MilitaryDefectionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art430BasicFixedTermBounds :
    LegalModel (MilitaryDefectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第430条第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第430条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第430条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art430_basic_fixed_term_bounds_iff (f : MilitaryDefectionFixedTermFacts) :
    art430BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art430BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art430_basic_fixed_term_bounds_negated_iff (f : MilitaryDefectionFixedTermFacts) :
    art430BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art430BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art430_basic_fixed_term_bounds_edges :
    art430BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art430BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art430BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art430BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art430AggravatedFixedTermBounds :
    LegalModel (MilitaryDefectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "1"
       "情节严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条情节严重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第430条第1款情节严重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第430条第1款情节严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art430_aggravated_fixed_term_bounds_iff (f : MilitaryDefectionFixedTermFacts) :
    art430AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art430AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art430_aggravated_fixed_term_bounds_negated_iff (f : MilitaryDefectionFixedTermFacts) :
    art430AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art430AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art430_aggravated_fixed_term_bounds_edges :
    art430AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art430AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art430AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art430AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第430条第2款：驾驶航空器、舰船叛逃等特别严重情形的构成要件 -/

@[legal_model] structure MilitaryDefectionParagraphTwoFacts where
  /-- 驾驶航空器、舰船叛逃。 -/
  defectsPilotingAircraftOrWarship : FactStatus
  /-- 有其他特别严重情节。 -/
  hasOtherEspeciallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art430Para2Elements :
    LegalModel (MilitaryDefectionParagraphTwoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "2"
       "驾驶航空器、舰船叛逃的，或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "驾驶航空器、舰船叛逃 ∨ 有其他特别严重情节的，第430条第2款情形成立，处十年以上有期徒刑、无期徒刑或者死刑；二者均不成立的不成立。"
     scopeNote := "只核第430条第2款的情形要件：“驾驶航空器、舰船叛逃”“其他特别严重情节”的认定由外部事实或有权解释核定；无期徒刑、死刑不在本模型。"
     externalFacts := ["是否驾驶航空器、舰船叛逃，是否有其他特别严重情节。"] },
   fun f =>
     f.defectsPilotingAircraftOrWarship.or f.hasOtherEspeciallySeriousCircumstances⟩

theorem art430_para2_elements_iff (f : MilitaryDefectionParagraphTwoFacts) :
    art430Para2Elements.expected f = .established ↔
      (f.defectsPilotingAircraftOrWarship = .established ∨
        f.hasOtherEspeciallySeriousCircumstances = .established) := by
  unfold art430Para2Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art430_para2_elements_negated_iff (f : MilitaryDefectionParagraphTwoFacts) :
    art430Para2Elements.expected f = .negated ↔
      (f.defectsPilotingAircraftOrWarship = .negated ∧
        f.hasOtherEspeciallySeriousCircumstances = .negated) := by
  unfold art430Para2Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art430_para2_elements_edges :
    art430Para2Elements.expected ⟨.established, .negated⟩ = .established ∧
    art430Para2Elements.expected ⟨.negated, .established⟩ = .established ∧
    art430Para2Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art430Para2Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art430Para2Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 五、第430条第2款有期徒刑幅度：十年以上 = 120–180 个月（第45条、第99条） -/

@[legal_model] structure MilitaryDefectionParagraphTwoFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art430Para2FixedTermBounds :
    LegalModel (MilitaryDefectionParagraphTwoFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 430 "2"
       "处十年以上有期徒刑、无期徒刑或者死刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第430条第2款“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第430条第2款“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第430条第2款有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art430_para2_fixed_term_bounds_iff (f : MilitaryDefectionParagraphTwoFixedTermFacts) :
    art430Para2FixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art430Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art430_para2_fixed_term_bounds_negated_iff (f : MilitaryDefectionParagraphTwoFixedTermFacts) :
    art430Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art430Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art430_para2_fixed_term_bounds_edges :
    art430Para2FixedTermBounds.expected ⟨119⟩ = .negated ∧
    art430Para2FixedTermBounds.expected ⟨120⟩ = .established ∧
    art430Para2FixedTermBounds.expected ⟨180⟩ = .established ∧
    art430Para2FixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art430Para1Elements.reading.source.provision.article.base,
        art430Para1Elements.reading.source.provision.paragraph),
      (art430PenaltyTiers.reading.source.provision.article.base,
        art430PenaltyTiers.reading.source.provision.paragraph),
      (art430BasicFixedTermBounds.reading.source.provision.article.base,
        art430BasicFixedTermBounds.reading.source.provision.paragraph),
      (art430AggravatedFixedTermBounds.reading.source.provision.article.base,
        art430AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art430Para2Elements.reading.source.provision.article.base,
        art430Para2Elements.reading.source.provision.paragraph),
      (art430Para2FixedTermBounds.reading.source.provision.article.base,
        art430Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(430, "1"), (430, "1"), (430, "1"), (430, "1"), (430, "2"), (430, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art430BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art430AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art430Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art430PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [430] := rfl

end CnLaw.Semantics.CriminalMilitaryDefection
