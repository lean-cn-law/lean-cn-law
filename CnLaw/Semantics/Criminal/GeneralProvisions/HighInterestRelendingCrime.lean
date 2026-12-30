import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十五条：高利转贷罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十五条第一款：以转贷牟利为目的，套取金融机构信贷资金高利转贷他人，违法所得数额较大的，
处三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金；数额巨大的，
处三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
处三年以下有期徒刑或者拘役。

本模块按「第175条第1款构成要件（以转贷牟利为目的 ∧ 套取金融机构信贷资金 ∧ 高利转贷他人 ∧
违法所得数额较大）→ 两档法定刑 → 两档有期徒刑幅度 → 罚金按违法所得一倍以上五倍以下的精确倍数区间
→ 第2款单位犯罪转致与责任人员有期徒刑幅度」核验第175条：
基本档（违法所得数额较大且数额巨大否定）处三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金；
加重档（违法所得数额巨大）处三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金；
两档互斥。基本档有期徒刑为 6–36 个月（第45条六个月下限、第99条“以下”包括本数），
加重档为 36–84 个月（第99条“以上”“以下”包括本数）；拘役不在本模型。
罚金以“违法所得 × 1 ≤ 罚金 ≤ 违法所得 × 5”的整数分不等式精确表示。

本模块不认定立法缺陷。“以转贷牟利为目的”“套取金融机构信贷资金”“高利转贷他人”“违法所得”
“数额较大”“数额巨大”“单位”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），
拘役、罚金数额的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalHighInterestRelending

open CnLaw CnLaw.Organization

/-! ## 一、第175条第1款：高利转贷罪的构成要件 -/

@[legal_model] structure HighInterestRelendingFacts where
  /-- 以转贷牟利为目的。 -/
  purposeOfProfitingFromRelending : FactStatus
  /-- 套取金融机构信贷资金。 -/
  obtainsCreditFunds : FactStatus
  /-- 高利转贷他人。 -/
  relendsAtHighInterestToOthers : FactStatus
  /-- 违法所得数额较大。 -/
  illegalGainsRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175Elements :
    LegalModel (HighInterestRelendingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "1"
       "以转贷牟利为目的，套取金融机构信贷资金高利转贷他人，违法所得数额较大的"
     methods := [.literal]
     conclusion := "以转贷牟利为目的，套取金融机构信贷资金高利转贷他人，违法所得数额较大的，第175条第1款高利转贷罪构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第175条第1款构成要件：以转贷牟利为目的 ∧ 套取金融机构信贷资金 ∧ 高利转贷他人 ∧ 违法所得数额较大；“转贷牟利目的”“套取”“金融机构信贷资金”“高利转贷他人”“违法所得”“数额较大”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以转贷牟利为目的，是否套取金融机构信贷资金，是否高利转贷他人，违法所得是否数额较大。"] },
   fun f =>
     ((f.purposeOfProfitingFromRelending.and f.obtainsCreditFunds).and
        f.relendsAtHighInterestToOthers).and f.illegalGainsRelativelyLarge⟩

theorem art175_elements_iff (f : HighInterestRelendingFacts) :
    art175Elements.expected f = .established ↔
      f.purposeOfProfitingFromRelending = .established ∧
        f.obtainsCreditFunds = .established ∧
          f.relendsAtHighInterestToOthers = .established ∧
            f.illegalGainsRelativelyLarge = .established := by
  unfold art175Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art175_elements_negated_iff (f : HighInterestRelendingFacts) :
    art175Elements.expected f = .negated ↔
      f.purposeOfProfitingFromRelending = .negated ∨
        f.obtainsCreditFunds = .negated ∨
          f.relendsAtHighInterestToOthers = .negated ∨
            f.illegalGainsRelativelyLarge = .negated := by
  unfold art175Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art175_elements_edges :
    art175Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art175Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art175Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art175Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .negated ∧
    art175Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .negated ∧
    art175Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art175Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .undetermined := by
  decide

/-! ## 二、第175条第1款两档法定刑：基本档与违法所得数额巨大加重档 -/

@[legal_model] structure Art175PenaltyFacts where
  /-- 第175条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 违法所得数额巨大。 -/
  illegalGainsHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第175条第1款两档法定刑分量：第一分量为“违法所得数额较大的，处三年以下有期徒刑或者拘役，
并处违法所得一倍以上五倍以下罚金”基本档，第二分量为“数额巨大的，处三年以上七年以下有期徒刑，
并处违法所得一倍以上五倍以下罚金”加重档。 -/
@[legal_model] def art175PenaltyTiers :
    LegalModel (Art175PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "1"
       "以转贷牟利为目的，套取金融机构信贷资金高利转贷他人，违法所得数额较大的，处三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金；数额巨大的，处三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第175条第1款构成要件成立且违法所得数额巨大否定 → 基本档（三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金）；构成要件成立且违法所得数额巨大成立 → 加重档（三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金）；两档互斥。"
     scopeNote := "只核第175条第1款两档法定刑选择：违法所得数额巨大成立进入加重档，否定且构成要件成立为基本档；拘役、罚金裁量与宣告刑裁量不在本模型。"
     externalFacts := ["第175条第1款构成要件是否成立，违法所得是否数额巨大。"] },
   fun f => (f.elementsEstablished.and f.illegalGainsHuge.not,
      f.elementsEstablished.and f.illegalGainsHuge)⟩

theorem art175_penalty_tiers_iff (f : Art175PenaltyFacts) :
    ((art175PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.illegalGainsHuge = .negated) ∧
    ((art175PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.illegalGainsHuge = .established) := by
  unfold art175PenaltyTiers
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art175_penalty_tiers_negated_iff (f : Art175PenaltyFacts) :
    ((art175PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.illegalGainsHuge = .established) ∧
    ((art175PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.illegalGainsHuge = .negated) := by
  unfold art175PenaltyTiers
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art175_penalty_tiers_exclusive (f : Art175PenaltyFacts) :
    ¬ ((art175PenaltyTiers.expected f).1 = .established ∧
        (art175PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art175_penalty_tiers_edges :
    (art175PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art175PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art175PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art175PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art175PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art175PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art175PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art175PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第175条第1款两档有期徒刑幅度：基本档 6–36 月、加重档 36–84 月 -/

@[legal_model] structure Relending175FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art175BasicFixedTermBounds :
    LegalModel (Relending175FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "1"
       "违法所得数额较大的，处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第175条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第175条基本档“三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第175条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art175_basic_fixed_term_bounds_iff (f : Relending175FixedTermFacts) :
    art175BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art175BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_basic_fixed_term_bounds_negated_iff (f : Relending175FixedTermFacts) :
    art175BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art175BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_basic_fixed_term_bounds_edges :
    art175BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art175BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art175BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art175BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art175AggravatedFixedTermBounds :
    LegalModel (Relending175FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "1"
       "数额巨大的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第175条加重档“三年以上七年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第175条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第175条加重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art175_aggravated_fixed_term_bounds_iff (f : Relending175FixedTermFacts) :
    art175AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art175AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_aggravated_fixed_term_bounds_negated_iff (f : Relending175FixedTermFacts) :
    art175AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art175AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_aggravated_fixed_term_bounds_edges :
    art175AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art175AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art175AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art175AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第175条第1款罚金：违法所得一倍以上五倍以下（两档同此幅度） -/

@[legal_model] structure Relending175FineFacts where
  /-- 违法所得（单位：分，1元=100分）。 -/
  illegalGainsFen : Nat
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art175FineRange :
    LegalModel (Relending175FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "1"
       "并处违法所得一倍以上五倍以下罚金"
     methods := [.literal]
     conclusion := "第175条第1款两档罚金均为违法所得一倍以上五倍以下：违法所得 × 1 ≤ 罚金 ≤ 违法所得 × 5（含本数，以整数分精确表示）；违法所得为0分时仅罚金0分成立；两档适用同一幅度。"
     scopeNote := "只核第175条第1款罚金与违法所得的倍数区间（第99条“以上”“以下”包括本数）；罚金裁量、违法所得计算口径与宣告刑裁量不在本模型。"
     assumptions := ["违法所得与罚金均以整数分表示，1元=100分；倍数关系以交叉相乘整数不等式核验，无浮点近似。"]
     externalFacts := ["违法所得金额（分），法院拟判处的罚金金额（分）。"] },
   fun f => FactStatus.ofBool (decide (f.illegalGainsFen ≤ f.fineFen ∧
     f.fineFen ≤ 5 * f.illegalGainsFen))⟩

theorem art175_fine_range_iff (f : Relending175FineFacts) :
    art175FineRange.expected f = .established ↔
      f.illegalGainsFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.illegalGainsFen := by
  unfold art175FineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_fine_range_negated_iff (f : Relending175FineFacts) :
    art175FineRange.expected f = .negated ↔
      f.fineFen < f.illegalGainsFen ∨ 5 * f.illegalGainsFen < f.fineFen := by
  unfold art175FineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_fine_range_edges :
    art175FineRange.expected ⟨10_000, 9_999⟩ = .negated ∧
    art175FineRange.expected ⟨10_000, 10_000⟩ = .established ∧
    art175FineRange.expected ⟨10_000, 50_000⟩ = .established ∧
    art175FineRange.expected ⟨10_000, 50_001⟩ = .negated ∧
    art175FineRange.expected ⟨0, 0⟩ = .established ∧
    art175FineRange.expected ⟨0, 1⟩ = .negated := by
  decide

/-! ## 五、第175条第2款：单位犯罪的双罚转致与责任人员有期徒刑幅度 -/

@[legal_model] structure Art175UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第175条第1款之罪。 -/
  commitsPara1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art175UnitCrime :
    LegalModel (Art175UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "单位犯第175条第1款之罪的，第175条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。"
     scopeNote := "只核第175条第2款的适用条件：单位 ∧ 犯前款罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与对单位判处罚金的数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第175条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsPara1Crime⟩

theorem art175_unit_crime_iff (f : Art175UnitCrimeFacts) :
    art175UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsPara1Crime = .established := by
  unfold art175UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art175_unit_crime_negated_iff (f : Art175UnitCrimeFacts) :
    art175UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsPara1Crime = .negated := by
  unfold art175UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art175_unit_crime_edges :
    art175UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art175UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art175UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art175UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art175UnitResponsibleFixedTermBounds :
    LegalModel (Relending175FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 175 "2"
       "对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第175条第2款单位犯罪责任人员“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第175条第2款单位犯罪中直接负责的主管人员和其他直接责任人员“处三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第175条第2款对直接负责的主管人员和其他直接责任人员“三年以下有期徒刑或者拘役”的有期徒刑闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art175_unit_responsible_fixed_term_bounds_iff (f : Relending175FixedTermFacts) :
    art175UnitResponsibleFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art175UnitResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art175_unit_responsible_fixed_term_bounds_negated_iff
    (f : Relending175FixedTermFacts) :
    art175UnitResponsibleFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art175UnitResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art175_unit_responsible_fixed_term_bounds_edges :
    art175UnitResponsibleFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art175UnitResponsibleFixedTermBounds.expected ⟨6⟩ = .established ∧
    art175UnitResponsibleFixedTermBounds.expected ⟨36⟩ = .established ∧
    art175UnitResponsibleFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art175Elements.reading.source.provision.article.base,
        art175Elements.reading.source.provision.paragraph),
      (art175PenaltyTiers.reading.source.provision.article.base,
        art175PenaltyTiers.reading.source.provision.paragraph),
      (art175BasicFixedTermBounds.reading.source.provision.article.base,
        art175BasicFixedTermBounds.reading.source.provision.paragraph),
      (art175AggravatedFixedTermBounds.reading.source.provision.article.base,
        art175AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art175FineRange.reading.source.provision.article.base,
        art175FineRange.reading.source.provision.paragraph),
      (art175UnitCrime.reading.source.provision.article.base,
        art175UnitCrime.reading.source.provision.paragraph),
      (art175UnitResponsibleFixedTermBounds.reading.source.provision.article.base,
        art175UnitResponsibleFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(175, "1"), (175, "1"), (175, "1"), (175, "1"), (175, "1"), (175, "2"),
        (175, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art175BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art175AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art175UnitResponsibleFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalHighInterestRelending
