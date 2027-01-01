import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十七条：私放俘虏罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四百四十七条：

私放俘虏的，处五年以下有期徒刑；私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑。

本模块按「法定刑档次 → 有期徒刑幅度」核验第447条：
两档：基本档“私放俘虏的”处五年以下有期徒刑；加重档“私放重要俘虏、私放俘虏多人或者有其他严重情节的”处五年以上有期徒刑，两档互斥；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上有期徒刑以第45条十五年以下为上限 = 60 至 180 个月）。

本模块不认定立法缺陷。“私放俘虏”“重要俘虏”“私放俘虏多人”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalReleasingPow

open CnLaw CnLaw.Organization

/-! ## 一、第447条两档法定刑：基本档与加重档 -/

@[legal_model] structure ReleasingPowPenaltyFacts where
  /-- 私放俘虏。 -/
  releasesPrisonersOfWar : FactStatus
  /-- 私放重要俘虏、私放俘虏多人或者有其他严重情节。 -/
  importantOrManyPrisonersOrOtherSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第447条两档法定刑分量：第一分量为“私放俘虏的，处五年以下有期徒刑”基本档，
第二分量为“私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art447PenaltyTiers :
    LegalModel (ReleasingPowPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 447 "1"
       "私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 447 "1"
         "私放俘虏的，处五年以下有期徒刑",
         .relatedProvision,
         "第447条前半句规定基本档：私放俘虏的，处五年以下有期徒刑；后半句规定私放重要俘虏、私放俘虏多人或者有其他严重情节的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "私放俘虏且无重要俘虏、多人或严重情节的，处五年以下有期徒刑；私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑；两档互斥。"
     scopeNote := "只核第447条基本档与加重档的选择：“私放俘虏”“重要俘虏”“私放俘虏多人”“其他严重情节”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否私放俘虏，是否私放重要俘虏、私放俘虏多人或者有其他严重情节。"] },
   fun f =>
     (f.releasesPrisonersOfWar.and f.importantOrManyPrisonersOrOtherSerious.not,
      f.releasesPrisonersOfWar.and f.importantOrManyPrisonersOrOtherSerious)⟩

theorem art447_penalty_tiers_iff (f : ReleasingPowPenaltyFacts) :
    ((art447PenaltyTiers.expected f).1 = .established ↔
      f.releasesPrisonersOfWar = .established ∧
        f.importantOrManyPrisonersOrOtherSerious = .negated) ∧
    ((art447PenaltyTiers.expected f).2 = .established ↔
      f.releasesPrisonersOfWar = .established ∧
        f.importantOrManyPrisonersOrOtherSerious = .established) := by
  unfold art447PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art447_penalty_tiers_negated_iff (f : ReleasingPowPenaltyFacts) :
    ((art447PenaltyTiers.expected f).1 = .negated ↔
      f.releasesPrisonersOfWar = .negated ∨
        f.importantOrManyPrisonersOrOtherSerious = .established) ∧
    ((art447PenaltyTiers.expected f).2 = .negated ↔
      f.releasesPrisonersOfWar = .negated ∨
        f.importantOrManyPrisonersOrOtherSerious = .negated) := by
  unfold art447PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art447_penalty_tiers_exclusive (f : ReleasingPowPenaltyFacts) :
    ¬ ((art447PenaltyTiers.expected f).1 = .established ∧
        (art447PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk r s => cases r <;> cases s <;> decide

theorem art447_penalty_tiers_edges :
    (art447PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art447PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art447PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art447PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art447PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art447PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art447PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art447PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第447条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure ReleasingPowFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art447BasicFixedTermBounds :
    LegalModel (ReleasingPowFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 447 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第447条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第447条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）。"
     scopeNote := "只核第447条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art447_basic_fixed_term_bounds_iff (f : ReleasingPowFixedTermFacts) :
    art447BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art447BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art447_basic_fixed_term_bounds_negated_iff (f : ReleasingPowFixedTermFacts) :
    art447BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art447BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art447_basic_fixed_term_bounds_edges :
    art447BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art447BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art447BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art447BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art447AggravatedFixedTermBounds :
    LegalModel (ReleasingPowFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 447 "1"
       "处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故第447条加重档“五年以上有期徒刑”以十五年（15 × 12 个月）为上限。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第447条加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条以上包括本数）。"
     scopeNote := "只核第447条加重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数），上限按第45条一般规定核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。", "加重档无明文上限，按第45条有期徒刑十五年以下的一般上限核定。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art447_aggravated_fixed_term_bounds_iff (f : ReleasingPowFixedTermFacts) :
    art447AggravatedFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art447AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art447_aggravated_fixed_term_bounds_negated_iff (f : ReleasingPowFixedTermFacts) :
    art447AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art447AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art447_aggravated_fixed_term_bounds_edges :
    art447AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art447AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art447AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art447AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art447PenaltyTiers.reading.source.provision.article.base,
        art447PenaltyTiers.reading.source.provision.paragraph),
      (art447BasicFixedTermBounds.reading.source.provision.article.base,
        art447BasicFixedTermBounds.reading.source.provision.paragraph),
      (art447AggravatedFixedTermBounds.reading.source.provision.article.base,
        art447AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(447, "1"), (447, "1"), (447, "1")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art447PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [447] := rfl
example : art447BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art447AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalReleasingPow
