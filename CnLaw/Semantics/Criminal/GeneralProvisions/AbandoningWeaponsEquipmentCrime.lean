import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十条：违抗命令，遗弃武器装备罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十条：

违抗命令，遗弃武器装备的，处五年以下有期徒刑或者拘役；遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第440条：
构成要件为“违抗命令 ∧ 遗弃武器装备”；
法定刑分基本档与加重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“违抗命令”“遗弃”“武器装备”“重要或者大量武器装备”“其他严重情节”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbandoningWeaponsEquipment

open CnLaw CnLaw.Organization

/-! ## 一、第440条：违抗命令，遗弃武器装备罪的构成要件 -/

@[legal_model] structure AbandoningWeaponsEquipmentFacts where
  /-- 违抗命令。 -/
  disobeysOrders : FactStatus
  /-- 遗弃武器装备。 -/
  abandonsWeaponsEquipment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art440Elements :
    LegalModel (AbandoningWeaponsEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 440 "1"
       "违抗命令，遗弃武器装备的，处五年以下有期徒刑或者拘役；遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "违抗命令 ∧ 遗弃武器装备的，第440条违抗命令，遗弃武器装备罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第440条的构成要件：“违抗命令”“遗弃”“武器装备”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违抗命令，是否遗弃武器装备。"] },
   fun f => f.disobeysOrders.and f.abandonsWeaponsEquipment⟩

theorem art440_elements_iff (f : AbandoningWeaponsEquipmentFacts) :
    art440Elements.expected f = .established ↔
      f.disobeysOrders = .established ∧
        f.abandonsWeaponsEquipment = .established := by
  unfold art440Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art440_elements_negated_iff (f : AbandoningWeaponsEquipmentFacts) :
    art440Elements.expected f = .negated ↔
      f.disobeysOrders = .negated ∨ f.abandonsWeaponsEquipment = .negated := by
  unfold art440Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art440_elements_edges :
    art440Elements.expected ⟨.established, .established⟩ = .established ∧
    art440Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art440Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art440Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第440条两档法定刑：基本档与加重档 -/

@[legal_model] structure AbandoningWeaponsEquipmentPenaltyFacts where
  /-- 第440条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 遗弃重要或者大量武器装备，或者有其他严重情节。 -/
  abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第440条两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art440PenaltyTiers :
    LegalModel (AbandoningWeaponsEquipmentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 440 "1"
       "遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 440 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第440条前半句规定基本档五年以下有期徒刑或者拘役；后半句规定遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属加重情形的，处五年以下有期徒刑或者拘役；构成要件成立且遗弃重要或者大量武器装备或者有其他严重情节的，处五年以上有期徒刑。"
     scopeNote := "只核第440条的基本档与加重档选择；“重要或者大量武器装备”“其他严重情节”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第440条构成要件是否成立，是否遗弃重要或者大量武器装备，或者有其他严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
       f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances.not,
      f.elementsEstablished.and
       f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances)⟩

theorem art440_penalty_tiers_iff (f : AbandoningWeaponsEquipmentPenaltyFacts) :
    ((art440PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances = .negated) ∧
    ((art440PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances = .established) := by
  unfold art440PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art440_penalty_tiers_negated_iff (f : AbandoningWeaponsEquipmentPenaltyFacts) :
    ((art440PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances = .established) ∧
    ((art440PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.abandonsImportantOrLargeQuantityOrOtherSeriousCircumstances = .negated) := by
  unfold art440PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art440_penalty_tiers_exclusive (f : AbandoningWeaponsEquipmentPenaltyFacts) :
    ¬ ((art440PenaltyTiers.expected f).1 = .established ∧
        (art440PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art440_penalty_tiers_edges :
    (art440PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art440PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art440PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art440PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art440PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art440PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art440PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art440PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第440条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure AbandoningWeaponsEquipmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art440BasicFixedTermBounds :
    LegalModel (AbandoningWeaponsEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 440 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第440条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第440条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第440条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art440_basic_fixed_term_bounds_iff (f : AbandoningWeaponsEquipmentFixedTermFacts) :
    art440BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art440BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art440_basic_fixed_term_bounds_negated_iff (f : AbandoningWeaponsEquipmentFixedTermFacts) :
    art440BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art440BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art440_basic_fixed_term_bounds_edges :
    art440BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art440BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art440BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art440BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art440AggravatedFixedTermBounds :
    LegalModel (AbandoningWeaponsEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 440 "1"
       "遗弃重要或者大量武器装备的，或者有其他严重情节的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第440条加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第440条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art440_aggravated_fixed_term_bounds_iff (f : AbandoningWeaponsEquipmentFixedTermFacts) :
    art440AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art440AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art440_aggravated_fixed_term_bounds_negated_iff
    (f : AbandoningWeaponsEquipmentFixedTermFacts) :
    art440AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art440AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art440_aggravated_fixed_term_bounds_edges :
    art440AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art440AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art440AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art440AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art440Elements.reading.source.provision.article.base,
        art440Elements.reading.source.provision.paragraph),
      (art440PenaltyTiers.reading.source.provision.article.base,
        art440PenaltyTiers.reading.source.provision.paragraph),
      (art440BasicFixedTermBounds.reading.source.provision.article.base,
        art440BasicFixedTermBounds.reading.source.provision.paragraph),
      (art440AggravatedFixedTermBounds.reading.source.provision.article.base,
        art440AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(440, "1"), (440, "1"), (440, "1"), (440, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art440BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art440AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art440PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [440] := rfl

end CnLaw.Semantics.CriminalAbandoningWeaponsEquipment
