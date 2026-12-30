import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十九条：非法出卖、转让军队武器装备罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十九条：

非法出卖、转让军队武器装备的，处三年以上十年以下有期徒刑；出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第439条：
构成要件为“非法出卖军队武器装备 ∨ 转让军队武器装备”；
法定刑分基本档与加重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以上十年以下 = 36 至 120 个月；十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。
无期徒刑、死刑不在本模型。

本模块不认定立法缺陷。“军队武器装备”“非法出卖”“转让”“大量武器装备”“其他特别严重情节”的认定、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalSaleOfMilitaryWeaponsEquipment

open CnLaw CnLaw.Organization

/-! ## 一、第439条：非法出卖、转让军队武器装备罪的构成要件 -/

@[legal_model] structure IllegalSaleOfMilitaryWeaponsEquipmentFacts where
  /-- 非法出卖军队武器装备。 -/
  illegallySellsMilitaryWeaponsEquipment : FactStatus
  /-- 转让军队武器装备。 -/
  transfersMilitaryWeaponsEquipment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art439Elements :
    LegalModel (IllegalSaleOfMilitaryWeaponsEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 439 "1"
       "非法出卖、转让军队武器装备的，处三年以上十年以下有期徒刑；出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "非法出卖军队武器装备 ∨ 转让军队武器装备的，第439条非法出卖、转让军队武器装备罪的构成要件成立；两种行为均不成立的不成立。"
     scopeNote := "只核第439条的构成要件：“军队武器装备”“非法出卖”“转让”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法出卖军队武器装备，是否转让军队武器装备。"] },
   fun f =>
     f.illegallySellsMilitaryWeaponsEquipment.or f.transfersMilitaryWeaponsEquipment⟩

theorem art439_elements_iff (f : IllegalSaleOfMilitaryWeaponsEquipmentFacts) :
    art439Elements.expected f = .established ↔
      (f.illegallySellsMilitaryWeaponsEquipment = .established ∨
        f.transfersMilitaryWeaponsEquipment = .established) := by
  unfold art439Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art439_elements_negated_iff (f : IllegalSaleOfMilitaryWeaponsEquipmentFacts) :
    art439Elements.expected f = .negated ↔
      (f.illegallySellsMilitaryWeaponsEquipment = .negated ∧
        f.transfersMilitaryWeaponsEquipment = .negated) := by
  unfold art439Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art439_elements_edges :
    art439Elements.expected ⟨.established, .negated⟩ = .established ∧
    art439Elements.expected ⟨.negated, .established⟩ = .established ∧
    art439Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art439Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art439Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第439条两档法定刑：基本档与加重档 -/

@[legal_model] structure IllegalSaleOfMilitaryWeaponsPenaltyFacts where
  /-- 第439条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 出卖、转让大量武器装备或者有其他特别严重情节。 -/
  sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第439条两档法定刑分量：第一分量为“三年以上十年以下有期徒刑”基本档，
第二分量为“出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑”加重档。 -/
@[legal_model] def art439PenaltyTiers :
    LegalModel (IllegalSaleOfMilitaryWeaponsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 439 "1"
       "出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 439 "1"
         "处三年以上十年以下有期徒刑",
         .relatedProvision,
         "第439条前半句规定基本档三年以上十年以下有期徒刑；后半句规定出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属加重情形的，处三年以上十年以下有期徒刑；构成要件成立且出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。"
     scopeNote := "只核第439条的基本档与加重档选择；“大量武器装备”“其他特别严重情节”的认定与宣告刑裁量由外部核定；无期徒刑、死刑不在本模型。"
     externalFacts := ["第439条构成要件是否成立，是否出卖、转让大量武器装备或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
       f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances.not,
      f.elementsEstablished.and
       f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances)⟩

theorem art439_penalty_tiers_iff (f : IllegalSaleOfMilitaryWeaponsPenaltyFacts) :
    ((art439PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances = .negated) ∧
    ((art439PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances = .established) := by
  unfold art439PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art439_penalty_tiers_negated_iff (f : IllegalSaleOfMilitaryWeaponsPenaltyFacts) :
    ((art439PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances = .established) ∧
    ((art439PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.sellsOrTransfersLargeQuantityOrHasOtherEspeciallySeriousCircumstances = .negated) := by
  unfold art439PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art439_penalty_tiers_exclusive (f : IllegalSaleOfMilitaryWeaponsPenaltyFacts) :
    ¬ ((art439PenaltyTiers.expected f).1 = .established ∧
        (art439PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art439_penalty_tiers_edges :
    (art439PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art439PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art439PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art439PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art439PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art439PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art439PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art439PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第439条有期徒刑幅度：基本档 36–120 月、加重档 120–180 月（第45条、第99条） -/

@[legal_model] structure IllegalSaleOfMilitaryWeaponsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art439BasicFixedTermBounds :
    LegalModel (IllegalSaleOfMilitaryWeaponsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 439 "1"
       "处三年以上十年以下有期徒刑"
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
     conclusion := "第439条基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第439条基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art439_basic_fixed_term_bounds_iff (f : IllegalSaleOfMilitaryWeaponsFixedTermFacts) :
    art439BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art439BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art439_basic_fixed_term_bounds_negated_iff (f : IllegalSaleOfMilitaryWeaponsFixedTermFacts) :
    art439BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art439BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art439_basic_fixed_term_bounds_edges :
    art439BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art439BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art439BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art439BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art439AggravatedFixedTermBounds :
    LegalModel (IllegalSaleOfMilitaryWeaponsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 439 "1"
       "出卖、转让大量武器装备或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第439条加重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第439条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art439_aggravated_fixed_term_bounds_iff (f : IllegalSaleOfMilitaryWeaponsFixedTermFacts) :
    art439AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art439AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art439_aggravated_fixed_term_bounds_negated_iff
    (f : IllegalSaleOfMilitaryWeaponsFixedTermFacts) :
    art439AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art439AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art439_aggravated_fixed_term_bounds_edges :
    art439AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art439AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art439AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art439AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art439Elements.reading.source.provision.article.base,
        art439Elements.reading.source.provision.paragraph),
      (art439PenaltyTiers.reading.source.provision.article.base,
        art439PenaltyTiers.reading.source.provision.paragraph),
      (art439BasicFixedTermBounds.reading.source.provision.article.base,
        art439BasicFixedTermBounds.reading.source.provision.paragraph),
      (art439AggravatedFixedTermBounds.reading.source.provision.article.base,
        art439AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(439, "1"), (439, "1"), (439, "1"), (439, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art439BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art439AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art439PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [439] := rfl

end CnLaw.Semantics.CriminalIllegalSaleOfMilitaryWeaponsEquipment
