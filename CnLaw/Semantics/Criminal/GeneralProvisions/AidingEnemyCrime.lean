import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百一十二条：资敌罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百一十二条：

战时供给敌人武器装备、军用物资资敌的，处十年以上有期徒刑或者无期徒刑；情节较轻的，处三年以上十年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第112条：
构成要件为“战时 ∧ 供给敌人武器装备、军用物资资敌”；
法定刑分基本档与情节较轻档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月；
三年以上十年以下 = 36 至 120 个月）。无期徒刑不在本模型。

本模块不认定立法缺陷。“战时”“供给敌人武器装备、军用物资”“资敌”“情节较轻”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAidingEnemy

open CnLaw CnLaw.Organization

/-! ## 一、第112条：资敌罪的构成要件 -/

@[legal_model] structure AidingEnemyFacts where
  /-- 战时。 -/
  inWartime : FactStatus
  /-- 供给敌人武器装备、军用物资资敌。 -/
  suppliesEnemyWithMilitaryGoods : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art112Elements :
    LegalModel (AidingEnemyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 112 "1"
       "战时供给敌人武器装备、军用物资资敌的，处十年以上有期徒刑或者无期徒刑；情节较轻的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "战时 ∧ 供给敌人武器装备、军用物资资敌的，第112条资敌罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第112条的构成要件：“战时”“供给敌人武器装备、军用物资”“资敌”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时，是否供给敌人武器装备、军用物资资敌。"] },
   fun f => f.inWartime.and f.suppliesEnemyWithMilitaryGoods⟩

theorem art112_elements_iff (f : AidingEnemyFacts) :
    art112Elements.expected f = .established ↔
      f.inWartime = .established ∧ f.suppliesEnemyWithMilitaryGoods = .established := by
  unfold art112Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art112_elements_negated_iff (f : AidingEnemyFacts) :
    art112Elements.expected f = .negated ↔
      f.inWartime = .negated ∨ f.suppliesEnemyWithMilitaryGoods = .negated := by
  unfold art112Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art112_elements_edges :
    art112Elements.expected ⟨.established, .established⟩ = .established ∧
    art112Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art112Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art112Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第112条两档法定刑：基本档与情节较轻档 -/

@[legal_model] structure AidingEnemyPenaltyFacts where
  /-- 第112条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节较轻。 -/
  relativelyMinorCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第112条两档法定刑分量：第一分量为“十年以上有期徒刑或者无期徒刑”基本档，
第二分量为“情节较轻的，处三年以上十年以下有期徒刑”较轻档（两档互斥）。 -/
@[legal_model] def art112PenaltyTiers :
    LegalModel (AidingEnemyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 112 "1"
       "处十年以上有期徒刑或者无期徒刑；情节较轻的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达较轻的，处十年以上有期徒刑或者无期徒刑；构成要件成立且情节较轻的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第112条基本档与情节较轻档的选择；“情节较轻”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     externalFacts := ["第112条构成要件是否成立，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and f.relativelyMinorCircumstances.not,
      f.elementsEstablished.and f.relativelyMinorCircumstances)⟩

theorem art112_penalty_tiers_iff (f : AidingEnemyPenaltyFacts) :
    ((art112PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.relativelyMinorCircumstances = .negated) ∧
    ((art112PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.relativelyMinorCircumstances = .established) := by
  unfold art112PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art112_penalty_tiers_negated_iff (f : AidingEnemyPenaltyFacts) :
    ((art112PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.relativelyMinorCircumstances = .established) ∧
    ((art112PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.relativelyMinorCircumstances = .negated) := by
  unfold art112PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art112_penalty_tiers_exclusive (f : AidingEnemyPenaltyFacts) :
    ¬ ((art112PenaltyTiers.expected f).1 = .established ∧
        (art112PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art112_penalty_tiers_edges :
    (art112PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art112PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art112PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art112PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art112PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art112PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art112PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art112PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第112条有期徒刑幅度：基本档 120–180 月、较轻档 36–120 月（第45条、第99条） -/

@[legal_model] structure AidingEnemyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art112BasicFixedTermBounds :
    LegalModel (AidingEnemyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 112 "1"
       "处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条基本档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第112条基本档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第112条基本档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art112_basic_fixed_term_bounds_iff (f : AidingEnemyFixedTermFacts) :
    art112BasicFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art112BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art112_basic_fixed_term_bounds_negated_iff (f : AidingEnemyFixedTermFacts) :
    art112BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art112BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art112_basic_fixed_term_bounds_edges :
    art112BasicFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art112BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art112BasicFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art112BasicFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

@[legal_model] def art112MinorFixedTermBounds :
    LegalModel (AidingEnemyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 112 "1"
       "情节较轻的，处三年以上十年以下有期徒刑"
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
     conclusion := "第112条情节较轻档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第112条情节较轻档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art112_minor_fixed_term_bounds_iff (f : AidingEnemyFixedTermFacts) :
    art112MinorFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art112MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art112_minor_fixed_term_bounds_negated_iff (f : AidingEnemyFixedTermFacts) :
    art112MinorFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art112MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art112_minor_fixed_term_bounds_edges :
    art112MinorFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art112MinorFixedTermBounds.expected ⟨36⟩ = .established ∧
    art112MinorFixedTermBounds.expected ⟨120⟩ = .established ∧
    art112MinorFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art112Elements.reading.source.provision.article.base,
        art112Elements.reading.source.provision.paragraph),
      (art112PenaltyTiers.reading.source.provision.article.base,
        art112PenaltyTiers.reading.source.provision.paragraph),
      (art112BasicFixedTermBounds.reading.source.provision.article.base,
        art112BasicFixedTermBounds.reading.source.provision.paragraph),
      (art112MinorFixedTermBounds.reading.source.provision.article.base,
        art112MinorFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(112, "1"), (112, "1"), (112, "1"), (112, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art112BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art112MinorFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAidingEnemy
