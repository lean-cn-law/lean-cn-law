import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十三条：投降罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十三条：

第一款：在战场上贪生怕死，自动放下武器投降敌人的，处三年以上十年以下有期徒刑；情节严重的，处十年以上有期徒刑或者无期徒刑。
第二款：投降后为敌人效劳的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第423条：
第一款构成要件为“在战场上贪生怕死 ∧ 自动放下武器投降敌人”；法定刑分基本档与情节严重档（两档互斥）；
第二款构成要件为“投降 ∧ 为敌人效劳”；法定刑为十年以上有期徒刑、无期徒刑或者死刑（本模型只核十年以上有期徒刑 120 至 180 个月）。
有期徒刑幅度依第45条与第99条核定（三年以上十年以下 = 36 至 120 个月；十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。
无期徒刑、死刑不在本模型。

本模块不认定立法缺陷。“战场”“贪生怕死”“自动放下武器投降敌人”“情节严重”“为敌人效劳”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSurrender

open CnLaw CnLaw.Organization

/-! ## 一、第423条第一款：投降罪的构成要件 -/

@[legal_model] structure SurrenderFacts where
  /-- 在战场上贪生怕死。 -/
  fearsDeathOnBattlefield : FactStatus
  /-- 自动放下武器投降敌人。 -/
  voluntarilyLaysDownArmsAndSurrendersToEnemy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art423Elements :
    LegalModel (SurrenderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "1"
       "在战场上贪生怕死，自动放下武器投降敌人的，处三年以上十年以下有期徒刑；情节严重的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "在战场上贪生怕死 ∧ 自动放下武器投降敌人的，第423条第一款投降罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第423条第一款的构成要件：“战场”“贪生怕死”“自动放下武器投降敌人”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在战场上贪生怕死，是否自动放下武器投降敌人。"] },
   fun f => f.fearsDeathOnBattlefield.and f.voluntarilyLaysDownArmsAndSurrendersToEnemy⟩

theorem art423_elements_iff (f : SurrenderFacts) :
    art423Elements.expected f = .established ↔
      f.fearsDeathOnBattlefield = .established ∧
        f.voluntarilyLaysDownArmsAndSurrendersToEnemy = .established := by
  unfold art423Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art423_elements_negated_iff (f : SurrenderFacts) :
    art423Elements.expected f = .negated ↔
      f.fearsDeathOnBattlefield = .negated ∨
        f.voluntarilyLaysDownArmsAndSurrendersToEnemy = .negated := by
  unfold art423Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art423_elements_edges :
    art423Elements.expected ⟨.established, .established⟩ = .established ∧
    art423Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art423Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art423Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第423条第一款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure SurrenderPenaltyFacts where
  /-- 第423条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第423条第一款两档法定刑分量：第一分量为“三年以上十年以下有期徒刑”基本档，
第二分量为“情节严重的，处十年以上有期徒刑或者无期徒刑”加重档。 -/
@[legal_model] def art423PenaltyTiers :
    LegalModel (SurrenderPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "1"
       "情节严重的，处十年以上有期徒刑或者无期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "1"
         "处三年以上十年以下有期徒刑",
         .relatedProvision,
         "第423条第一款前半句规定基本档三年以上十年以下有期徒刑；后半句规定情节严重的，处十年以上有期徒刑或者无期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达严重的，处三年以上十年以下有期徒刑；构成要件成立且情节严重的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第423条第一款的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     externalFacts := ["第423条第一款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art423_penalty_tiers_iff (f : SurrenderPenaltyFacts) :
    ((art423PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art423PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art423PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art423_penalty_tiers_negated_iff (f : SurrenderPenaltyFacts) :
    ((art423PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art423PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art423PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art423_penalty_tiers_exclusive (f : SurrenderPenaltyFacts) :
    ¬ ((art423PenaltyTiers.expected f).1 = .established ∧
        (art423PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art423_penalty_tiers_edges :
    (art423PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art423PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art423PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art423PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art423PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art423PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art423PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art423PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第423条有期徒刑幅度：基本档 36–120 月、加重档 120–180 月、第二款 120–180 月（第45条、第99条） -/

@[legal_model] structure SurrenderFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art423BasicFixedTermBounds :
    LegalModel (SurrenderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "1"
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
     conclusion := "第423条第一款基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第423条第一款基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art423_basic_fixed_term_bounds_iff (f : SurrenderFixedTermFacts) :
    art423BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art423BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art423_basic_fixed_term_bounds_negated_iff (f : SurrenderFixedTermFacts) :
    art423BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art423BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art423_basic_fixed_term_bounds_edges :
    art423BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art423BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art423BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art423BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art423AggravatedFixedTermBounds :
    LegalModel (SurrenderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "1"
       "情节严重的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条情节严重档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第423条第一款情节严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第423条第一款情节严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art423_aggravated_fixed_term_bounds_iff (f : SurrenderFixedTermFacts) :
    art423AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art423AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art423_aggravated_fixed_term_bounds_negated_iff (f : SurrenderFixedTermFacts) :
    art423AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art423AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art423_aggravated_fixed_term_bounds_edges :
    art423AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art423AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art423AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art423AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第423条第二款：投降后为敌人效劳 -/

@[legal_model] structure ServingEnemyAfterSurrenderFacts where
  /-- 投降。 -/
  surrenders : FactStatus
  /-- 投降后为敌人效劳。 -/
  servesEnemyAfterSurrender : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art423ServingEnemyElements :
    LegalModel (ServingEnemyAfterSurrenderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "2"
       "投降后为敌人效劳的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "投降 ∧ 投降后为敌人效劳的，第423条第二款投降后为敌人效劳的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第423条第二款的构成要件：“投降”“为敌人效劳”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否投降，是否投降后为敌人效劳。"] },
   fun f => f.surrenders.and f.servesEnemyAfterSurrender⟩

theorem art423_serving_enemy_elements_iff (f : ServingEnemyAfterSurrenderFacts) :
    art423ServingEnemyElements.expected f = .established ↔
      f.surrenders = .established ∧ f.servesEnemyAfterSurrender = .established := by
  unfold art423ServingEnemyElements
  simp only [FactStatus.and_eq_established_iff]

theorem art423_serving_enemy_elements_negated_iff (f : ServingEnemyAfterSurrenderFacts) :
    art423ServingEnemyElements.expected f = .negated ↔
      f.surrenders = .negated ∨ f.servesEnemyAfterSurrender = .negated := by
  unfold art423ServingEnemyElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art423_serving_enemy_elements_edges :
    art423ServingEnemyElements.expected ⟨.established, .established⟩ = .established ∧
    art423ServingEnemyElements.expected ⟨.negated, .established⟩ = .negated ∧
    art423ServingEnemyElements.expected ⟨.established, .negated⟩ = .negated ∧
    art423ServingEnemyElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art423ServingEnemyFixedTermBounds :
    LegalModel (SurrenderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 423 "2"
       "投降后为敌人效劳的，处十年以上有期徒刑、无期徒刑或者死刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本款“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第423条第二款“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第423条第二款有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art423_serving_enemy_fixed_term_bounds_iff (f : SurrenderFixedTermFacts) :
    art423ServingEnemyFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art423ServingEnemyFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art423_serving_enemy_fixed_term_bounds_negated_iff (f : SurrenderFixedTermFacts) :
    art423ServingEnemyFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art423ServingEnemyFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art423_serving_enemy_fixed_term_bounds_edges :
    art423ServingEnemyFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art423ServingEnemyFixedTermBounds.expected ⟨120⟩ = .established ∧
    art423ServingEnemyFixedTermBounds.expected ⟨180⟩ = .established ∧
    art423ServingEnemyFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art423Elements.reading.source.provision.article.base,
        art423Elements.reading.source.provision.paragraph),
      (art423PenaltyTiers.reading.source.provision.article.base,
        art423PenaltyTiers.reading.source.provision.paragraph),
      (art423BasicFixedTermBounds.reading.source.provision.article.base,
        art423BasicFixedTermBounds.reading.source.provision.paragraph),
      (art423AggravatedFixedTermBounds.reading.source.provision.article.base,
        art423AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art423ServingEnemyElements.reading.source.provision.article.base,
        art423ServingEnemyElements.reading.source.provision.paragraph),
      (art423ServingEnemyFixedTermBounds.reading.source.provision.article.base,
        art423ServingEnemyFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(423, "1"), (423, "1"), (423, "1"), (423, "1"), (423, "2"), (423, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art423BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art423AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art423ServingEnemyFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第一款基本档）。
example : art423PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [423] := rfl

end CnLaw.Semantics.CriminalSurrender
