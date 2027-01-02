import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百零八条：投敌叛变罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百零八条：

投敌叛变的，处三年以上十年以下有期徒刑；情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的，处十年以上有期徒刑或者无期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第108条：
构成要件为“投敌 ∧ 叛变”（将条文中并列的“投敌叛变”拆为投敌与叛变两项要件，留待外部认定）；
法定刑分基本档与加重档（加重情形为“情节严重或者带领武装部队人员、人民警察、民兵投敌叛变”，聚合条文明列的两种加重情形；两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以上十年以下 = 36 至 120 个月；十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。
无期徒刑不在本模型。

本模块不认定立法缺陷。“投敌”“叛变”“情节严重”“带领武装部队人员、人民警察、民兵投敌叛变”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDefectionToEnemy

open CnLaw CnLaw.Organization

/-! ## 一、第108条：投敌叛变罪的构成要件 -/

@[legal_model] structure DefectionToEnemyFacts where
  /-- 投敌。 -/
  defectsToEnemy : FactStatus
  /-- 叛变。 -/
  betrays : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108Elements :
    LegalModel (DefectionToEnemyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 108 "1"
       "投敌叛变的，处三年以上十年以下有期徒刑；情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "投敌 ∧ 叛变的，第108条投敌叛变罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第108条的构成要件（“投敌叛变”拆为投敌与叛变两项要件）：“投敌”“叛变”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否投敌，是否叛变。"] },
   fun f => f.defectsToEnemy.and f.betrays⟩

theorem art108_elements_iff (f : DefectionToEnemyFacts) :
    art108Elements.expected f = .established ↔
      f.defectsToEnemy = .established ∧ f.betrays = .established := by
  unfold art108Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art108_elements_negated_iff (f : DefectionToEnemyFacts) :
    art108Elements.expected f = .negated ↔
      f.defectsToEnemy = .negated ∨ f.betrays = .negated := by
  unfold art108Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art108_elements_edges :
    art108Elements.expected ⟨.established, .established⟩ = .established ∧
    art108Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art108Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art108Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第108条两档法定刑：基本档与加重档 -/

@[legal_model] structure DefectionToEnemyPenaltyFacts where
  /-- 第108条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重或者带领武装部队人员、人民警察、民兵投敌叛变（聚合条文明列的两种加重情形）。 -/
  seriousCircumstancesOrLeadsPersonnel : FactStatus
  deriving DecidableEq, Repr

/-- 第108条两档法定刑分量：第一分量为“三年以上十年以下有期徒刑”基本档，
第二分量为“情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的，处十年以上有期徒刑或者无期徒刑”加重档。 -/
@[legal_model] def art108PenaltyTiers :
    LegalModel (DefectionToEnemyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 108 "1"
       "情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的，处十年以上有期徒刑或者无期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 108 "1"
         "处三年以上十年以下有期徒刑",
         .relatedProvision,
         "第108条前半句规定基本档三年以上十年以下有期徒刑；后半句规定情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属于情节严重或者带领武装部队人员、人民警察、民兵投敌叛变的，处三年以上十年以下有期徒刑；属于上述加重情形的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第108条基本档与加重档的选择；“情节严重”“带领武装部队人员、人民警察、民兵投敌叛变”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     externalFacts := ["第108条构成要件是否成立，是否情节严重或者带领武装部队人员、人民警察、民兵投敌叛变。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstancesOrLeadsPersonnel.not,
      f.elementsEstablished.and f.seriousCircumstancesOrLeadsPersonnel)⟩

theorem art108_penalty_tiers_iff (f : DefectionToEnemyPenaltyFacts) :
    ((art108PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstancesOrLeadsPersonnel = .negated) ∧
    ((art108PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstancesOrLeadsPersonnel = .established) := by
  unfold art108PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art108_penalty_tiers_negated_iff (f : DefectionToEnemyPenaltyFacts) :
    ((art108PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.seriousCircumstancesOrLeadsPersonnel = .established) ∧
    ((art108PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.seriousCircumstancesOrLeadsPersonnel = .negated) := by
  unfold art108PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art108_penalty_tiers_exclusive (f : DefectionToEnemyPenaltyFacts) :
    ¬ ((art108PenaltyTiers.expected f).1 = .established ∧
        (art108PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art108_penalty_tiers_edges :
    (art108PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art108PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art108PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art108PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art108PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art108PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art108PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art108PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第108条有期徒刑幅度：基本档 36–120 月、加重档 120–180 月（第45条、第99条） -/

@[legal_model] structure DefectionToEnemyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art108BasicFixedTermBounds :
    LegalModel (DefectionToEnemyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 108 "1"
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
     conclusion := "第108条基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第108条基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art108_basic_fixed_term_bounds_iff (f : DefectionToEnemyFixedTermFacts) :
    art108BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art108BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art108_basic_fixed_term_bounds_negated_iff (f : DefectionToEnemyFixedTermFacts) :
    art108BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art108BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art108_basic_fixed_term_bounds_edges :
    art108BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art108BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art108BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art108BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art108AggravatedFixedTermBounds :
    LegalModel (DefectionToEnemyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 108 "1"
       "处十年以上有期徒刑或者无期徒刑"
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
     conclusion := "第108条加重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第108条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art108_aggravated_fixed_term_bounds_iff (f : DefectionToEnemyFixedTermFacts) :
    art108AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art108AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art108_aggravated_fixed_term_bounds_negated_iff (f : DefectionToEnemyFixedTermFacts) :
    art108AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art108AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art108_aggravated_fixed_term_bounds_edges :
    art108AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art108AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art108AggravatedFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art108AggravatedFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art108Elements.reading.source.provision.article.base,
        art108Elements.reading.source.provision.paragraph),
      (art108PenaltyTiers.reading.source.provision.article.base,
        art108PenaltyTiers.reading.source.provision.paragraph),
      (art108BasicFixedTermBounds.reading.source.provision.article.base,
        art108BasicFixedTermBounds.reading.source.provision.paragraph),
      (art108AggravatedFixedTermBounds.reading.source.provision.article.base,
        art108AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(108, "1"), (108, "1"), (108, "1"), (108, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art108BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art108AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art108PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [108] := rfl

end CnLaw.Semantics.CriminalDefectionToEnemy
