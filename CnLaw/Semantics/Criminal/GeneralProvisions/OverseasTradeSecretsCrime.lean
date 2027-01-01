import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十九条之一：为境外窃取、刺探、收买、非法提供商业秘密罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十九条之一：

为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

本模块按「两档法定刑 → 有期徒刑幅度」核验第219条之一：
构成要件：为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密；
两档法定刑：情节未达严重 → 五年以下有期徒刑，并处或者单处罚金；情节严重 → 五年以上有期徒刑，并处罚金；两档互斥；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月；五年以上 = 60–180 个月，第45条十五年上限）。

本模块不认定立法缺陷。“境外的机构、组织、人员”“窃取、刺探、收买、非法提供”“商业秘密”“情节严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOverseasTradeSecrets

open CnLaw CnLaw.Organization

/-! ## 一、第219条之一：两档法定刑 -/

@[legal_model] structure OverseasTradeSecretsFacts where
  /-- 为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密。 -/
  actsForOverseasEntitiesOnTradeSecrets : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第219条之一两档法定刑：第一分量为“（情节未达严重的）处五年以下有期徒刑，并处或者单处罚金”基本档，
第二分量为“情节严重的，处五年以上有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art219_1PenaltyTiers :
    LegalModel (OverseasTradeSecretsFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 219 1) "1"
       "为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密 ∧ 情节未达严重的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第219条之一基本档与情节严重档的选择：“境外的机构、组织、人员”“窃取、刺探、收买、非法提供”“商业秘密”“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密，是否情节严重。"] },
   fun f =>
     (f.actsForOverseasEntitiesOnTradeSecrets.and f.seriousCircumstances.not,
      f.actsForOverseasEntitiesOnTradeSecrets.and f.seriousCircumstances)⟩

theorem art219_1_penalty_tiers_iff (f : OverseasTradeSecretsFacts) :
    ((art219_1PenaltyTiers.expected f).1 = .established ↔
      f.actsForOverseasEntitiesOnTradeSecrets = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art219_1PenaltyTiers.expected f).2 = .established ↔
      f.actsForOverseasEntitiesOnTradeSecrets = .established ∧ f.seriousCircumstances = .established) := by
  unfold art219_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art219_1_penalty_tiers_negated_iff (f : OverseasTradeSecretsFacts) :
    ((art219_1PenaltyTiers.expected f).1 = .negated ↔
      f.actsForOverseasEntitiesOnTradeSecrets = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art219_1PenaltyTiers.expected f).2 = .negated ↔
      f.actsForOverseasEntitiesOnTradeSecrets = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art219_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art219_1_penalty_tiers_exclusive (f : OverseasTradeSecretsFacts) :
    ¬ ((art219_1PenaltyTiers.expected f).1 = .established ∧
        (art219_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk a s => cases a <;> cases s <;> decide

theorem art219_1_penalty_tiers_edges :
    (art219_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art219_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art219_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art219_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art219_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art219_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art219_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第219条之一有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure OverseasTradeSecretsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art219_1BasicFixedTermBounds :
    LegalModel (OverseasTradeSecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 219 1) "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第219条之一基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第219条之一基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）。"
     scopeNote := "只核第219条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art219_1_basic_fixed_term_bounds_iff (f : OverseasTradeSecretsFixedTermFacts) :
    art219_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art219_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art219_1_basic_fixed_term_bounds_negated_iff (f : OverseasTradeSecretsFixedTermFacts) :
    art219_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art219_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art219_1_basic_fixed_term_bounds_edges :
    art219_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art219_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art219_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art219_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art219_1AggravatedFixedTermBounds :
    LegalModel (OverseasTradeSecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 219 1) "1"
       "处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故第219条之一加重档“五年以上有期徒刑”以十五年为上限（15 × 12 个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第219条之一加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条以上包括本数）。"
     scopeNote := "只核第219条之一加重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art219_1_aggravated_fixed_term_bounds_iff (f : OverseasTradeSecretsFixedTermFacts) :
    art219_1AggravatedFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art219_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art219_1_aggravated_fixed_term_bounds_negated_iff (f : OverseasTradeSecretsFixedTermFacts) :
    art219_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art219_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art219_1_aggravated_fixed_term_bounds_edges :
    art219_1AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art219_1AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art219_1AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art219_1AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art219_1PenaltyTiers.reading.source.provision.article,
        art219_1PenaltyTiers.reading.source.provision.paragraph),
      (art219_1BasicFixedTermBounds.reading.source.provision.article,
        art219_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art219_1AggravatedFixedTermBounds.reading.source.provision.article,
        art219_1AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 219 1 : ArticleId), "1"), ((.inserted 219 1 : ArticleId), "1"),
       ((.inserted 219 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art219_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art219_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalOverseasTradeSecrets
