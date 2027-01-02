import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十六条之一：非法植入基因编辑、克隆胚胎罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百三十六条之一：

将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内，情节严重的，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第336条之一：
构成要件：将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内 ∧ 情节严重；
两档法定刑：情节严重（未达特别严重）→ 三年以下有期徒刑或者拘役，并处罚金；情节特别严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）；拘役不在本模型。

本模块不认定立法缺陷。“基因编辑、克隆的人类胚胎”“植入人体或者动物体内”“动物胚胎植入人体内”“情节严重”“情节特别严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalGeneEditedEmbryos

open CnLaw CnLaw.Organization

/-! ## 一、第336条之一：构成要件 -/

@[legal_model] structure GeneEditedEmbryosFacts where
  /-- 将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内。 -/
  implantsGeneEditedOrClonedEmbryo : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art336_1Elements :
    LegalModel (GeneEditedEmbryosFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 336 1) "1"
       "将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内，情节严重的，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内 ∧ 情节严重的，第336条之一非法植入基因编辑、克隆胚胎罪构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第336条之一的构成要件：“基因编辑、克隆的人类胚胎”“植入人体或者动物体内”“动物胚胎植入人体内”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否将基因编辑、克隆的人类胚胎植入人体或者动物体内，或者将基因编辑、克隆的动物胚胎植入人体内，是否情节严重。"] },
   fun f =>
     f.implantsGeneEditedOrClonedEmbryo.and f.seriousCircumstances⟩

theorem art336_1_elements_iff (f : GeneEditedEmbryosFacts) :
    art336_1Elements.expected f = .established ↔
      f.implantsGeneEditedOrClonedEmbryo = .established ∧
        f.seriousCircumstances = .established := by
  unfold art336_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art336_1_elements_negated_iff (f : GeneEditedEmbryosFacts) :
    art336_1Elements.expected f = .negated ↔
      f.implantsGeneEditedOrClonedEmbryo = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art336_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art336_1_elements_edges :
    art336_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art336_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art336_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art336_1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第336条之一：两档法定刑 -/

@[legal_model] structure GeneEditedPenaltyFacts where
  /-- 第336条之一的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第336条之一两档法定刑：第一分量为“情节严重（未达特别严重）的，处三年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“情节特别严重的，处三年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art336_1PenaltyTiers :
    LegalModel (GeneEditedPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 336 1) "1"
       "情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 336 1) "1"
         "处三年以下有期徒刑或者拘役，并处罚金",
         .relatedProvision,
         "第336条之一前半句规定基本档：情节严重的，处三年以下有期徒刑或者拘役，并处罚金；后半句规定情节特别严重的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 情节未达特别严重的，处三年以下有期徒刑或者拘役，并处罚金；构成要件成立 ∧ 情节特别严重的，处三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第336条之一基本档与情节特别严重档的选择：“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“情节特别严重”按第336条之一两档法定刑文义视为与“情节严重”互斥的独立档次。"]
     externalFacts := ["构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art336_1_penalty_tiers_iff (f : GeneEditedPenaltyFacts) :
    ((art336_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art336_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art336_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art336_1_penalty_tiers_negated_iff (f : GeneEditedPenaltyFacts) :
    ((art336_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art336_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art336_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art336_1_penalty_tiers_exclusive (f : GeneEditedPenaltyFacts) :
    ¬ ((art336_1PenaltyTiers.expected f).1 = .established ∧
        (art336_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art336_1_penalty_tiers_edges :
    (art336_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art336_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art336_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art336_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art336_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art336_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art336_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第336条之一有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure GeneEditedFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art336_1BasicFixedTermBounds :
    LegalModel (GeneEditedFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 336 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第336条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第336条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第336条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art336_1_basic_fixed_term_bounds_iff (f : GeneEditedFixedTermFacts) :
    art336_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art336_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art336_1_basic_fixed_term_bounds_negated_iff (f : GeneEditedFixedTermFacts) :
    art336_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art336_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art336_1_basic_fixed_term_bounds_edges :
    art336_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art336_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art336_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art336_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art336_1AggravatedFixedTermBounds :
    LegalModel (GeneEditedFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 336 1) "1"
       "处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第336条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第336条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art336_1_aggravated_fixed_term_bounds_iff (f : GeneEditedFixedTermFacts) :
    art336_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art336_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art336_1_aggravated_fixed_term_bounds_negated_iff (f : GeneEditedFixedTermFacts) :
    art336_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art336_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art336_1_aggravated_fixed_term_bounds_edges :
    art336_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art336_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art336_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art336_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art336_1Elements.reading.source.provision.article,
        art336_1Elements.reading.source.provision.paragraph),
      (art336_1PenaltyTiers.reading.source.provision.article,
        art336_1PenaltyTiers.reading.source.provision.paragraph),
      (art336_1BasicFixedTermBounds.reading.source.provision.article,
        art336_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art336_1AggravatedFixedTermBounds.reading.source.provision.article,
        art336_1AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 336 1 : ArticleId), "1"), ((.inserted 336 1 : ArticleId), "1"),
       ((.inserted 336 1 : ArticleId), "1"), ((.inserted 336 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art336_1PenaltyTiers.supporting.map
    (fun s => s.provision.article) = [(.inserted 336 1 : ArticleId)] := rfl
example : art336_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art336_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalGeneEditedEmbryos
