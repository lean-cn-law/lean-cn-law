import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十八条：违抗命令、临阵畏缩、作战消极罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十八条：

指挥人员违抗命令，临阵畏缩，作战消极，造成严重后果的，处五年以下有期徒刑；致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第428条：
构成要件为“指挥人员违抗命令 ∧ 临阵畏缩，作战消极 ∧ 造成严重后果”；
法定刑分基本档与加重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
本条基本档仅设“五年以下有期徒刑”（无拘役）。

本模块不认定立法缺陷。“指挥人员”“违抗命令”“临阵畏缩”“作战消极”“严重后果”“重大损失”“其他特别严重情节”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommanderDisobedienceCowardice

open CnLaw CnLaw.Organization

/-! ## 一、第428条：违抗命令、临阵畏缩、作战消极罪的构成要件 -/

@[legal_model] structure CommanderDisobedienceCowardiceFacts where
  /-- 指挥人员违抗命令。 -/
  commanderDisobeysOrders : FactStatus
  /-- 临阵畏缩，作战消极。 -/
  shrinksFromBattleAndIsPassiveInOperations : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art428Elements :
    LegalModel (CommanderDisobedienceCowardiceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 428 "1"
       "指挥人员违抗命令，临阵畏缩，作战消极，造成严重后果的，处五年以下有期徒刑；致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "指挥人员违抗命令 ∧ 临阵畏缩，作战消极 ∧ 造成严重后果的，第428条违抗命令、临阵畏缩、作战消极罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第428条的构成要件：“指挥人员”“违抗命令”“临阵畏缩”“作战消极”“严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否指挥人员违抗命令，是否临阵畏缩、作战消极，是否造成严重后果。"] },
   fun f =>
     (f.commanderDisobeysOrders.and f.shrinksFromBattleAndIsPassiveInOperations).and
       f.causesSeriousConsequences⟩

theorem art428_elements_iff (f : CommanderDisobedienceCowardiceFacts) :
    art428Elements.expected f = .established ↔
      (f.commanderDisobeysOrders = .established ∧
        f.shrinksFromBattleAndIsPassiveInOperations = .established ∧
          f.causesSeriousConsequences = .established) := by
  unfold art428Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art428_elements_negated_iff (f : CommanderDisobedienceCowardiceFacts) :
    art428Elements.expected f = .negated ↔
      (f.commanderDisobeysOrders = .negated ∨
        f.shrinksFromBattleAndIsPassiveInOperations = .negated ∨
          f.causesSeriousConsequences = .negated) := by
  unfold art428Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art428_elements_edges :
    art428Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art428Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art428Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art428Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art428Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art428Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第428条两档法定刑：基本档与加重档 -/

@[legal_model] structure CommanderDisobedienceCowardicePenaltyFacts where
  /-- 第428条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使战斗、战役遭受重大损失或者有其他特别严重情节。 -/
  causesMajorLossOrHasOtherEspeciallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第428条两档法定刑分量：第一分量为“五年以下有期徒刑”基本档，
第二分量为“致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art428PenaltyTiers :
    LegalModel (CommanderDisobedienceCowardicePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 428 "1"
       "致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 428 "1"
         "处五年以下有期徒刑",
         .relatedProvision,
         "第428条前半句规定基本档五年以下有期徒刑；后半句规定致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属加重情形的，处五年以下有期徒刑；构成要件成立且致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑。"
     scopeNote := "只核第428条的基本档与加重档选择；“重大损失”“其他特别严重情节”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第428条构成要件是否成立，是否致使战斗、战役遭受重大损失或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
       f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances.not,
      f.elementsEstablished.and
       f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances)⟩

theorem art428_penalty_tiers_iff (f : CommanderDisobedienceCowardicePenaltyFacts) :
    ((art428PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances = .negated) ∧
    ((art428PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances = .established) := by
  unfold art428PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art428_penalty_tiers_negated_iff (f : CommanderDisobedienceCowardicePenaltyFacts) :
    ((art428PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances = .established) ∧
    ((art428PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesMajorLossOrHasOtherEspeciallySeriousCircumstances = .negated) := by
  unfold art428PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art428_penalty_tiers_exclusive (f : CommanderDisobedienceCowardicePenaltyFacts) :
    ¬ ((art428PenaltyTiers.expected f).1 = .established ∧
        (art428PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art428_penalty_tiers_edges :
    (art428PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art428PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art428PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art428PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art428PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art428PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art428PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art428PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第428条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure CommanderDisobedienceCowardiceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art428BasicFixedTermBounds :
    LegalModel (CommanderDisobedienceCowardiceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 428 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第428条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第428条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；本条基本档未设拘役。"
     scopeNote := "只核第428条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条基本档仅设“五年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art428_basic_fixed_term_bounds_iff (f : CommanderDisobedienceCowardiceFixedTermFacts) :
    art428BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art428BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art428_basic_fixed_term_bounds_negated_iff (f : CommanderDisobedienceCowardiceFixedTermFacts) :
    art428BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art428BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art428_basic_fixed_term_bounds_edges :
    art428BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art428BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art428BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art428BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art428AggravatedFixedTermBounds :
    LegalModel (CommanderDisobedienceCowardiceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 428 "1"
       "致使战斗、战役遭受重大损失或者有其他特别严重情节的，处五年以上有期徒刑"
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
     conclusion := "第428条加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第428条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art428_aggravated_fixed_term_bounds_iff (f : CommanderDisobedienceCowardiceFixedTermFacts) :
    art428AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art428AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art428_aggravated_fixed_term_bounds_negated_iff
    (f : CommanderDisobedienceCowardiceFixedTermFacts) :
    art428AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art428AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art428_aggravated_fixed_term_bounds_edges :
    art428AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art428AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art428AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art428AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art428Elements.reading.source.provision.article.base,
        art428Elements.reading.source.provision.paragraph),
      (art428PenaltyTiers.reading.source.provision.article.base,
        art428PenaltyTiers.reading.source.provision.paragraph),
      (art428BasicFixedTermBounds.reading.source.provision.article.base,
        art428BasicFixedTermBounds.reading.source.provision.paragraph),
      (art428AggravatedFixedTermBounds.reading.source.provision.article.base,
        art428AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(428, "1"), (428, "1"), (428, "1"), (428, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art428BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art428AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art428PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [428] := rfl

end CnLaw.Semantics.CriminalCommanderDisobedienceCowardice
