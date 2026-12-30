import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十七条：暴力干涉婚姻自由罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
以暴力干涉他人婚姻自由的，处二年以下有期徒刑或者拘役。
犯前款罪，致使被害人死亡的，处二年以上七年以下有期徒刑。
第一款罪，告诉的才处理。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 告诉才处理」核验第257条：
第1款构成要件为“以暴力 ∧ 干涉他人婚姻自由”；
两档法定刑为二年以下（基本档）与二年以上七年以下（致使被害人死亡的结果加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–24 / 24–84）；
第3款“第一款罪，告诉的才处理”以不属第2款结果加重（致使被害人死亡）情形为成立条件。

本模块不认定立法缺陷。“以暴力”“干涉他人婚姻自由”“致使被害人死亡”的认定、告诉的主体与程序（含第98条）、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalViolentInterferenceMarriage

open CnLaw CnLaw.Organization

/-! ## 一、第257条第1款：暴力干涉婚姻自由罪的构成要件 -/

@[legal_model] structure ViolentInterferenceMarriageFacts where
  /-- 以暴力。 -/
  usesViolence : FactStatus
  /-- 干涉他人婚姻自由。 -/
  interferesWithMarriageFreedom : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art257ViolentInterferenceElements :
    LegalModel (ViolentInterferenceMarriageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "1"
       "以暴力干涉他人婚姻自由的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "以暴力干涉他人婚姻自由的，第257条第1款暴力干涉婚姻自由罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第257条第1款的构成要件：以暴力 ∧ 干涉他人婚姻自由；“以暴力”“干涉他人婚姻自由”的认定由外部事实或有权解释核定；两档法定刑与告诉才处理另由本模块相应模型核定。"
     externalFacts := ["是否以暴力，是否干涉他人婚姻自由。"] },
   fun f => f.usesViolence.and f.interferesWithMarriageFreedom⟩

theorem art257_violent_interference_elements_iff (f : ViolentInterferenceMarriageFacts) :
    art257ViolentInterferenceElements.expected f = .established ↔
      f.usesViolence = .established ∧ f.interferesWithMarriageFreedom = .established := by
  unfold art257ViolentInterferenceElements
  simp only [FactStatus.and_eq_established_iff]

theorem art257_violent_interference_elements_negated_iff (f : ViolentInterferenceMarriageFacts) :
    art257ViolentInterferenceElements.expected f = .negated ↔
      f.usesViolence = .negated ∨ f.interferesWithMarriageFreedom = .negated := by
  unfold art257ViolentInterferenceElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art257_violent_interference_elements_edges :
    art257ViolentInterferenceElements.expected ⟨.established, .established⟩ = .established ∧
    art257ViolentInterferenceElements.expected ⟨.negated, .established⟩ = .negated ∧
    art257ViolentInterferenceElements.expected ⟨.established, .negated⟩ = .negated ∧
    art257ViolentInterferenceElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第257条两档法定刑：基本档与致使被害人死亡的结果加重档 -/

@[legal_model] structure ViolentInterferenceMarriagePenaltyFacts where
  /-- 第257条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 犯前款罪，致使被害人死亡。 -/
  causesVictimDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第257条两档法定刑分量：第一分量为“二年以下有期徒刑或者拘役”基本档，
第二分量为“犯前款罪，致使被害人死亡的，处二年以上七年以下有期徒刑”结果加重档。 -/
@[legal_model] def art257PenaltyTiers :
    LegalModel (ViolentInterferenceMarriagePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "2"
       "犯前款罪，致使被害人死亡的，处二年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "1"
         "以暴力干涉他人婚姻自由的，处二年以下有期徒刑或者拘役。",
         .relatedProvision,
         "第257条第1款规定基本档二年以下有期徒刑或者拘役；第2款规定犯前款罪致使被害人死亡的，处二年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使被害人死亡的，处二年以下有期徒刑或者拘役；构成要件成立且致使被害人死亡的，处二年以上七年以下有期徒刑。"
     scopeNote := "只核第257条的两档法定刑选择；“致使被害人死亡”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["暴力干涉婚姻自由罪的构成要件是否成立，是否致使被害人死亡。"] },
   fun f =>
     (f.elementsEstablished.and f.causesVictimDeath.not,
      f.elementsEstablished.and f.causesVictimDeath)⟩

theorem art257_penalty_tiers_iff (f : ViolentInterferenceMarriagePenaltyFacts) :
    ((art257PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesVictimDeath = .negated) ∧
    ((art257PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesVictimDeath = .established) := by
  unfold art257PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art257_penalty_tiers_negated_iff (f : ViolentInterferenceMarriagePenaltyFacts) :
    ((art257PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesVictimDeath = .established) ∧
    ((art257PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesVictimDeath = .negated) := by
  unfold art257PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art257_penalty_tiers_exclusive (f : ViolentInterferenceMarriagePenaltyFacts) :
    ¬ ((art257PenaltyTiers.expected f).1 = .established ∧
        (art257PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art257_penalty_tiers_edges :
    (art257PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art257PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art257PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art257PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art257PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art257PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art257PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art257PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第257条有期徒刑幅度：基本档 6–24 月、加重档 24–84 月（第45条、第99条） -/

@[legal_model] structure ViolentInterferenceMarriageFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art257BasicFixedTermBounds :
    LegalModel (ViolentInterferenceMarriageFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第257条基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第257条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art257_basic_fixed_term_bounds_iff (f : ViolentInterferenceMarriageFixedTermFacts) :
    art257BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art257BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art257_basic_fixed_term_bounds_negated_iff (f : ViolentInterferenceMarriageFixedTermFacts) :
    art257BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art257BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art257_basic_fixed_term_bounds_edges :
    art257BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art257BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art257BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art257BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art257AggravatedFixedTermBounds :
    LegalModel (ViolentInterferenceMarriageFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "2"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二年以上七年以下为闭区间 24 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第257条第2款结果加重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第257条第2款结果加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art257_aggravated_fixed_term_bounds_iff (f : ViolentInterferenceMarriageFixedTermFacts) :
    art257AggravatedFixedTermBounds.expected f = .established ↔
      24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art257AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art257_aggravated_fixed_term_bounds_negated_iff
    (f : ViolentInterferenceMarriageFixedTermFacts) :
    art257AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 24 ∨ 84 < f.sentencedMonths := by
  unfold art257AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art257_aggravated_fixed_term_bounds_edges :
    art257AggravatedFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art257AggravatedFixedTermBounds.expected ⟨24⟩ = .established ∧
    art257AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art257AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第257条第3款：第一款罪，告诉的才处理 -/

@[legal_model] structure ViolentInterferenceMarriageComplaintFacts where
  /-- 属于第2款“致使被害人死亡”的结果加重情形。 -/
  paragraphTwoConsequence : FactStatus
  deriving DecidableEq, Repr

/-- “告诉才处理”是否成立：第3款规定第一款罪告诉的才处理；不属第2款结果加重情形（即属第一款罪）时成立。 -/
@[legal_model] def art257ComplaintRequired :
    LegalModel (ViolentInterferenceMarriageComplaintFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 257 "3"
       "第一款罪，告诉的才处理。"
     methods := [.literal, .systematic]
     conclusion := "第257条第3款规定第一款罪告诉的才处理：不属于第2款致使被害人死亡的结果加重情形时，告诉才处理成立；属于第2款之罪时不适用告诉才处理。"
     scopeNote := "只核第257条第3款“第一款罪，告诉的才处理”：以是否属于第2款致使被害人死亡的结果加重情形为排除项；该款仅适用于第1款之罪；告诉的主体与程序（含第98条）由外部规范核定。"
     externalFacts := ["是否属于第2款致使被害人死亡的结果加重情形。"] },
   fun f => f.paragraphTwoConsequence.not⟩

theorem art257_complaint_required_iff (f : ViolentInterferenceMarriageComplaintFacts) :
    art257ComplaintRequired.expected f = .established ↔
      f.paragraphTwoConsequence = .negated := by
  unfold art257ComplaintRequired
  simp only [FactStatus.not_eq_established_iff]

theorem art257_complaint_required_negated_iff (f : ViolentInterferenceMarriageComplaintFacts) :
    art257ComplaintRequired.expected f = .negated ↔
      f.paragraphTwoConsequence = .established := by
  unfold art257ComplaintRequired
  simp only [FactStatus.not_eq_negated_iff]

theorem art257_complaint_required_edges :
    art257ComplaintRequired.expected ⟨.negated⟩ = .established ∧
    art257ComplaintRequired.expected ⟨.established⟩ = .negated ∧
    art257ComplaintRequired.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art257ViolentInterferenceElements.reading.source.provision.article.base,
        art257ViolentInterferenceElements.reading.source.provision.paragraph),
      (art257PenaltyTiers.reading.source.provision.article.base,
        art257PenaltyTiers.reading.source.provision.paragraph),
      (art257BasicFixedTermBounds.reading.source.provision.article.base,
        art257BasicFixedTermBounds.reading.source.provision.paragraph),
      (art257AggravatedFixedTermBounds.reading.source.provision.article.base,
        art257AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art257ComplaintRequired.reading.source.provision.article.base,
        art257ComplaintRequired.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(257, "1"), (257, "2"), (257, "1"), (257, "2"), (257, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条，及第257条第1款作为两档量刑的辅助法源），防止辅助法源条文错位。
example :
    [art257BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art257AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art257PenaltyTiers.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [257]] := rfl

end CnLaw.Semantics.CriminalViolentInterferenceMarriage
