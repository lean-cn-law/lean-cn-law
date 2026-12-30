import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十六条：武器装备肇事罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十六条：

违反武器装备使用规定，情节严重，因而发生责任事故，致人重伤、死亡或者造成其他严重后果的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第436条：
构成要件为“违反武器装备使用规定 ∧ 情节严重 ∧ 因而发生责任事故 ∧ （致人重伤、死亡 ∨ 造成其他严重后果）”；
法定刑分基本档与后果特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“武器装备使用规定”“情节严重”“责任事故”“重伤、死亡”“其他严重后果”“后果特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWeaponsEquipmentAccident

open CnLaw CnLaw.Organization

/-! ## 一、第436条：武器装备肇事罪的构成要件 -/

@[legal_model] structure WeaponsEquipmentAccidentFacts where
  /-- 违反武器装备使用规定。 -/
  violatesWeaponsEquipmentUsageRegulations : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 因而发生责任事故。 -/
  causesLiabilityAccident : FactStatus
  /-- 致人重伤、死亡。 -/
  causesSeriousInjuryOrDeath : FactStatus
  /-- 造成其他严重后果。 -/
  causesOtherSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art436Elements :
    LegalModel (WeaponsEquipmentAccidentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 436 "1"
       "违反武器装备使用规定，情节严重，因而发生责任事故，致人重伤、死亡或者造成其他严重后果的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "违反武器装备使用规定 ∧ 情节严重 ∧ 因而发生责任事故 ∧ （致人重伤、死亡 ∨ 造成其他严重后果）的，第436条武器装备肇事罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第436条的构成要件：“武器装备使用规定”“情节严重”“责任事故”“重伤、死亡”“其他严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反武器装备使用规定，是否情节严重，是否因而发生责任事故，是否致人重伤、死亡或者造成其他严重后果。"] },
   fun f =>
     (((f.violatesWeaponsEquipmentUsageRegulations.and f.seriousCircumstances).and
       f.causesLiabilityAccident).and
       (f.causesSeriousInjuryOrDeath.or f.causesOtherSeriousConsequences))⟩

theorem art436_elements_iff (f : WeaponsEquipmentAccidentFacts) :
    art436Elements.expected f = .established ↔
      (f.violatesWeaponsEquipmentUsageRegulations = .established ∧
        f.seriousCircumstances = .established ∧
        f.causesLiabilityAccident = .established ∧
        (f.causesSeriousInjuryOrDeath = .established ∨
          f.causesOtherSeriousConsequences = .established)) := by
  unfold art436Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art436_elements_negated_iff (f : WeaponsEquipmentAccidentFacts) :
    art436Elements.expected f = .negated ↔
      (f.violatesWeaponsEquipmentUsageRegulations = .negated ∨
        f.seriousCircumstances = .negated ∨
        f.causesLiabilityAccident = .negated ∨
        (f.causesSeriousInjuryOrDeath = .negated ∧
          f.causesOtherSeriousConsequences = .negated)) := by
  unfold art436Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art436_elements_edges :
    art436Elements.expected
        ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    art436Elements.expected
        ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    art436Elements.expected
        ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    art436Elements.expected
        ⟨.negated, .established, .established, .established, .negated⟩ = .negated ∧
    art436Elements.expected
        ⟨.established, .negated, .established, .established, .negated⟩ = .negated ∧
    art436Elements.expected
        ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art436Elements.expected
        ⟨.undetermined, .established, .established, .established, .negated⟩ = .undetermined ∧
    art436Elements.expected
        ⟨.established, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art436Elements.expected
        ⟨.established, .established, .established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第436条两档法定刑：基本档与后果特别严重档 -/

@[legal_model] structure WeaponsEquipmentAccidentPenaltyFacts where
  /-- 第436条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 后果特别严重。 -/
  causesEspeciallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第436条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“后果特别严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art436PenaltyTiers :
    LegalModel (WeaponsEquipmentAccidentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 436 "1"
       "后果特别严重的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 436 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第436条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定后果特别严重的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且后果未达特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且后果特别严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第436条的基本档与后果特别严重档选择；“后果特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第436条构成要件是否成立，是否后果特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallySeriousConsequences.not,
      f.elementsEstablished.and f.causesEspeciallySeriousConsequences)⟩

theorem art436_penalty_tiers_iff (f : WeaponsEquipmentAccidentPenaltyFacts) :
    ((art436PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallySeriousConsequences = .negated) ∧
    ((art436PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallySeriousConsequences = .established) := by
  unfold art436PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art436_penalty_tiers_negated_iff (f : WeaponsEquipmentAccidentPenaltyFacts) :
    ((art436PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallySeriousConsequences = .established) ∧
    ((art436PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallySeriousConsequences = .negated) := by
  unfold art436PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art436_penalty_tiers_exclusive (f : WeaponsEquipmentAccidentPenaltyFacts) :
    ¬ ((art436PenaltyTiers.expected f).1 = .established ∧
        (art436PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art436_penalty_tiers_edges :
    (art436PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art436PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art436PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art436PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art436PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art436PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art436PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art436PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第436条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure WeaponsEquipmentAccidentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art436BasicFixedTermBounds :
    LegalModel (WeaponsEquipmentAccidentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 436 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第436条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第436条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第436条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art436_basic_fixed_term_bounds_iff (f : WeaponsEquipmentAccidentFixedTermFacts) :
    art436BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art436BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art436_basic_fixed_term_bounds_negated_iff (f : WeaponsEquipmentAccidentFixedTermFacts) :
    art436BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art436BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art436_basic_fixed_term_bounds_edges :
    art436BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art436BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art436BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art436BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art436AggravatedFixedTermBounds :
    LegalModel (WeaponsEquipmentAccidentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 436 "1"
       "后果特别严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第436条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第436条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art436_aggravated_fixed_term_bounds_iff (f : WeaponsEquipmentAccidentFixedTermFacts) :
    art436AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art436AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art436_aggravated_fixed_term_bounds_negated_iff
    (f : WeaponsEquipmentAccidentFixedTermFacts) :
    art436AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art436AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art436_aggravated_fixed_term_bounds_edges :
    art436AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art436AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art436AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art436AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art436Elements.reading.source.provision.article.base,
        art436Elements.reading.source.provision.paragraph),
      (art436PenaltyTiers.reading.source.provision.article.base,
        art436PenaltyTiers.reading.source.provision.paragraph),
      (art436BasicFixedTermBounds.reading.source.provision.article.base,
        art436BasicFixedTermBounds.reading.source.provision.paragraph),
      (art436AggravatedFixedTermBounds.reading.source.provision.article.base,
        art436AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(436, "1"), (436, "1"), (436, "1"), (436, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art436BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art436AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art436PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [436] := rfl

end CnLaw.Semantics.CriminalWeaponsEquipmentAccident
