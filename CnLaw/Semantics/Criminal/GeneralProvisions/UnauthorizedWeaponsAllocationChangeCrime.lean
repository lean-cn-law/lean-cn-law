import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十七条：擅自改变武器装备编配用途罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十七条：

违反武器装备管理规定，擅自改变武器装备的编配用途，造成严重后果的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第437条：
构成要件为“违反武器装备管理规定 ∧ 擅自改变武器装备的编配用途 ∧ 造成严重后果”；
法定刑分基本档与后果特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“武器装备管理规定”“擅自改变武器装备的编配用途”“严重后果”“特别严重后果”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnauthorizedWeaponsAllocationChange

open CnLaw CnLaw.Organization

/-! ## 一、第437条：擅自改变武器装备编配用途罪的构成要件 -/

@[legal_model] structure UnauthorizedWeaponsAllocationChangeFacts where
  /-- 违反武器装备管理规定。 -/
  violatesWeaponsEquipmentManagementRegulations : FactStatus
  /-- 擅自改变武器装备的编配用途。 -/
  unauthorizedlyAltersAllocationUse : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art437Elements :
    LegalModel (UnauthorizedWeaponsAllocationChangeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 437 "1"
       "违反武器装备管理规定，擅自改变武器装备的编配用途，造成严重后果的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "违反武器装备管理规定 ∧ 擅自改变武器装备的编配用途 ∧ 造成严重后果的，第437条擅自改变武器装备编配用途罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第437条的构成要件：“武器装备管理规定”“擅自改变武器装备的编配用途”“严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反武器装备管理规定，是否擅自改变武器装备的编配用途，是否造成严重后果。"] },
   fun f =>
     (f.violatesWeaponsEquipmentManagementRegulations.and
       f.unauthorizedlyAltersAllocationUse).and f.causesSeriousConsequences⟩

theorem art437_elements_iff (f : UnauthorizedWeaponsAllocationChangeFacts) :
    art437Elements.expected f = .established ↔
      (f.violatesWeaponsEquipmentManagementRegulations = .established ∧
        f.unauthorizedlyAltersAllocationUse = .established ∧
          f.causesSeriousConsequences = .established) := by
  unfold art437Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art437_elements_negated_iff (f : UnauthorizedWeaponsAllocationChangeFacts) :
    art437Elements.expected f = .negated ↔
      (f.violatesWeaponsEquipmentManagementRegulations = .negated ∨
        f.unauthorizedlyAltersAllocationUse = .negated ∨
          f.causesSeriousConsequences = .negated) := by
  unfold art437Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art437_elements_edges :
    art437Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art437Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art437Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art437Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art437Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art437Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第437条两档法定刑：基本档与后果特别严重档 -/

@[legal_model] structure UnauthorizedWeaponsAllocationChangePenaltyFacts where
  /-- 第437条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成特别严重后果。 -/
  causesEspeciallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第437条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“造成特别严重后果的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art437PenaltyTiers :
    LegalModel (UnauthorizedWeaponsAllocationChangePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 437 "1"
       "造成特别严重后果的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 437 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第437条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定造成特别严重后果的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且后果未达特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且造成特别严重后果的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第437条的基本档与后果特别严重档选择；“特别严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第437条构成要件是否成立，是否造成特别严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallySeriousConsequences.not,
      f.elementsEstablished.and f.causesEspeciallySeriousConsequences)⟩

theorem art437_penalty_tiers_iff (f : UnauthorizedWeaponsAllocationChangePenaltyFacts) :
    ((art437PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallySeriousConsequences = .negated) ∧
    ((art437PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesEspeciallySeriousConsequences = .established) := by
  unfold art437PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art437_penalty_tiers_negated_iff (f : UnauthorizedWeaponsAllocationChangePenaltyFacts) :
    ((art437PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallySeriousConsequences = .established) ∧
    ((art437PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallySeriousConsequences = .negated) := by
  unfold art437PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art437_penalty_tiers_exclusive (f : UnauthorizedWeaponsAllocationChangePenaltyFacts) :
    ¬ ((art437PenaltyTiers.expected f).1 = .established ∧
        (art437PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art437_penalty_tiers_edges :
    (art437PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art437PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art437PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art437PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art437PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art437PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art437PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art437PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第437条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure UnauthorizedWeaponsAllocationChangeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art437BasicFixedTermBounds :
    LegalModel (UnauthorizedWeaponsAllocationChangeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 437 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第437条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第437条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第437条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art437_basic_fixed_term_bounds_iff (f : UnauthorizedWeaponsAllocationChangeFixedTermFacts) :
    art437BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art437BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art437_basic_fixed_term_bounds_negated_iff
    (f : UnauthorizedWeaponsAllocationChangeFixedTermFacts) :
    art437BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art437BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art437_basic_fixed_term_bounds_edges :
    art437BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art437BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art437BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art437BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art437AggravatedFixedTermBounds :
    LegalModel (UnauthorizedWeaponsAllocationChangeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 437 "1"
       "造成特别严重后果的，处三年以上七年以下有期徒刑"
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
     conclusion := "第437条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第437条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art437_aggravated_fixed_term_bounds_iff
    (f : UnauthorizedWeaponsAllocationChangeFixedTermFacts) :
    art437AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art437AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art437_aggravated_fixed_term_bounds_negated_iff
    (f : UnauthorizedWeaponsAllocationChangeFixedTermFacts) :
    art437AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art437AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art437_aggravated_fixed_term_bounds_edges :
    art437AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art437AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art437AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art437AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art437Elements.reading.source.provision.article.base,
        art437Elements.reading.source.provision.paragraph),
      (art437PenaltyTiers.reading.source.provision.article.base,
        art437PenaltyTiers.reading.source.provision.paragraph),
      (art437BasicFixedTermBounds.reading.source.provision.article.base,
        art437BasicFixedTermBounds.reading.source.provision.paragraph),
      (art437AggravatedFixedTermBounds.reading.source.provision.article.base,
        art437AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(437, "1"), (437, "1"), (437, "1"), (437, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art437BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art437AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art437PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [437] := rfl

end CnLaw.Semantics.CriminalUnauthorizedWeaponsAllocationChange
