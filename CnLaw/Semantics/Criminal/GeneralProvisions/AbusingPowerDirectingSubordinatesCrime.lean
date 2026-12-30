import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十七条：指使部属违反职责罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十七条：

滥用职权，指使部属进行违反职责的活动，造成严重后果的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第427条：
构成要件为“滥用职权指使部属进行违反职责的活动 ∧ 造成严重后果”；
法定刑分基本档与情节特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“滥用职权”“指使部属”“违反职责的活动”“严重后果”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbusingPowerDirectingSubordinates

open CnLaw CnLaw.Organization

/-! ## 一、第427条：指使部属违反职责罪的构成要件 -/

@[legal_model] structure AbusingPowerDirectingSubordinatesFacts where
  /-- 滥用职权，指使部属进行违反职责的活动。 -/
  directsSubordinatesToViolateDutyByAbusingPower : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art427Elements :
    LegalModel (AbusingPowerDirectingSubordinatesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 427 "1"
       "滥用职权，指使部属进行违反职责的活动，造成严重后果的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "滥用职权指使部属进行违反职责的活动 ∧ 造成严重后果的，第427条指使部属违反职责罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第427条的构成要件：“滥用职权”“指使部属”“违反职责的活动”“严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否滥用职权指使部属进行违反职责的活动，是否造成严重后果。"] },
   fun f =>
     f.directsSubordinatesToViolateDutyByAbusingPower.and f.causesSeriousConsequences⟩

theorem art427_elements_iff (f : AbusingPowerDirectingSubordinatesFacts) :
    art427Elements.expected f = .established ↔
      f.directsSubordinatesToViolateDutyByAbusingPower = .established ∧
        f.causesSeriousConsequences = .established := by
  unfold art427Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art427_elements_negated_iff (f : AbusingPowerDirectingSubordinatesFacts) :
    art427Elements.expected f = .negated ↔
      f.directsSubordinatesToViolateDutyByAbusingPower = .negated ∨
        f.causesSeriousConsequences = .negated := by
  unfold art427Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art427_elements_edges :
    art427Elements.expected ⟨.established, .established⟩ = .established ∧
    art427Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art427Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art427Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第427条两档法定刑：基本档与情节特别严重档 -/

@[legal_model] structure AbusingPowerDirectingSubordinatesPenaltyFacts where
  /-- 第427条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第427条两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处五年以上十年以下有期徒刑”情节特别严重档。 -/
@[legal_model] def art427PenaltyTiers :
    LegalModel (AbusingPowerDirectingSubordinatesPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 427 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 427 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第427条前半句规定基本档五年以下有期徒刑或者拘役；后半句规定情节特别严重的，处五年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节特别严重的，处五年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处五年以上十年以下有期徒刑。"
     scopeNote := "只核第427条的基本档与情节特别严重档选择；“情节特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第427条构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art427_penalty_tiers_iff (f : AbusingPowerDirectingSubordinatesPenaltyFacts) :
    ((art427PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art427PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art427PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art427_penalty_tiers_negated_iff (f : AbusingPowerDirectingSubordinatesPenaltyFacts) :
    ((art427PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art427PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art427PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art427_penalty_tiers_exclusive (f : AbusingPowerDirectingSubordinatesPenaltyFacts) :
    ¬ ((art427PenaltyTiers.expected f).1 = .established ∧
        (art427PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art427_penalty_tiers_edges :
    (art427PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art427PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art427PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art427PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art427PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art427PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art427PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art427PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第427条有期徒刑幅度：基本档 6–60 月、情节特别严重档 60–120 月（第45条、第99条） -/

@[legal_model] structure AbusingPowerDirectingSubordinatesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art427BasicFixedTermBounds :
    LegalModel (AbusingPowerDirectingSubordinatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 427 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第427条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第427条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第427条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art427_basic_fixed_term_bounds_iff (f : AbusingPowerDirectingSubordinatesFixedTermFacts) :
    art427BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art427BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art427_basic_fixed_term_bounds_negated_iff (f : AbusingPowerDirectingSubordinatesFixedTermFacts) :
    art427BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art427BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art427_basic_fixed_term_bounds_edges :
    art427BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art427BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art427BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art427BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art427AggravatedFixedTermBounds :
    LegalModel (AbusingPowerDirectingSubordinatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 427 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第427条情节特别严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第427条情节特别严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art427_aggravated_fixed_term_bounds_iff (f : AbusingPowerDirectingSubordinatesFixedTermFacts) :
    art427AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art427AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art427_aggravated_fixed_term_bounds_negated_iff
    (f : AbusingPowerDirectingSubordinatesFixedTermFacts) :
    art427AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art427AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art427_aggravated_fixed_term_bounds_edges :
    art427AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art427AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art427AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art427AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art427Elements.reading.source.provision.article.base,
        art427Elements.reading.source.provision.paragraph),
      (art427PenaltyTiers.reading.source.provision.article.base,
        art427PenaltyTiers.reading.source.provision.paragraph),
      (art427BasicFixedTermBounds.reading.source.provision.article.base,
        art427BasicFixedTermBounds.reading.source.provision.paragraph),
      (art427AggravatedFixedTermBounds.reading.source.provision.article.base,
        art427AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(427, "1"), (427, "1"), (427, "1"), (427, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art427BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art427AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art427PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [427] := rfl

end CnLaw.Semantics.CriminalAbusingPowerDirectingSubordinates
