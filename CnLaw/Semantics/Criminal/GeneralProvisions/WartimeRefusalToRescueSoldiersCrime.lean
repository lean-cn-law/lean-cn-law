import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十五条：战时拒不救治伤病军人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十五条：

战时在救护治疗职位上，有条件救治而拒不救治危重伤病军人的，处五年以下有期徒刑或者拘役；造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第445条：
构成要件为“战时在救护治疗职位上 ∧ 有条件救治 ∧ 拒不救治危重伤病军人”；
法定刑分基本档与加重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“战时”“救护治疗职位”“有条件救治”“危重伤病军人”“重残、死亡”“其他严重情节”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeRefusalToRescueSoldiers

open CnLaw CnLaw.Organization

/-! ## 一、第445条：战时拒不救治伤病军人罪的构成要件 -/

@[legal_model] structure WartimeRefusalToRescueSoldiersFacts where
  /-- 战时在救护治疗职位上。 -/
  onMedicalTreatmentPostInWartime : FactStatus
  /-- 有条件救治。 -/
  hasConditionsToTreat : FactStatus
  /-- 拒不救治危重伤病军人。 -/
  refusesToTreatCriticallyWoundedOrIllSoldier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art445Elements :
    LegalModel (WartimeRefusalToRescueSoldiersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 445 "1"
       "战时在救护治疗职位上，有条件救治而拒不救治危重伤病军人的，处五年以下有期徒刑或者拘役；造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "战时在救护治疗职位上 ∧ 有条件救治 ∧ 拒不救治危重伤病军人的，第445条战时拒不救治伤病军人罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第445条的构成要件：“战时”“救护治疗职位”“有条件救治”“危重伤病军人”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时在救护治疗职位上，是否有条件救治，是否拒不救治危重伤病军人。"] },
   fun f =>
     f.onMedicalTreatmentPostInWartime.and
       (f.hasConditionsToTreat.and f.refusesToTreatCriticallyWoundedOrIllSoldier)⟩

theorem art445_elements_iff (f : WartimeRefusalToRescueSoldiersFacts) :
    art445Elements.expected f = .established ↔
      (f.onMedicalTreatmentPostInWartime = .established ∧
        f.hasConditionsToTreat = .established ∧
          f.refusesToTreatCriticallyWoundedOrIllSoldier = .established) := by
  unfold art445Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art445_elements_negated_iff (f : WartimeRefusalToRescueSoldiersFacts) :
    art445Elements.expected f = .negated ↔
      (f.onMedicalTreatmentPostInWartime = .negated ∨
        f.hasConditionsToTreat = .negated ∨
          f.refusesToTreatCriticallyWoundedOrIllSoldier = .negated) := by
  unfold art445Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art445_elements_edges :
    art445Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art445Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art445Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art445Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art445Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art445Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第445条两档法定刑：基本档与加重档 -/

@[legal_model] structure WartimeRefusalToRescueSoldiersPenaltyFacts where
  /-- 第445条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成伤病军人重残、死亡或者有其他严重情节。 -/
  causesSeriousDisabilityDeathOrOtherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第445条两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art445PenaltyTiers :
    LegalModel (WartimeRefusalToRescueSoldiersPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 445 "1"
       "造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 445 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第445条前半句规定基本档五年以下有期徒刑或者拘役；后半句规定造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成重残、死亡等情形的，处五年以下有期徒刑或者拘役；构成要件成立且造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。"
     scopeNote := "只核第445条的基本档与加重档选择；“重残、死亡”“其他严重情节”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第445条构成要件是否成立，是否造成伤病军人重残、死亡或者有其他严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
       f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances.not,
      f.elementsEstablished.and
       f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances)⟩

theorem art445_penalty_tiers_iff (f : WartimeRefusalToRescueSoldiersPenaltyFacts) :
    ((art445PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances = .negated) ∧
    ((art445PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances = .established) := by
  unfold art445PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art445_penalty_tiers_negated_iff (f : WartimeRefusalToRescueSoldiersPenaltyFacts) :
    ((art445PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances = .established) ∧
    ((art445PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesSeriousDisabilityDeathOrOtherSeriousCircumstances = .negated) := by
  unfold art445PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art445_penalty_tiers_exclusive (f : WartimeRefusalToRescueSoldiersPenaltyFacts) :
    ¬ ((art445PenaltyTiers.expected f).1 = .established ∧
        (art445PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art445_penalty_tiers_edges :
    (art445PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art445PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art445PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art445PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art445PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art445PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art445PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art445PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第445条有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure WartimeRefusalToRescueSoldiersFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art445BasicFixedTermBounds :
    LegalModel (WartimeRefusalToRescueSoldiersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 445 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第445条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第445条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第445条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art445_basic_fixed_term_bounds_iff (f : WartimeRefusalToRescueSoldiersFixedTermFacts) :
    art445BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art445BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art445_basic_fixed_term_bounds_negated_iff (f : WartimeRefusalToRescueSoldiersFixedTermFacts) :
    art445BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art445BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art445_basic_fixed_term_bounds_edges :
    art445BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art445BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art445BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art445BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art445AggravatedFixedTermBounds :
    LegalModel (WartimeRefusalToRescueSoldiersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 445 "1"
       "造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑"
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
     conclusion := "第445条加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第445条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art445_aggravated_fixed_term_bounds_iff (f : WartimeRefusalToRescueSoldiersFixedTermFacts) :
    art445AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art445AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art445_aggravated_fixed_term_bounds_negated_iff
    (f : WartimeRefusalToRescueSoldiersFixedTermFacts) :
    art445AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art445AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art445_aggravated_fixed_term_bounds_edges :
    art445AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art445AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art445AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art445AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art445Elements.reading.source.provision.article.base,
        art445Elements.reading.source.provision.paragraph),
      (art445PenaltyTiers.reading.source.provision.article.base,
        art445PenaltyTiers.reading.source.provision.paragraph),
      (art445BasicFixedTermBounds.reading.source.provision.article.base,
        art445BasicFixedTermBounds.reading.source.provision.paragraph),
      (art445AggravatedFixedTermBounds.reading.source.provision.article.base,
        art445AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(445, "1"), (445, "1"), (445, "1"), (445, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art445BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art445AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art445PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [445] := rfl

end CnLaw.Semantics.CriminalWartimeRefusalToRescueSoldiers
