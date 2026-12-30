import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十三条：虐待部属罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十三条：

滥用职权，虐待部属，情节恶劣，致人重伤或者造成其他严重后果的，处五年以下有期徒刑或者拘役；致人死亡的，处五年以上有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第443条：
构成要件为“滥用职权，虐待部属 ∧ 情节恶劣 ∧ （致人重伤 ∨ 造成其他严重后果）”；
法定刑分基本档与致人死亡档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“滥用职权”“虐待部属”“情节恶劣”“重伤”“其他严重后果”“死亡”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbusingPowerMistreatingSubordinates

open CnLaw CnLaw.Organization

/-! ## 一、第443条：虐待部属罪的构成要件 -/

@[legal_model] structure AbusingPowerMistreatingSubordinatesFacts where
  /-- 滥用职权，虐待部属。 -/
  abusesPowerAndMistreatsSubordinates : FactStatus
  /-- 情节恶劣。 -/
  vileCircumstances : FactStatus
  /-- 致人重伤。 -/
  causesSeriousInjury : FactStatus
  /-- 造成其他严重后果。 -/
  causesOtherSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art443Elements :
    LegalModel (AbusingPowerMistreatingSubordinatesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 443 "1"
       "滥用职权，虐待部属，情节恶劣，致人重伤或者造成其他严重后果的，处五年以下有期徒刑或者拘役；致人死亡的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "滥用职权，虐待部属 ∧ 情节恶劣 ∧ （致人重伤 ∨ 造成其他严重后果）的，第443条虐待部属罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第443条的构成要件：“滥用职权”“虐待部属”“情节恶劣”“重伤”“其他严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否滥用职权、虐待部属，是否情节恶劣，是否致人重伤或者造成其他严重后果。"] },
   fun f =>
     ((f.abusesPowerAndMistreatsSubordinates.and f.vileCircumstances).and
       (f.causesSeriousInjury.or f.causesOtherSeriousConsequences))⟩

theorem art443_elements_iff (f : AbusingPowerMistreatingSubordinatesFacts) :
    art443Elements.expected f = .established ↔
      (f.abusesPowerAndMistreatsSubordinates = .established ∧
        f.vileCircumstances = .established ∧
        (f.causesSeriousInjury = .established ∨
          f.causesOtherSeriousConsequences = .established)) := by
  unfold art443Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art443_elements_negated_iff (f : AbusingPowerMistreatingSubordinatesFacts) :
    art443Elements.expected f = .negated ↔
      (f.abusesPowerAndMistreatsSubordinates = .negated ∨
        f.vileCircumstances = .negated ∨
        (f.causesSeriousInjury = .negated ∧
          f.causesOtherSeriousConsequences = .negated)) := by
  unfold art443Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art443_elements_edges :
    art443Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .established ∧
    art443Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art443Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art443Elements.expected ⟨.negated, .established, .established, .negated⟩ = .negated ∧
    art443Elements.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art443Elements.expected ⟨.established, .established, .undetermined, .negated⟩ =
        .undetermined ∧
    art443Elements.expected ⟨.established, .established, .undetermined, .established⟩ =
        .established := by
  decide

/-! ## 二、第443条两档法定刑：基本档与致人死亡档 -/

@[legal_model] structure AbusingPowerMistreatingSubordinatesPenaltyFacts where
  /-- 第443条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致人死亡。 -/
  causesDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第443条两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“致人死亡的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art443PenaltyTiers :
    LegalModel (AbusingPowerMistreatingSubordinatesPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 443 "1"
       "致人死亡的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 443 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第443条前半句规定基本档五年以下有期徒刑或者拘役；后半句规定致人死亡的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致人死亡的（含致人重伤或造成其他严重后果），处五年以下有期徒刑或者拘役；构成要件成立且致人死亡的，处五年以上有期徒刑。"
     scopeNote := "只核第443条的基本档与致人死亡档选择；“致人死亡”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第443条构成要件是否成立，是否致人死亡。"] },
   fun f =>
     (f.elementsEstablished.and f.causesDeath.not,
      f.elementsEstablished.and f.causesDeath)⟩

theorem art443_penalty_tiers_iff (f : AbusingPowerMistreatingSubordinatesPenaltyFacts) :
    ((art443PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesDeath = .negated) ∧
    ((art443PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesDeath = .established) := by
  unfold art443PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art443_penalty_tiers_negated_iff (f : AbusingPowerMistreatingSubordinatesPenaltyFacts) :
    ((art443PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesDeath = .established) ∧
    ((art443PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesDeath = .negated) := by
  unfold art443PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art443_penalty_tiers_exclusive (f : AbusingPowerMistreatingSubordinatesPenaltyFacts) :
    ¬ ((art443PenaltyTiers.expected f).1 = .established ∧
        (art443PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art443_penalty_tiers_edges :
    (art443PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art443PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art443PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art443PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art443PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art443PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art443PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art443PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第443条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure AbusingPowerMistreatingSubordinatesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art443BasicFixedTermBounds :
    LegalModel (AbusingPowerMistreatingSubordinatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 443 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第443条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第443条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第443条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art443_basic_fixed_term_bounds_iff (f : AbusingPowerMistreatingSubordinatesFixedTermFacts) :
    art443BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art443BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art443_basic_fixed_term_bounds_negated_iff
    (f : AbusingPowerMistreatingSubordinatesFixedTermFacts) :
    art443BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art443BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art443_basic_fixed_term_bounds_edges :
    art443BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art443BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art443BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art443BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art443AggravatedFixedTermBounds :
    LegalModel (AbusingPowerMistreatingSubordinatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 443 "1"
       "致人死亡的，处五年以上有期徒刑"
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
     conclusion := "第443条加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第443条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art443_aggravated_fixed_term_bounds_iff
    (f : AbusingPowerMistreatingSubordinatesFixedTermFacts) :
    art443AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art443AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art443_aggravated_fixed_term_bounds_negated_iff
    (f : AbusingPowerMistreatingSubordinatesFixedTermFacts) :
    art443AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art443AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art443_aggravated_fixed_term_bounds_edges :
    art443AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art443AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art443AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art443AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art443Elements.reading.source.provision.article.base,
        art443Elements.reading.source.provision.paragraph),
      (art443PenaltyTiers.reading.source.provision.article.base,
        art443PenaltyTiers.reading.source.provision.paragraph),
      (art443BasicFixedTermBounds.reading.source.provision.article.base,
        art443BasicFixedTermBounds.reading.source.provision.paragraph),
      (art443AggravatedFixedTermBounds.reading.source.provision.article.base,
        art443AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(443, "1"), (443, "1"), (443, "1"), (443, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art443BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art443AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art443PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [443] := rfl

end CnLaw.Semantics.CriminalAbusingPowerMistreatingSubordinates
