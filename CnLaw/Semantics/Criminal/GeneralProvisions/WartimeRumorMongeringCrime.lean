import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十八条：战时造谣惑众罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十八条：

战时造谣惑众，扰乱军心的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第378条：
构成要件为“战时造谣惑众 ∧ 扰乱军心”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月）。
拘役、管制不在本模型。

本模块不认定立法缺陷。“战时”“造谣惑众”“扰乱军心”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeRumorMongering

open CnLaw CnLaw.Organization

/-! ## 一、第378条：战时造谣惑众罪的构成要件 -/

@[legal_model] structure WartimeRumorMongeringFacts where
  /-- 战时造谣惑众。 -/
  spreadsRumorsToMisleadInWartime : FactStatus
  /-- 扰乱军心。 -/
  disturbsMilitaryMorale : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art378Elements :
    LegalModel (WartimeRumorMongeringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 378 "1"
       "战时造谣惑众，扰乱军心的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "战时造谣惑众 ∧ 扰乱军心的，第378条战时造谣惑众罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第378条的构成要件：“战时”“造谣惑众”“扰乱军心”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时造谣惑众，是否扰乱军心。"] },
   fun f => f.spreadsRumorsToMisleadInWartime.and f.disturbsMilitaryMorale⟩

theorem art378_elements_iff (f : WartimeRumorMongeringFacts) :
    art378Elements.expected f = .established ↔
      f.spreadsRumorsToMisleadInWartime = .established ∧
        f.disturbsMilitaryMorale = .established := by
  unfold art378Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art378_elements_negated_iff (f : WartimeRumorMongeringFacts) :
    art378Elements.expected f = .negated ↔
      f.spreadsRumorsToMisleadInWartime = .negated ∨
        f.disturbsMilitaryMorale = .negated := by
  unfold art378Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art378_elements_edges :
    art378Elements.expected ⟨.established, .established⟩ = .established ∧
    art378Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art378Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art378Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第378条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure WartimeRumorMongeringPenaltyFacts where
  /-- 第378条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第378条两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑”情节严重档。 -/
@[legal_model] def art378PenaltyTiers :
    LegalModel (WartimeRumorMongeringPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 378 "1"
       "情节严重的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 378 "1"
         "处三年以下有期徒刑、拘役或者管制",
         .relatedProvision,
         "第378条前半句规定基本档三年以下有期徒刑、拘役或者管制；后半句规定情节严重的，处三年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑、拘役或者管制；构成要件成立且情节严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第378条的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第378条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art378_penalty_tiers_iff (f : WartimeRumorMongeringPenaltyFacts) :
    ((art378PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art378PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art378PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art378_penalty_tiers_negated_iff (f : WartimeRumorMongeringPenaltyFacts) :
    ((art378PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art378PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art378PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art378_penalty_tiers_exclusive (f : WartimeRumorMongeringPenaltyFacts) :
    ¬ ((art378PenaltyTiers.expected f).1 = .established ∧
        (art378PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art378_penalty_tiers_edges :
    (art378PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art378PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art378PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art378PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art378PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art378PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art378PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art378PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第378条有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月（第45条、第99条） -/

@[legal_model] structure WartimeRumorMongeringFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art378BasicFixedTermBounds :
    LegalModel (WartimeRumorMongeringFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 378 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第378条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第378条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第378条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art378_basic_fixed_term_bounds_iff (f : WartimeRumorMongeringFixedTermFacts) :
    art378BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art378BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art378_basic_fixed_term_bounds_negated_iff (f : WartimeRumorMongeringFixedTermFacts) :
    art378BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art378BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art378_basic_fixed_term_bounds_edges :
    art378BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art378BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art378BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art378BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art378AggravatedFixedTermBounds :
    LegalModel (WartimeRumorMongeringFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 378 "1"
       "情节严重的，处三年以上十年以下有期徒刑"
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
     conclusion := "第378条情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第378条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art378_aggravated_fixed_term_bounds_iff (f : WartimeRumorMongeringFixedTermFacts) :
    art378AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art378AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art378_aggravated_fixed_term_bounds_negated_iff
    (f : WartimeRumorMongeringFixedTermFacts) :
    art378AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art378AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art378_aggravated_fixed_term_bounds_edges :
    art378AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art378AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art378AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art378AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art378Elements.reading.source.provision.article.base,
        art378Elements.reading.source.provision.paragraph),
      (art378PenaltyTiers.reading.source.provision.article.base,
        art378PenaltyTiers.reading.source.provision.paragraph),
      (art378BasicFixedTermBounds.reading.source.provision.article.base,
        art378BasicFixedTermBounds.reading.source.provision.paragraph),
      (art378AggravatedFixedTermBounds.reading.source.provision.article.base,
        art378AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(378, "1"), (378, "1"), (378, "1"), (378, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art378BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art378AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art378PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [378] := rfl

end CnLaw.Semantics.CriminalWartimeRumorMongering
