import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十三条：战时造谣惑众、动摇军心罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十三条：

战时造谣惑众，动摇军心的，处三年以下有期徒刑；情节严重的，处三年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第433条：
构成要件为“战时造谣惑众 ∧ 动摇军心”；
法定刑分基本档、情节严重档与情节特别严重档（模型以“情节严重 ∧ 情节特别严重未成立”为情节严重档、“情节严重 ∧ 情节特别严重”为特别严重档，二者互斥，并假设情节特别严重以情节严重为前提）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月；
十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。无期徒刑不在本模型。

本模块不认定立法缺陷。“战时”“造谣惑众”“动摇军心”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeRumorMorale

open CnLaw CnLaw.Organization

/-! ## 一、第433条：战时造谣惑众、动摇军心罪的构成要件 -/

@[legal_model] structure WartimeRumorMoraleFacts where
  /-- 战时造谣惑众。 -/
  spreadsRumorsInWartime : FactStatus
  /-- 动摇军心。 -/
  shakesMilitaryMorale : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art433Elements :
    LegalModel (WartimeRumorMoraleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
       "战时造谣惑众，动摇军心的，处三年以下有期徒刑；情节严重的，处三年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "战时造谣惑众 ∧ 动摇军心的，第433条战时造谣惑众、动摇军心罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第433条的构成要件：“战时”“造谣惑众”“动摇军心”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时造谣惑众，是否动摇军心。"] },
   fun f => f.spreadsRumorsInWartime.and f.shakesMilitaryMorale⟩

theorem art433_elements_iff (f : WartimeRumorMoraleFacts) :
    art433Elements.expected f = .established ↔
      f.spreadsRumorsInWartime = .established ∧ f.shakesMilitaryMorale = .established := by
  unfold art433Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art433_elements_negated_iff (f : WartimeRumorMoraleFacts) :
    art433Elements.expected f = .negated ↔
      f.spreadsRumorsInWartime = .negated ∨ f.shakesMilitaryMorale = .negated := by
  unfold art433Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art433_elements_edges :
    art433Elements.expected ⟨.established, .established⟩ = .established ∧
    art433Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art433Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art433Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第433条加重档次：情节严重档与情节特别严重档 -/

@[legal_model] structure WartimeRumorMoraleSeriousTierFacts where
  /-- 第433条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第433条两档加重档次分量：第一分量为“情节严重的，处三年以上十年以下有期徒刑”，
第二分量为“情节特别严重的，处十年以上有期徒刑或者无期徒刑”（本模型假设情节特别严重以情节严重为前提）。 -/
@[legal_model] def art433SeriousTiers :
    LegalModel (WartimeRumorMoraleSeriousTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
       "情节严重的，处三年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
         "处三年以下有期徒刑",
         .relatedProvision,
         "第433条前半句规定基本档三年以下有期徒刑；其后规定情节严重档与情节特别严重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重而未达情节特别严重的，处三年以上十年以下有期徒刑；构成要件成立且情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第433条的情节严重档与情节特别严重档；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     assumptions := ["情节特别严重以情节严重为前提。"]
     externalFacts := ["第433条构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        (FactStatus.not f.especiallySeriousCircumstances),
      (f.elementsEstablished.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances)⟩

theorem art433_serious_tiers_iff (f : WartimeRumorMoraleSeriousTierFacts) :
    ((art433SeriousTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art433SeriousTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art433SeriousTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art433_serious_tiers_negated_iff (f : WartimeRumorMoraleSeriousTierFacts) :
    ((art433SeriousTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art433SeriousTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art433SeriousTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art433_serious_tiers_exclusive (f : WartimeRumorMoraleSeriousTierFacts) :
    ¬ ((art433SeriousTiers.expected f).1 = .established ∧
        (art433SeriousTiers.expected f).2 = .established) := by
  cases f with
  | mk e s p => cases e <;> cases s <;> cases p <;> simp [art433SeriousTiers, FactStatus.and, FactStatus.not]

theorem art433_serious_tiers_edges :
    (art433SeriousTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art433SeriousTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art433SeriousTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art433SeriousTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art433SeriousTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art433SeriousTiers.expected ⟨.established, .negated, .established⟩).2 = .negated ∧
    (art433SeriousTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art433SeriousTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  unfold art433SeriousTiers
  decide

/-! ## 三、第433条有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月、情节特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure WartimeRumorMoraleFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art433BasicFixedTermBounds :
    LegalModel (WartimeRumorMoraleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
       "处三年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第433条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第433条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；本条基本档未设拘役。"
     scopeNote := "只核第433条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条基本档仅设“三年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art433_basic_fixed_term_bounds_iff (f : WartimeRumorMoraleFixedTermFacts) :
    art433BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art433BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art433_basic_fixed_term_bounds_negated_iff (f : WartimeRumorMoraleFixedTermFacts) :
    art433BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art433BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art433_basic_fixed_term_bounds_edges :
    art433BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art433BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art433BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art433BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art433SeriousFixedTermBounds :
    LegalModel (WartimeRumorMoraleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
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
     conclusion := "第433条情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第433条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art433_serious_fixed_term_bounds_iff (f : WartimeRumorMoraleFixedTermFacts) :
    art433SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art433SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art433_serious_fixed_term_bounds_negated_iff (f : WartimeRumorMoraleFixedTermFacts) :
    art433SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art433SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art433_serious_fixed_term_bounds_edges :
    art433SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art433SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art433SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art433SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art433EspeciallySeriousFixedTermBounds :
    LegalModel (WartimeRumorMoraleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 433 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条特别严重档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第433条情节特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第433条情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art433_especially_serious_fixed_term_bounds_iff (f : WartimeRumorMoraleFixedTermFacts) :
    art433EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art433EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art433_especially_serious_fixed_term_bounds_negated_iff
    (f : WartimeRumorMoraleFixedTermFacts) :
    art433EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art433EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art433_especially_serious_fixed_term_bounds_edges :
    art433EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art433EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art433EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art433EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art433Elements.reading.source.provision.article.base,
        art433Elements.reading.source.provision.paragraph),
      (art433SeriousTiers.reading.source.provision.article.base,
        art433SeriousTiers.reading.source.provision.paragraph),
      (art433BasicFixedTermBounds.reading.source.provision.article.base,
        art433BasicFixedTermBounds.reading.source.provision.paragraph),
      (art433SeriousFixedTermBounds.reading.source.provision.article.base,
        art433SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art433EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art433EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(433, "1"), (433, "1"), (433, "1"), (433, "1"), (433, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art433BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art433SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art433EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对加重档次模型内的辅助法源（同条基本档）。
example : art433SeriousTiers.supporting.map
    (fun s => s.provision.article.base) = [433] := rfl

end CnLaw.Semantics.CriminalWartimeRumorMorale
