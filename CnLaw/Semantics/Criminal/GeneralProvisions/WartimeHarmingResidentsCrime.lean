import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十六条：战时残害居民、掠夺居民财物罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十六条：

战时在军事行动地区，残害无辜居民或者掠夺无辜居民财物的，处五年以下有期徒刑；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第446条：
构成要件为“战时在军事行动地区 ∧ （残害无辜居民 ∨ 掠夺无辜居民财物）”；
法定刑分基本档、情节严重档与情节特别严重档（模型以“情节严重 ∧ 情节特别严重未成立”为情节严重档、“情节严重 ∧ 情节特别严重”为特别严重档，二者互斥，并假设情节特别严重以情节严重为前提）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；
十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。无期徒刑、死刑不在本模型。

本模块不认定立法缺陷。“战时”“军事行动地区”“无辜居民”“残害”“掠夺”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeHarmingResidents

open CnLaw CnLaw.Organization

/-! ## 一、第446条：战时残害居民、掠夺居民财物罪的构成要件 -/

@[legal_model] structure WartimeHarmingResidentsFacts where
  /-- 战时在军事行动地区。 -/
  inWartimeInMilitaryOperationsArea : FactStatus
  /-- 残害无辜居民。 -/
  harmsInnocentResidents : FactStatus
  /-- 掠夺无辜居民财物。 -/
  plundersInnocentResidentsProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art446Elements :
    LegalModel (WartimeHarmingResidentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
       "战时在军事行动地区，残害无辜居民或者掠夺无辜居民财物的，处五年以下有期徒刑；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "战时在军事行动地区 ∧ （残害无辜居民 ∨ 掠夺无辜居民财物）的，第446条战时残害居民、掠夺居民财物罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第446条的构成要件：“战时”“军事行动地区”“无辜居民”“残害”“掠夺”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时在军事行动地区，是否残害无辜居民或者掠夺无辜居民财物。"] },
   fun f =>
     f.inWartimeInMilitaryOperationsArea.and
       (f.harmsInnocentResidents.or f.plundersInnocentResidentsProperty)⟩

theorem art446_elements_iff (f : WartimeHarmingResidentsFacts) :
    art446Elements.expected f = .established ↔
      (f.inWartimeInMilitaryOperationsArea = .established ∧
        (f.harmsInnocentResidents = .established ∨
          f.plundersInnocentResidentsProperty = .established)) := by
  unfold art446Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art446_elements_negated_iff (f : WartimeHarmingResidentsFacts) :
    art446Elements.expected f = .negated ↔
      (f.inWartimeInMilitaryOperationsArea = .negated ∨
        (f.harmsInnocentResidents = .negated ∧
          f.plundersInnocentResidentsProperty = .negated)) := by
  unfold art446Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art446_elements_edges :
    art446Elements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art446Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art446Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art446Elements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art446Elements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art446Elements.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第446条加重档次：情节严重档与情节特别严重档 -/

@[legal_model] structure WartimeHarmingResidentsSeriousTierFacts where
  /-- 第446条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第446条两档加重档次分量：第一分量为“情节严重的，处五年以上十年以下有期徒刑”，
第二分量为“情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑”（本模型假设情节特别严重以情节严重为前提）。 -/
@[legal_model] def art446SeriousTiers :
    LegalModel (WartimeHarmingResidentsSeriousTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
       "情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
         "处五年以下有期徒刑",
         .relatedProvision,
         "第446条前半句规定基本档五年以下有期徒刑；其后规定情节严重档与情节特别严重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重而未达情节特别严重的，处五年以上十年以下有期徒刑；构成要件成立且情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     scopeNote := "只核第446条的情节严重档与情节特别严重档；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；无期徒刑、死刑不在本模型。"
     assumptions := ["情节特别严重以情节严重为前提。"]
     externalFacts := ["第446条构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        (FactStatus.not f.especiallySeriousCircumstances),
      (f.elementsEstablished.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances)⟩

theorem art446_serious_tiers_iff (f : WartimeHarmingResidentsSeriousTierFacts) :
    ((art446SeriousTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art446SeriousTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art446SeriousTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art446_serious_tiers_negated_iff (f : WartimeHarmingResidentsSeriousTierFacts) :
    ((art446SeriousTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art446SeriousTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art446SeriousTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art446_serious_tiers_exclusive (f : WartimeHarmingResidentsSeriousTierFacts) :
    ¬ ((art446SeriousTiers.expected f).1 = .established ∧
        (art446SeriousTiers.expected f).2 = .established) := by
  cases f with
  | mk e s p => cases e <;> cases s <;> cases p <;> simp [art446SeriousTiers, FactStatus.and, FactStatus.not]

theorem art446_serious_tiers_edges :
    (art446SeriousTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art446SeriousTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art446SeriousTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art446SeriousTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art446SeriousTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art446SeriousTiers.expected ⟨.established, .negated, .established⟩).2 = .negated ∧
    (art446SeriousTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art446SeriousTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  unfold art446SeriousTiers
  decide

/-! ## 三、第446条有期徒刑幅度：基本档 6–60 月、情节严重档 60–120 月、情节特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure WartimeHarmingResidentsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art446BasicFixedTermBounds :
    LegalModel (WartimeHarmingResidentsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第446条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第446条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；本条基本档未设拘役。"
     scopeNote := "只核第446条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条基本档仅设“五年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art446_basic_fixed_term_bounds_iff (f : WartimeHarmingResidentsFixedTermFacts) :
    art446BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art446BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art446_basic_fixed_term_bounds_negated_iff (f : WartimeHarmingResidentsFixedTermFacts) :
    art446BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art446BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art446_basic_fixed_term_bounds_edges :
    art446BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art446BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art446BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art446BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art446SeriousFixedTermBounds :
    LegalModel (WartimeHarmingResidentsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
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
     conclusion := "第446条情节严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第446条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art446_serious_fixed_term_bounds_iff (f : WartimeHarmingResidentsFixedTermFacts) :
    art446SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art446SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art446_serious_fixed_term_bounds_negated_iff (f : WartimeHarmingResidentsFixedTermFacts) :
    art446SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art446SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art446_serious_fixed_term_bounds_edges :
    art446SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art446SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art446SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art446SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art446EspeciallySeriousFixedTermBounds :
    LegalModel (WartimeHarmingResidentsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 446 "1"
       "情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑"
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
     conclusion := "第446条情节特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第446条情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art446_especially_serious_fixed_term_bounds_iff
    (f : WartimeHarmingResidentsFixedTermFacts) :
    art446EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art446EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art446_especially_serious_fixed_term_bounds_negated_iff
    (f : WartimeHarmingResidentsFixedTermFacts) :
    art446EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art446EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art446_especially_serious_fixed_term_bounds_edges :
    art446EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art446EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art446EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art446EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art446Elements.reading.source.provision.article.base,
        art446Elements.reading.source.provision.paragraph),
      (art446SeriousTiers.reading.source.provision.article.base,
        art446SeriousTiers.reading.source.provision.paragraph),
      (art446BasicFixedTermBounds.reading.source.provision.article.base,
        art446BasicFixedTermBounds.reading.source.provision.paragraph),
      (art446SeriousFixedTermBounds.reading.source.provision.article.base,
        art446SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art446EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art446EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(446, "1"), (446, "1"), (446, "1"), (446, "1"), (446, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art446BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art446SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art446EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对加重档次模型内的辅助法源（同条基本档）。
example : art446SeriousTiers.supporting.map
    (fun s => s.provision.article.base) = [446] := rfl

end CnLaw.Semantics.CriminalWartimeHarmingResidents
