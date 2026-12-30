import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十六条：阻碍军人执行职务罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十六条：

以暴力、威胁方法，阻碍指挥人员或者值班、值勤人员执行职务的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。战时从重处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第426条：
构成要件为“以暴力、威胁方法 ∧ 阻碍指挥人员或者值班、值勤人员执行职务”；
法定刑分基本档、情节严重档与情节特别严重档（模型以“情节严重 ∧ 情节特别严重未成立”为情节严重档、“情节严重 ∧ 情节特别严重”为特别严重档，二者互斥，并假设情节特别严重以情节严重为前提）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；
十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。无期徒刑不在本模型；“战时从重处罚”不在本模型。

本模块不认定立法缺陷。“暴力、威胁方法”“指挥人员”“值班、值勤人员”“执行职务”“情节严重”“情节特别严重”“战时从重”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalObstructingMilitaryDuties

open CnLaw CnLaw.Organization

/-! ## 一、第426条：阻碍军人执行职务罪的构成要件 -/

@[legal_model] structure ObstructingMilitaryDutiesFacts where
  /-- 以暴力、威胁方法。 -/
  usesViolenceOrThreats : FactStatus
  /-- 阻碍指挥人员或者值班、值勤人员执行职务。 -/
  obstructsMilitaryPersonnelInDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art426Elements :
    LegalModel (ObstructingMilitaryDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
       "以暴力、威胁方法，阻碍指挥人员或者值班、值勤人员执行职务的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。战时从重处罚。"
     methods := [.literal]
     conclusion := "以暴力、威胁方法 ∧ 阻碍指挥人员或者值班、值勤人员执行职务的，第426条阻碍军人执行职务罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第426条的构成要件：“暴力、威胁方法”“指挥人员”“值班、值勤人员”“执行职务”的认定由外部事实或有权解释核定；“战时从重处罚”不在本模型。"
     externalFacts := ["是否以暴力、威胁方法，是否阻碍指挥人员或者值班、值勤人员执行职务。"] },
   fun f => f.usesViolenceOrThreats.and f.obstructsMilitaryPersonnelInDuties⟩

theorem art426_elements_iff (f : ObstructingMilitaryDutiesFacts) :
    art426Elements.expected f = .established ↔
      f.usesViolenceOrThreats = .established ∧
        f.obstructsMilitaryPersonnelInDuties = .established := by
  unfold art426Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art426_elements_negated_iff (f : ObstructingMilitaryDutiesFacts) :
    art426Elements.expected f = .negated ↔
      f.usesViolenceOrThreats = .negated ∨
        f.obstructsMilitaryPersonnelInDuties = .negated := by
  unfold art426Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art426_elements_edges :
    art426Elements.expected ⟨.established, .established⟩ = .established ∧
    art426Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art426Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art426Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第426条加重档次：情节严重档与情节特别严重档 -/

@[legal_model] structure ObstructingMilitaryDutiesSeriousTierFacts where
  /-- 第426条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第426条两档加重档次分量：第一分量为“情节严重的，处五年以上十年以下有期徒刑”，
第二分量为“情节特别严重的，处十年以上有期徒刑或者无期徒刑”（本模型假设情节特别严重以情节严重为前提）。 -/
@[legal_model] def art426SeriousTiers :
    LegalModel (ObstructingMilitaryDutiesSeriousTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
       "情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第426条前半句规定基本档五年以下有期徒刑或者拘役；其后规定情节严重档与情节特别严重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重而未达情节特别严重的，处五年以上十年以下有期徒刑；构成要件成立且情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第426条的情节严重档与情节特别严重档；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     assumptions := ["情节特别严重以情节严重为前提。"]
     externalFacts := ["第426条构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        (FactStatus.not f.especiallySeriousCircumstances),
      (f.elementsEstablished.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances)⟩

theorem art426_serious_tiers_iff (f : ObstructingMilitaryDutiesSeriousTierFacts) :
    ((art426SeriousTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art426SeriousTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art426SeriousTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art426_serious_tiers_negated_iff (f : ObstructingMilitaryDutiesSeriousTierFacts) :
    ((art426SeriousTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art426SeriousTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art426SeriousTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art426_serious_tiers_exclusive (f : ObstructingMilitaryDutiesSeriousTierFacts) :
    ¬ ((art426SeriousTiers.expected f).1 = .established ∧
        (art426SeriousTiers.expected f).2 = .established) := by
  cases f with
  | mk e s p => cases e <;> cases s <;> cases p <;> simp [art426SeriousTiers, FactStatus.and, FactStatus.not]

theorem art426_serious_tiers_edges :
    (art426SeriousTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art426SeriousTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art426SeriousTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art426SeriousTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art426SeriousTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art426SeriousTiers.expected ⟨.established, .negated, .established⟩).2 = .negated ∧
    (art426SeriousTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art426SeriousTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  unfold art426SeriousTiers
  decide

/-! ## 三、第426条有期徒刑幅度：基本档 6–60 月、情节严重档 60–120 月、情节特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure ObstructingMilitaryDutiesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art426BasicFixedTermBounds :
    LegalModel (ObstructingMilitaryDutiesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第426条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第426条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型；“战时从重处罚”不在本模型。"
     scopeNote := "只核第426条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与“战时从重处罚”不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art426_basic_fixed_term_bounds_iff (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art426BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art426_basic_fixed_term_bounds_negated_iff (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art426BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art426_basic_fixed_term_bounds_edges :
    art426BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art426BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art426BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art426BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art426SeriousFixedTermBounds :
    LegalModel (ObstructingMilitaryDutiesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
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
     conclusion := "第426条情节严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第426条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art426_serious_fixed_term_bounds_iff (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art426SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art426_serious_fixed_term_bounds_negated_iff (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art426SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art426_serious_fixed_term_bounds_edges :
    art426SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art426SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art426SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art426SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art426EspeciallySeriousFixedTermBounds :
    LegalModel (ObstructingMilitaryDutiesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 426 "1"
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
     conclusion := "第426条情节特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第426条情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art426_especially_serious_fixed_term_bounds_iff (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art426EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art426_especially_serious_fixed_term_bounds_negated_iff
    (f : ObstructingMilitaryDutiesFixedTermFacts) :
    art426EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art426EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art426_especially_serious_fixed_term_bounds_edges :
    art426EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art426EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art426EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art426EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art426Elements.reading.source.provision.article.base,
        art426Elements.reading.source.provision.paragraph),
      (art426SeriousTiers.reading.source.provision.article.base,
        art426SeriousTiers.reading.source.provision.paragraph),
      (art426BasicFixedTermBounds.reading.source.provision.article.base,
        art426BasicFixedTermBounds.reading.source.provision.paragraph),
      (art426SeriousFixedTermBounds.reading.source.provision.article.base,
        art426SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art426EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art426EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(426, "1"), (426, "1"), (426, "1"), (426, "1"), (426, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art426BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art426SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art426EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对加重档次模型内的辅助法源（同条基本档）。
example : art426SeriousTiers.supporting.map
    (fun s => s.provision.article.base) = [426] := rfl

end CnLaw.Semantics.CriminalObstructingMilitaryDuties
