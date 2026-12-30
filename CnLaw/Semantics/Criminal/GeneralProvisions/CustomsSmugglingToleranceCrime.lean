import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十一条：放纵走私罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十一条：

海关工作人员徇私舞弊，放纵走私，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第411条：
构成要件为“海关工作人员徇私舞弊 ∧ 放纵走私 ∧ 情节严重”；
法定刑分情节严重档与情节特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“海关工作人员”“徇私舞弊”“放纵走私”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCustomsSmugglingTolerance

open CnLaw CnLaw.Organization

/-! ## 一、第411条：放纵走私罪的构成要件 -/

@[legal_model] structure CustomsSmugglingToleranceFacts where
  /-- 海关工作人员徇私舞弊。 -/
  customsOfficerEngagesInFavoritismAndMalpractice : FactStatus
  /-- 放纵走私。 -/
  toleratesSmuggling : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art411Elements :
    LegalModel (CustomsSmugglingToleranceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 411 "1"
       "海关工作人员徇私舞弊，放纵走私，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "海关工作人员徇私舞弊 ∧ 放纵走私 ∧ 情节严重的，第411条放纵走私罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第411条的构成要件：“海关工作人员”“徇私舞弊”“放纵走私”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否海关工作人员徇私舞弊，是否放纵走私，是否情节严重。"] },
   fun f =>
     (f.customsOfficerEngagesInFavoritismAndMalpractice.and
       f.toleratesSmuggling).and f.seriousCircumstances⟩

theorem art411_elements_iff (f : CustomsSmugglingToleranceFacts) :
    art411Elements.expected f = .established ↔
      (f.customsOfficerEngagesInFavoritismAndMalpractice = .established ∧
        f.toleratesSmuggling = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art411Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art411_elements_negated_iff (f : CustomsSmugglingToleranceFacts) :
    art411Elements.expected f = .negated ↔
      (f.customsOfficerEngagesInFavoritismAndMalpractice = .negated ∨
        f.toleratesSmuggling = .negated ∨
          f.seriousCircumstances = .negated) := by
  unfold art411Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art411_elements_edges :
    art411Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art411Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art411Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art411Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art411Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art411Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第411条两档法定刑：情节严重档与情节特别严重档 -/

@[legal_model] structure CustomsSmugglingTolerancePenaltyFacts where
  /-- 第411条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第411条两档法定刑分量：第一分量为“情节严重……处五年以下有期徒刑或者拘役”，
第二分量为“情节特别严重的，处五年以上有期徒刑”。 -/
@[legal_model] def art411PenaltyTiers :
    LegalModel (CustomsSmugglingTolerancePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 411 "1"
       "情节特别严重的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 411 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第411条前半句规定情节严重的，处五年以下有期徒刑或者拘役；后半句规定情节特别严重的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节特别严重未成立的，处五年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处五年以上有期徒刑。"
     scopeNote := "只核第411条的情节严重档与情节特别严重档选择；“情节特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第411条构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art411_penalty_tiers_iff (f : CustomsSmugglingTolerancePenaltyFacts) :
    ((art411PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art411PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art411PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art411_penalty_tiers_negated_iff (f : CustomsSmugglingTolerancePenaltyFacts) :
    ((art411PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art411PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art411PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art411_penalty_tiers_exclusive (f : CustomsSmugglingTolerancePenaltyFacts) :
    ¬ ((art411PenaltyTiers.expected f).1 = .established ∧
        (art411PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art411_penalty_tiers_edges :
    (art411PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art411PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art411PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art411PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art411PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art411PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art411PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art411PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第411条有期徒刑幅度：基本档 6–60 月、情节特别严重档 60–180 月（第45条、第99条） -/

@[legal_model] structure CustomsSmugglingToleranceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art411BasicFixedTermBounds :
    LegalModel (CustomsSmugglingToleranceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 411 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第411条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第411条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第411条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art411_basic_fixed_term_bounds_iff (f : CustomsSmugglingToleranceFixedTermFacts) :
    art411BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art411BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art411_basic_fixed_term_bounds_negated_iff (f : CustomsSmugglingToleranceFixedTermFacts) :
    art411BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art411BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art411_basic_fixed_term_bounds_edges :
    art411BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art411BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art411BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art411BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art411AggravatedFixedTermBounds :
    LegalModel (CustomsSmugglingToleranceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 411 "1"
       "情节特别严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条情节特别严重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第411条情节特别严重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第411条情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art411_aggravated_fixed_term_bounds_iff (f : CustomsSmugglingToleranceFixedTermFacts) :
    art411AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art411AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art411_aggravated_fixed_term_bounds_negated_iff (f : CustomsSmugglingToleranceFixedTermFacts) :
    art411AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art411AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art411_aggravated_fixed_term_bounds_edges :
    art411AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art411AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art411AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art411AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art411Elements.reading.source.provision.article.base,
        art411Elements.reading.source.provision.paragraph),
      (art411PenaltyTiers.reading.source.provision.article.base,
        art411PenaltyTiers.reading.source.provision.paragraph),
      (art411BasicFixedTermBounds.reading.source.provision.article.base,
        art411BasicFixedTermBounds.reading.source.provision.paragraph),
      (art411AggravatedFixedTermBounds.reading.source.provision.article.base,
        art411AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(411, "1"), (411, "1"), (411, "1"), (411, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art411BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art411AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art411PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [411] := rfl

end CnLaw.Semantics.CriminalCustomsSmugglingTolerance
