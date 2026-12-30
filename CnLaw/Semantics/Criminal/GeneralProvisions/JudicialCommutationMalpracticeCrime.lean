import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零一条：徇私舞弊减刑、假释、暂予监外执行罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零一条：

司法工作人员徇私舞弊，对不符合减刑、假释、暂予监外执行条件的罪犯，予以减刑、假释或者暂予监外执行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第401条：
构成要件为“司法工作人员徇私舞弊 ∧ 对不符合减刑、假释、暂予监外执行条件的罪犯 ∧ 予以减刑、假释或者暂予监外执行”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“司法工作人员”“徇私舞弊”“不符合减刑、假释、暂予监外执行条件的罪犯”“情节严重”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalJudicialCommutationMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第401条：徇私舞弊减刑、假释、暂予监外执行罪的构成要件 -/

@[legal_model] structure JudicialCommutationMalpracticeFacts where
  /-- 司法工作人员徇私舞弊。 -/
  judicialOfficerEngagesInFavoritismAndMalpractice : FactStatus
  /-- 对象为不符合减刑、假释、暂予监外执行条件的罪犯。 -/
  prisonerDoesNotMeetConditions : FactStatus
  /-- 予以减刑、假释或者暂予监外执行。 -/
  grantsCommutationParoleOrTemporaryExecution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art401Elements :
    LegalModel (JudicialCommutationMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 401 "1"
       "司法工作人员徇私舞弊，对不符合减刑、假释、暂予监外执行条件的罪犯，予以减刑、假释或者暂予监外执行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "司法工作人员徇私舞弊 ∧ 对不符合减刑、假释、暂予监外执行条件的罪犯 ∧ 予以减刑、假释或者暂予监外执行的，第401条徇私舞弊减刑、假释、暂予监外执行罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第401条的构成要件：“司法工作人员”“徇私舞弊”“不符合减刑、假释、暂予监外执行条件的罪犯”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否司法工作人员徇私舞弊，对象是否为不符合条件的罪犯，是否予以减刑、假释或者暂予监外执行。"] },
   fun f =>
     (f.judicialOfficerEngagesInFavoritismAndMalpractice.and
       f.prisonerDoesNotMeetConditions).and
       f.grantsCommutationParoleOrTemporaryExecution⟩

theorem art401_elements_iff (f : JudicialCommutationMalpracticeFacts) :
    art401Elements.expected f = .established ↔
      (f.judicialOfficerEngagesInFavoritismAndMalpractice = .established ∧
        f.prisonerDoesNotMeetConditions = .established ∧
          f.grantsCommutationParoleOrTemporaryExecution = .established) := by
  unfold art401Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art401_elements_negated_iff (f : JudicialCommutationMalpracticeFacts) :
    art401Elements.expected f = .negated ↔
      (f.judicialOfficerEngagesInFavoritismAndMalpractice = .negated ∨
        f.prisonerDoesNotMeetConditions = .negated ∨
          f.grantsCommutationParoleOrTemporaryExecution = .negated) := by
  unfold art401Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art401_elements_edges :
    art401Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art401Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art401Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art401Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art401Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art401Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第401条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure JudicialCommutationMalpracticePenaltyFacts where
  /-- 第401条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第401条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”情节严重档。 -/
@[legal_model] def art401PenaltyTiers :
    LegalModel (JudicialCommutationMalpracticePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 401 "1"
       "情节严重的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 401 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第401条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定情节严重的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第401条的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第401条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art401_penalty_tiers_iff (f : JudicialCommutationMalpracticePenaltyFacts) :
    ((art401PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art401PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art401PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art401_penalty_tiers_negated_iff (f : JudicialCommutationMalpracticePenaltyFacts) :
    ((art401PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art401PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art401PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art401_penalty_tiers_exclusive (f : JudicialCommutationMalpracticePenaltyFacts) :
    ¬ ((art401PenaltyTiers.expected f).1 = .established ∧
        (art401PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art401_penalty_tiers_edges :
    (art401PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art401PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art401PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art401PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art401PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art401PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art401PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art401PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第401条有期徒刑幅度：基本档 6–36 月、情节严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure JudicialCommutationMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art401BasicFixedTermBounds :
    LegalModel (JudicialCommutationMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 401 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第401条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第401条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第401条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art401_basic_fixed_term_bounds_iff (f : JudicialCommutationMalpracticeFixedTermFacts) :
    art401BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art401BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art401_basic_fixed_term_bounds_negated_iff
    (f : JudicialCommutationMalpracticeFixedTermFacts) :
    art401BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art401BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art401_basic_fixed_term_bounds_edges :
    art401BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art401BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art401BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art401BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art401AggravatedFixedTermBounds :
    LegalModel (JudicialCommutationMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 401 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第401条情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第401条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art401_aggravated_fixed_term_bounds_iff
    (f : JudicialCommutationMalpracticeFixedTermFacts) :
    art401AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art401AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art401_aggravated_fixed_term_bounds_negated_iff
    (f : JudicialCommutationMalpracticeFixedTermFacts) :
    art401AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art401AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art401_aggravated_fixed_term_bounds_edges :
    art401AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art401AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art401AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art401AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art401Elements.reading.source.provision.article.base,
        art401Elements.reading.source.provision.paragraph),
      (art401PenaltyTiers.reading.source.provision.article.base,
        art401PenaltyTiers.reading.source.provision.paragraph),
      (art401BasicFixedTermBounds.reading.source.provision.article.base,
        art401BasicFixedTermBounds.reading.source.provision.paragraph),
      (art401AggravatedFixedTermBounds.reading.source.provision.article.base,
        art401AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(401, "1"), (401, "1"), (401, "1"), (401, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art401BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art401AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art401PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [401] := rfl

end CnLaw.Semantics.CriminalJudicialCommutationMalpractice
