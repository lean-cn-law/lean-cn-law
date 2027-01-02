import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百一十一条：为境外窃取、刺探、收买、非法提供国家秘密、情报罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百一十一条：

为境外的机构、组织、人员窃取、刺探、收买、非法提供国家秘密或者情报的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑；情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。

本模块按「构成要件 → 情节档次 → 有期徒刑幅度」核验第111条：
构成要件为“为境外的机构、组织、人员 ∧ 窃取、刺探、收买、非法提供国家秘密或者情报”（后一要件聚合条文明列的四种行为方式与两类对象，留待外部认定）；
情节以“情节特别严重”“情节较轻”两项独立加重/减轻情节建模（二者互斥，留待外部认定）：
- 情节特别严重档：十年以上有期徒刑或者无期徒刑（本模型只核十年以上有期徒刑 120 至 180 个月）；
- 情节较轻档：五年以下有期徒刑、拘役、管制或者剥夺政治权利（本模型只核五年以下有期徒刑 6 至 60 个月）；
- 基本档：五年以上十年以下有期徒刑（60 至 120 个月）。
有期徒刑幅度依第45条与第99条核定。无期徒刑、拘役、管制、剥夺政治权利不在本模型。

本模块不认定立法缺陷。“境外机构、组织、人员”“窃取、刺探、收买、非法提供”“国家秘密或者情报”
“情节特别严重”“情节较轻”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOverseasSecrets

open CnLaw CnLaw.Organization

/-! ## 一、第111条：为境外窃取、刺探、收买、非法提供国家秘密、情报罪的构成要件 -/

@[legal_model] structure OverseasSecretsFacts where
  /-- 为境外的机构、组织、人员。 -/
  forOverseasEntity : FactStatus
  /-- 窃取、刺探、收买、非法提供国家秘密或者情报（聚合条文明列的四种行为方式与两类对象）。 -/
  obtainsOrProvidesSecretOrIntelligence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art111Elements :
    LegalModel (OverseasSecretsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
       "为境外的机构、组织、人员窃取、刺探、收买、非法提供国家秘密或者情报的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑；情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "为境外的机构、组织、人员 ∧ 窃取、刺探、收买、非法提供国家秘密或者情报的，第111条为境外窃取、刺探、收买、非法提供国家秘密、情报罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第111条构成要件的两项要件：“境外机构、组织、人员”与“窃取、刺探、收买、非法提供国家秘密或者情报”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为境外的机构、组织、人员，是否窃取、刺探、收买、非法提供国家秘密或者情报。"] },
   fun f => f.forOverseasEntity.and f.obtainsOrProvidesSecretOrIntelligence⟩

theorem art111_elements_iff (f : OverseasSecretsFacts) :
    art111Elements.expected f = .established ↔
      f.forOverseasEntity = .established ∧
        f.obtainsOrProvidesSecretOrIntelligence = .established := by
  unfold art111Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art111_elements_negated_iff (f : OverseasSecretsFacts) :
    art111Elements.expected f = .negated ↔
      f.forOverseasEntity = .negated ∨
        f.obtainsOrProvidesSecretOrIntelligence = .negated := by
  unfold art111Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art111_elements_edges :
    art111Elements.expected ⟨.established, .established⟩ = .established ∧
    art111Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art111Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art111Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第111条情节特别严重档：与非特别严重情形的互斥划分 -/

@[legal_model] structure OverseasSecretsEspeciallySeriousFacts where
  /-- 第111条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第111条情节特别严重划分分量：第一分量为“非情节特别严重（含基本档与情节较轻档）”，
第二分量为“情节特别严重的，处十年以上有期徒刑或者无期徒刑”（二者互斥）。 -/
@[legal_model] def art111EspeciallySeriousTiers :
    LegalModel (OverseasSecretsEspeciallySeriousFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节特别严重的，处十年以上有期徒刑或者无期徒刑；构成要件成立且非情节特别严重的，适用基本档或者情节较轻档。"
     scopeNote := "只核第111条“情节特别严重”与“非情节特别严重”的互斥划分；“情节特别严重”的认定与宣告刑裁量由外部核定；无期徒刑不在本模型。"
     externalFacts := ["第111条构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art111_especially_serious_tiers_iff (f : OverseasSecretsEspeciallySeriousFacts) :
    ((art111EspeciallySeriousTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art111EspeciallySeriousTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art111EspeciallySeriousTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art111_especially_serious_tiers_negated_iff (f : OverseasSecretsEspeciallySeriousFacts) :
    ((art111EspeciallySeriousTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art111EspeciallySeriousTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art111EspeciallySeriousTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art111_especially_serious_tiers_exclusive (f : OverseasSecretsEspeciallySeriousFacts) :
    ¬ ((art111EspeciallySeriousTiers.expected f).1 = .established ∧
        (art111EspeciallySeriousTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art111_especially_serious_tiers_edges :
    (art111EspeciallySeriousTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art111EspeciallySeriousTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art111EspeciallySeriousTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art111EspeciallySeriousTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art111EspeciallySeriousTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art111EspeciallySeriousTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art111EspeciallySeriousTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art111EspeciallySeriousTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第111条情节较轻档：与非较轻情形的互斥划分 -/

@[legal_model] structure OverseasSecretsMinorFacts where
  /-- 第111条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节较轻。 -/
  relativelyMinorCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第111条情节较轻划分分量：第一分量为“非情节较轻（含基本档与情节特别严重档）”，
第二分量为“情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利”（二者互斥）。 -/
@[legal_model] def art111MinorTiers :
    LegalModel (OverseasSecretsMinorFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
       "情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且非情节较轻的，适用基本档或者情节特别严重档。"
     scopeNote := "只核第111条“情节较轻”与“非情节较轻”的互斥划分；“情节较轻”的认定与宣告刑裁量由外部核定；拘役、管制、剥夺政治权利不在本模型。"
     externalFacts := ["第111条构成要件是否成立，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and f.relativelyMinorCircumstances.not,
      f.elementsEstablished.and f.relativelyMinorCircumstances)⟩

theorem art111_minor_tiers_iff (f : OverseasSecretsMinorFacts) :
    ((art111MinorTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.relativelyMinorCircumstances = .negated) ∧
    ((art111MinorTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.relativelyMinorCircumstances = .established) := by
  unfold art111MinorTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art111_minor_tiers_negated_iff (f : OverseasSecretsMinorFacts) :
    ((art111MinorTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.relativelyMinorCircumstances = .established) ∧
    ((art111MinorTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.relativelyMinorCircumstances = .negated) := by
  unfold art111MinorTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art111_minor_tiers_exclusive (f : OverseasSecretsMinorFacts) :
    ¬ ((art111MinorTiers.expected f).1 = .established ∧
        (art111MinorTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art111_minor_tiers_edges :
    (art111MinorTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art111MinorTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art111MinorTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art111MinorTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art111MinorTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art111MinorTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art111MinorTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art111MinorTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第111条有期徒刑幅度：基本档 60–120 月、特别严重档 120–180 月、较轻档 6–60 月（第45条、第99条） -/

@[legal_model] structure OverseasSecretsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art111BasicFixedTermBounds :
    LegalModel (OverseasSecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
       "处五年以上十年以下有期徒刑"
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
     conclusion := "第111条基本档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第111条基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art111_basic_fixed_term_bounds_iff (f : OverseasSecretsFixedTermFacts) :
    art111BasicFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art111BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art111_basic_fixed_term_bounds_negated_iff (f : OverseasSecretsFixedTermFacts) :
    art111BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art111BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art111_basic_fixed_term_bounds_edges :
    art111BasicFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art111BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art111BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art111BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art111EspeciallySeriousFixedTermBounds :
    LegalModel (OverseasSecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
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
     conclusion := "第111条情节特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第111条情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art111_especially_serious_fixed_term_bounds_iff
    (f : OverseasSecretsFixedTermFacts) :
    art111EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art111EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art111_especially_serious_fixed_term_bounds_negated_iff
    (f : OverseasSecretsFixedTermFacts) :
    art111EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art111EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art111_especially_serious_fixed_term_bounds_edges :
    art111EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art111EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art111EspeciallySeriousFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art111EspeciallySeriousFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

@[legal_model] def art111MinorFixedTermBounds :
    LegalModel (OverseasSecretsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 111 "1"
       "情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第111条较轻档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第111条情节较轻档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第111条情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art111_minor_fixed_term_bounds_iff (f : OverseasSecretsFixedTermFacts) :
    art111MinorFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art111MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art111_minor_fixed_term_bounds_negated_iff (f : OverseasSecretsFixedTermFacts) :
    art111MinorFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art111MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art111_minor_fixed_term_bounds_edges :
    art111MinorFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art111MinorFixedTermBounds.expected ⟨6⟩ = .established ∧
    art111MinorFixedTermBounds.expected ⟨60⟩ = .established ∧
    art111MinorFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art111Elements.reading.source.provision.article.base,
        art111Elements.reading.source.provision.paragraph),
      (art111EspeciallySeriousTiers.reading.source.provision.article.base,
        art111EspeciallySeriousTiers.reading.source.provision.paragraph),
      (art111MinorTiers.reading.source.provision.article.base,
        art111MinorTiers.reading.source.provision.paragraph),
      (art111BasicFixedTermBounds.reading.source.provision.article.base,
        art111BasicFixedTermBounds.reading.source.provision.paragraph),
      (art111EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art111EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art111MinorFixedTermBounds.reading.source.provision.article.base,
        art111MinorFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(111, "1"), (111, "1"), (111, "1"), (111, "1"), (111, "1"), (111, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art111BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art111EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art111MinorFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalOverseasSecrets
