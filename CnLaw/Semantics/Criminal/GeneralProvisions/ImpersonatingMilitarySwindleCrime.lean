import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十二条：冒充军人招摇撞骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十二条：

冒充军人招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。

同条既有模型见 `CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean`
的 `art372ImpersonationModel`。联合定理 `art368_and_art372_tiers_iff` 在
`data/semantic_coverage/criminal-national-security-defense-military-duty.json` 登记于第368条。
既有模型用整句量刑带表示基本档 0–36 个月，含拘役、管制或单处剥夺政治权利，情节严重档为 36–120 个月。
构成要件成立而情节严重未定时，既有模型给出基本档，本模块保留两档均未定。
本模块单独核验有期徒刑，基本档下限为 6 个月，不把量刑带的 0 当作有期徒刑下限。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第372条：
构成要件为“冒充军人 ∧ 招摇撞骗”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月）。
拘役、管制与剥夺政治权利不在本模型。

本模块不认定立法缺陷。“冒充军人”“招摇撞骗”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalImpersonatingMilitarySwindle

open CnLaw CnLaw.Organization

/-! ## 一、第372条：冒充军人招摇撞骗罪的构成要件 -/

@[legal_model] structure ImpersonatingMilitarySwindleFacts where
  /-- 冒充军人。 -/
  pretendsToBeMilitaryPerson : FactStatus
  /-- 招摇撞骗。 -/
  swindlesByFalsePretenses : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art372Elements :
    LegalModel (ImpersonatingMilitarySwindleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 372 "1"
       "冒充军人招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "冒充军人 ∧ 招摇撞骗的，第372条冒充军人招摇撞骗罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第372条的构成要件：冒充军人 ∧ 招摇撞骗；“军人”“冒充”“招摇撞骗”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否冒充军人，是否招摇撞骗。"] },
   fun f => f.pretendsToBeMilitaryPerson.and f.swindlesByFalsePretenses⟩

theorem art372_elements_iff (f : ImpersonatingMilitarySwindleFacts) :
    art372Elements.expected f = .established ↔
      f.pretendsToBeMilitaryPerson = .established ∧
        f.swindlesByFalsePretenses = .established := by
  unfold art372Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art372_elements_negated_iff (f : ImpersonatingMilitarySwindleFacts) :
    art372Elements.expected f = .negated ↔
      f.pretendsToBeMilitaryPerson = .negated ∨
        f.swindlesByFalsePretenses = .negated := by
  unfold art372Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art372_elements_edges :
    art372Elements.expected ⟨.established, .established⟩ = .established ∧
    art372Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art372Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art372Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第372条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure ImpersonatingMilitarySwindlePenaltyFacts where
  /-- 第372条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第372条两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑”情节严重档。 -/
@[legal_model] def art372PenaltyTiers :
    LegalModel (ImpersonatingMilitarySwindlePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 372 "1"
       "情节严重的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 372 "1"
         "处三年以下有期徒刑、拘役、管制或者剥夺政治权利",
         .relatedProvision,
         "第372条前半句规定基本档三年以下有期徒刑、拘役、管制或者剥夺政治权利；后半句规定情节严重的，处三年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第372条的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第372条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art372_penalty_tiers_iff (f : ImpersonatingMilitarySwindlePenaltyFacts) :
    ((art372PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art372PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art372PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art372_penalty_tiers_negated_iff (f : ImpersonatingMilitarySwindlePenaltyFacts) :
    ((art372PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art372PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art372PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art372_penalty_tiers_exclusive (f : ImpersonatingMilitarySwindlePenaltyFacts) :
    ¬ ((art372PenaltyTiers.expected f).1 = .established ∧
        (art372PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art372_penalty_tiers_edges :
    (art372PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art372PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art372PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art372PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art372PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art372PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art372PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art372PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第372条有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月（第45条、第99条） -/

@[legal_model] structure ImpersonatingMilitarySwindleFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art372BasicFixedTermBounds :
    LegalModel (ImpersonatingMilitarySwindleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 372 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第372条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第372条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第372条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art372_basic_fixed_term_bounds_iff (f : ImpersonatingMilitarySwindleFixedTermFacts) :
    art372BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art372BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art372_basic_fixed_term_bounds_negated_iff
    (f : ImpersonatingMilitarySwindleFixedTermFacts) :
    art372BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art372BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art372_basic_fixed_term_bounds_edges :
    art372BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art372BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art372BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art372BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art372AggravatedFixedTermBounds :
    LegalModel (ImpersonatingMilitarySwindleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 372 "1"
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
     conclusion := "第372条情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第372条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art372_aggravated_fixed_term_bounds_iff
    (f : ImpersonatingMilitarySwindleFixedTermFacts) :
    art372AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art372AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art372_aggravated_fixed_term_bounds_negated_iff
    (f : ImpersonatingMilitarySwindleFixedTermFacts) :
    art372AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art372AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art372_aggravated_fixed_term_bounds_edges :
    art372AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art372AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art372AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art372AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art372Elements.reading.source.provision.article.base,
        art372Elements.reading.source.provision.paragraph),
      (art372PenaltyTiers.reading.source.provision.article.base,
        art372PenaltyTiers.reading.source.provision.paragraph),
      (art372BasicFixedTermBounds.reading.source.provision.article.base,
        art372BasicFixedTermBounds.reading.source.provision.paragraph),
      (art372AggravatedFixedTermBounds.reading.source.provision.article.base,
        art372AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(372, "1"), (372, "1"), (372, "1"), (372, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art372BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art372AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art372PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [372] := rfl

end CnLaw.Semantics.CriminalImpersonatingMilitarySwindle
