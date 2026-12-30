import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十五条：逃离部队罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十五条（两款）：

第一款：违反兵役法规，逃离部队，情节严重的，处三年以下有期徒刑或者拘役。
第二款：战时犯前款罪的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 有期徒刑幅度」分别核验第435条两款：
第1款构成要件为“违反兵役法规 ∧ 逃离部队 ∧ 情节严重”；
第2款构成要件为“战时 ∧ 犯第1款之罪”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
第1款拘役不在本模型。

本模块不认定立法缺陷。“兵役法规”“逃离部队”“情节严重”“战时”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDesertionFromMilitaryUnit

open CnLaw CnLaw.Organization

/-! ## 一、第435条第1款：逃离部队罪的构成要件 -/

@[legal_model] structure DesertionFromMilitaryUnitFacts where
  /-- 违反兵役法规。 -/
  violatesMilitaryServiceRegulations : FactStatus
  /-- 逃离部队。 -/
  desertsFromUnit : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art435Para1Elements :
    LegalModel (DesertionFromMilitaryUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 435 "1"
       "违反兵役法规，逃离部队，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "违反兵役法规 ∧ 逃离部队 ∧ 情节严重的，第435条第1款逃离部队罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第435条第1款的构成要件：“兵役法规”“逃离部队”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反兵役法规，是否逃离部队，是否情节严重。"] },
   fun f =>
     (f.violatesMilitaryServiceRegulations.and f.desertsFromUnit).and
       f.seriousCircumstances⟩

theorem art435_para1_elements_iff (f : DesertionFromMilitaryUnitFacts) :
    art435Para1Elements.expected f = .established ↔
      (f.violatesMilitaryServiceRegulations = .established ∧
        f.desertsFromUnit = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art435Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art435_para1_elements_negated_iff (f : DesertionFromMilitaryUnitFacts) :
    art435Para1Elements.expected f = .negated ↔
      (f.violatesMilitaryServiceRegulations = .negated ∨
        f.desertsFromUnit = .negated ∨
          f.seriousCircumstances = .negated) := by
  unfold art435Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art435_para1_elements_edges :
    art435Para1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art435Para1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art435Para1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art435Para1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art435Para1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art435Para1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第435条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DesertionFromMilitaryUnitFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art435Para1FixedTermBounds :
    LegalModel (DesertionFromMilitaryUnitFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 435 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第435条第1款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第435条第1款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第435条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art435_para1_fixed_term_bounds_iff (f : DesertionFromMilitaryUnitFixedTermFacts) :
    art435Para1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art435Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art435_para1_fixed_term_bounds_negated_iff (f : DesertionFromMilitaryUnitFixedTermFacts) :
    art435Para1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art435Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art435_para1_fixed_term_bounds_edges :
    art435Para1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art435Para1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art435Para1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art435Para1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第435条第2款：战时犯前款罪的构成要件 -/

@[legal_model] structure WartimeDesertionFacts where
  /-- 战时。 -/
  inWartime : FactStatus
  /-- 犯第435条第1款之罪。 -/
  commitsParagraphOneOffense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art435Para2Elements :
    LegalModel (WartimeDesertionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 435 "2"
       "战时犯前款罪的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "战时犯第435条第1款之罪的，第435条第2款成立：处三年以上七年以下有期徒刑。"
     scopeNote := "只核第435条第2款的适用条件：战时 ∧ 犯第1款之罪；“战时”与第1款构成要件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时，是否犯第435条第1款之罪。"] },
   fun f => f.inWartime.and f.commitsParagraphOneOffense⟩

theorem art435_para2_elements_iff (f : WartimeDesertionFacts) :
    art435Para2Elements.expected f = .established ↔
      f.inWartime = .established ∧ f.commitsParagraphOneOffense = .established := by
  unfold art435Para2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art435_para2_elements_negated_iff (f : WartimeDesertionFacts) :
    art435Para2Elements.expected f = .negated ↔
      f.inWartime = .negated ∨ f.commitsParagraphOneOffense = .negated := by
  unfold art435Para2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art435_para2_elements_edges :
    art435Para2Elements.expected ⟨.established, .established⟩ = .established ∧
    art435Para2Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art435Para2Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art435Para2Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第435条第2款有期徒刑幅度：三年以上七年以下 = 36–84 个月（第45条、第99条） -/

@[legal_model] def art435Para2FixedTermBounds :
    LegalModel (DesertionFromMilitaryUnitFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 435 "2"
       "处三年以上七年以下有期徒刑"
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
     conclusion := "第435条第2款战时犯前款罪“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第435条第2款有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art435_para2_fixed_term_bounds_iff (f : DesertionFromMilitaryUnitFixedTermFacts) :
    art435Para2FixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art435Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art435_para2_fixed_term_bounds_negated_iff (f : DesertionFromMilitaryUnitFixedTermFacts) :
    art435Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art435Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art435_para2_fixed_term_bounds_edges :
    art435Para2FixedTermBounds.expected ⟨35⟩ = .negated ∧
    art435Para2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art435Para2FixedTermBounds.expected ⟨84⟩ = .established ∧
    art435Para2FixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art435Para1Elements.reading.source.provision.article.base,
        art435Para1Elements.reading.source.provision.paragraph),
      (art435Para1FixedTermBounds.reading.source.provision.article.base,
        art435Para1FixedTermBounds.reading.source.provision.paragraph),
      (art435Para2Elements.reading.source.provision.article.base,
        art435Para2Elements.reading.source.provision.paragraph),
      (art435Para2FixedTermBounds.reading.source.provision.article.base,
        art435Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(435, "1"), (435, "1"), (435, "2"), (435, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art435Para1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art435Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDesertionFromMilitaryUnit
