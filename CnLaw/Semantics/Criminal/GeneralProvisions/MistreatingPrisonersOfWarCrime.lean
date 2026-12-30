import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十八条：虐待俘虏罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十八条：

虐待俘虏，情节恶劣的，处三年以下有期徒刑。

本模块按「构成要件 → 有期徒刑幅度」核验第448条：
构成要件为“虐待俘虏 ∧ 情节恶劣”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；本条法定刑仅设“三年以下有期徒刑”（无拘役）。

本模块不认定立法缺陷。“俘虏”“虐待”“情节恶劣”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMistreatingPrisonersOfWar

open CnLaw CnLaw.Organization

/-! ## 一、第448条：虐待俘虏罪的构成要件 -/

@[legal_model] structure MistreatingPrisonersOfWarFacts where
  /-- 虐待俘虏。 -/
  mistreatsPrisonersOfWar : FactStatus
  /-- 情节恶劣。 -/
  vileCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art448Elements :
    LegalModel (MistreatingPrisonersOfWarFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 448 "1"
       "虐待俘虏，情节恶劣的，处三年以下有期徒刑。"
     methods := [.literal]
     conclusion := "虐待俘虏 ∧ 情节恶劣的，第448条虐待俘虏罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第448条的构成要件：“俘虏”“虐待”“情节恶劣”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否虐待俘虏，是否情节恶劣。"] },
   fun f => f.mistreatsPrisonersOfWar.and f.vileCircumstances⟩

theorem art448_elements_iff (f : MistreatingPrisonersOfWarFacts) :
    art448Elements.expected f = .established ↔
      f.mistreatsPrisonersOfWar = .established ∧ f.vileCircumstances = .established := by
  unfold art448Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art448_elements_negated_iff (f : MistreatingPrisonersOfWarFacts) :
    art448Elements.expected f = .negated ↔
      f.mistreatsPrisonersOfWar = .negated ∨ f.vileCircumstances = .negated := by
  unfold art448Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art448_elements_edges :
    art448Elements.expected ⟨.established, .established⟩ = .established ∧
    art448Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art448Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art448Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第448条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure MistreatingPrisonersOfWarFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art448FixedTermBounds :
    LegalModel (MistreatingPrisonersOfWarFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 448 "1"
       "处三年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第448条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第448条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；本条法定刑未设拘役。"
     scopeNote := "只核第448条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条法定刑仅设“三年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art448_fixed_term_bounds_iff (f : MistreatingPrisonersOfWarFixedTermFacts) :
    art448FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art448FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art448_fixed_term_bounds_negated_iff (f : MistreatingPrisonersOfWarFixedTermFacts) :
    art448FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art448FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art448_fixed_term_bounds_edges :
    art448FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art448FixedTermBounds.expected ⟨6⟩ = .established ∧
    art448FixedTermBounds.expected ⟨36⟩ = .established ∧
    art448FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art448Elements.reading.source.provision.article.base,
        art448Elements.reading.source.provision.paragraph),
      (art448FixedTermBounds.reading.source.provision.article.base,
        art448FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(448, "1"), (448, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art448FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalMistreatingPrisonersOfWar
