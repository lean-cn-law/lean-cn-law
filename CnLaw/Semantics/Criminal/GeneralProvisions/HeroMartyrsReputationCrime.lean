import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十九条之一：侵害英雄烈士名誉、荣誉罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百九十九条之一：

侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，损害社会公共利益，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

本模块按「构成要件 → 有期徒刑幅度」核验第299条之一：
构成要件：侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉 ∧ 损害社会公共利益 ∧ 情节严重；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月）；拘役、管制、剥夺政治权利不在本模型。

本模块不认定立法缺陷。“侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉”“英雄烈士”“损害社会公共利益”“情节严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalHeroMartyrsReputation

open CnLaw CnLaw.Organization

/-! ## 一、第299条之一：构成要件 -/

@[legal_model] structure HeroMartyrsReputationFacts where
  /-- 侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉。 -/
  infringesHeroMartyrsReputationHonor : FactStatus
  /-- 损害社会公共利益。 -/
  harmsPublicInterest : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art299_1Elements :
    LegalModel (HeroMartyrsReputationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 299 1) "1"
       "侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，损害社会公共利益，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉 ∧ 损害社会公共利益 ∧ 情节严重的，第299条之一侵害英雄烈士名誉、荣誉罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第299条之一的构成要件：“侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉”“英雄烈士”“损害社会公共利益”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，是否损害社会公共利益，是否情节严重。"] },
   fun f =>
     (f.infringesHeroMartyrsReputationHonor.and f.harmsPublicInterest).and
       f.seriousCircumstances⟩

theorem art299_1_elements_iff (f : HeroMartyrsReputationFacts) :
    art299_1Elements.expected f = .established ↔
      (f.infringesHeroMartyrsReputationHonor = .established ∧
        f.harmsPublicInterest = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art299_1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art299_1_elements_negated_iff (f : HeroMartyrsReputationFacts) :
    art299_1Elements.expected f = .negated ↔
      (f.infringesHeroMartyrsReputationHonor = .negated ∨
        f.harmsPublicInterest = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art299_1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art299_1_elements_edges :
    art299_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art299_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art299_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art299_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art299_1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art299_1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第299条之一有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure HeroMartyrsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art299_1FixedTermBounds :
    LegalModel (HeroMartyrsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 299 1) "1"
       "处三年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第299条之一三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第299条之一“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第299条之一有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art299_1_fixed_term_bounds_iff (f : HeroMartyrsFixedTermFacts) :
    art299_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art299_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art299_1_fixed_term_bounds_negated_iff (f : HeroMartyrsFixedTermFacts) :
    art299_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art299_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art299_1_fixed_term_bounds_edges :
    art299_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art299_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art299_1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art299_1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art299_1Elements.reading.source.provision.article,
        art299_1Elements.reading.source.provision.paragraph),
      (art299_1FixedTermBounds.reading.source.provision.article,
        art299_1FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 299 1 : ArticleId), "1"), ((.inserted 299 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art299_1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalHeroMartyrsReputation
