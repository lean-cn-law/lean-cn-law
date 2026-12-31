import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十二条：虚假广告罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百二十二条：

广告主、广告经营者、广告发布者违反国家规定，利用广告对商品或者服务作虚假宣传，情节严重的，处二年以下有期徒刑或者拘役，并处或者单处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第222条：
构成要件为“广告主、广告经营者、广告发布者违反国家规定 ∧ 利用广告对商品或者服务作虚假宣传 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月）；拘役、罚金不在本模型。

本模块不认定立法缺陷。“广告主、广告经营者、广告发布者”“违反国家规定”“利用广告对商品或者服务作虚假宣传”“情节严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFalseAdvertising

open CnLaw CnLaw.Organization

/-! ## 一、第222条：虚假广告罪的构成要件 -/

@[legal_model] structure FalseAdvertisingFacts where
  /-- 广告主、广告经营者、广告发布者违反国家规定。 -/
  advertiserViolatesStateRegulations : FactStatus
  /-- 利用广告对商品或者服务作虚假宣传。 -/
  makesFalsePromotionByAdvertisement : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art222Elements :
    LegalModel (FalseAdvertisingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 222 "1"
       "广告主、广告经营者、广告发布者违反国家规定，利用广告对商品或者服务作虚假宣传，情节严重的，处二年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "广告主、广告经营者、广告发布者违反国家规定 ∧ 利用广告对商品或者服务作虚假宣传 ∧ 情节严重的，第222条虚假广告罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第222条的构成要件：“广告主、广告经营者、广告发布者”“违反国家规定”“利用广告对商品或者服务作虚假宣传”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否广告主、广告经营者、广告发布者违反国家规定，是否利用广告对商品或者服务作虚假宣传，是否情节严重。"] },
   fun f =>
     (f.advertiserViolatesStateRegulations.and f.makesFalsePromotionByAdvertisement).and
       f.seriousCircumstances⟩

theorem art222_elements_iff (f : FalseAdvertisingFacts) :
    art222Elements.expected f = .established ↔
      (f.advertiserViolatesStateRegulations = .established ∧
        f.makesFalsePromotionByAdvertisement = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art222Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art222_elements_negated_iff (f : FalseAdvertisingFacts) :
    art222Elements.expected f = .negated ↔
      (f.advertiserViolatesStateRegulations = .negated ∨
        f.makesFalsePromotionByAdvertisement = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art222Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art222_elements_edges :
    art222Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art222Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art222Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art222Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art222Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art222Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第222条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure FalseAdvertisingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art222FixedTermBounds :
    LegalModel (FalseAdvertisingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 222 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第222条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月（2 × 12）为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第222条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第222条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12))⟩

theorem art222_fixed_term_bounds_iff (f : FalseAdvertisingFixedTermFacts) :
    art222FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12 := by
  unfold art222FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art222_fixed_term_bounds_negated_iff (f : FalseAdvertisingFixedTermFacts) :
    art222FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 2 * 12 < f.sentencedMonths := by
  unfold art222FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art222_fixed_term_bounds_edges :
    art222FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art222FixedTermBounds.expected ⟨6⟩ = .established ∧
    art222FixedTermBounds.expected ⟨24⟩ = .established ∧
    art222FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art222Elements.reading.source.provision.article.base,
        art222Elements.reading.source.provision.paragraph),
      (art222FixedTermBounds.reading.source.provision.article.base,
        art222FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(222, "1"), (222, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art222FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalFalseAdvertising
