import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十八条：销售侵权复制品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十八条：

以营利为目的，销售明知是本法第二百一十七条规定的侵权复制品，违法所得数额巨大或者有其他严重情节的，处五年以下有期徒刑，并处或者单处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第218条：
构成要件为“以营利为目的 ∧ 销售明知是第217条规定的侵权复制品 ∧ 违法所得数额巨大或者有其他严重情节”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）；罚金不在本模型。

本模块不认定立法缺陷。“以营利为目的”“明知”“第217条规定的侵权复制品”“违法所得数额巨大或者有其他严重情节”的认定、
第217条侵权复制品的范围、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInfringingCopiesSale

open CnLaw CnLaw.Organization

/-! ## 一、第218条：销售侵权复制品罪的构成要件 -/

@[legal_model] structure InfringingCopiesSaleFacts where
  /-- 以营利为目的。 -/
  forProfitPurpose : FactStatus
  /-- 销售明知是第217条规定的侵权复制品。 -/
  sellsInfringingCopiesKnowing : FactStatus
  /-- 违法所得数额巨大或者有其他严重情节。 -/
  hugeIllegalGainsOrOtherSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art218Elements :
    LegalModel (InfringingCopiesSaleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 218 "1"
       "以营利为目的，销售明知是本法第二百一十七条规定的侵权复制品，违法所得数额巨大或者有其他严重情节的，处五年以下有期徒刑，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "以营利为目的 ∧ 销售明知是第217条规定的侵权复制品 ∧ 违法所得数额巨大或者有其他严重情节的，第218条销售侵权复制品罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第218条的构成要件：“以营利为目的”“明知”“第217条规定的侵权复制品”“违法所得数额巨大或者有其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以营利为目的，是否销售明知是第217条规定的侵权复制品，是否违法所得数额巨大或者有其他严重情节。"] },
   fun f =>
     (f.forProfitPurpose.and f.sellsInfringingCopiesKnowing).and
       f.hugeIllegalGainsOrOtherSerious⟩

theorem art218_elements_iff (f : InfringingCopiesSaleFacts) :
    art218Elements.expected f = .established ↔
      (f.forProfitPurpose = .established ∧
        f.sellsInfringingCopiesKnowing = .established ∧
        f.hugeIllegalGainsOrOtherSerious = .established) := by
  unfold art218Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art218_elements_negated_iff (f : InfringingCopiesSaleFacts) :
    art218Elements.expected f = .negated ↔
      (f.forProfitPurpose = .negated ∨
        f.sellsInfringingCopiesKnowing = .negated ∨
        f.hugeIllegalGainsOrOtherSerious = .negated) := by
  unfold art218Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art218_elements_edges :
    art218Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art218Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art218Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art218Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art218Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art218Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第218条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure InfringingCopiesSaleFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art218FixedTermBounds :
    LegalModel (InfringingCopiesSaleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 218 "1"
       "处五年以下有期徒刑，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第218条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第218条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第218条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art218_fixed_term_bounds_iff (f : InfringingCopiesSaleFixedTermFacts) :
    art218FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art218FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art218_fixed_term_bounds_negated_iff (f : InfringingCopiesSaleFixedTermFacts) :
    art218FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art218FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art218_fixed_term_bounds_edges :
    art218FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art218FixedTermBounds.expected ⟨6⟩ = .established ∧
    art218FixedTermBounds.expected ⟨60⟩ = .established ∧
    art218FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art218Elements.reading.source.provision.article.base,
        art218Elements.reading.source.provision.paragraph),
      (art218FixedTermBounds.reading.source.provision.article.base,
        art218FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(218, "1"), (218, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art218FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalInfringingCopiesSale
