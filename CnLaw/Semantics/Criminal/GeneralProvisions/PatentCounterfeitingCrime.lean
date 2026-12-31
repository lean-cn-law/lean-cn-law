import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十六条：假冒专利罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十六条：

假冒他人专利，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第216条：
构成要件为“假冒他人专利 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役、罚金不在本模型。

本模块不认定立法缺陷。“假冒他人专利”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPatentCounterfeiting

open CnLaw CnLaw.Organization

/-! ## 一、第216条：假冒专利罪的构成要件 -/

@[legal_model] structure PatentCounterfeitingFacts where
  /-- 假冒他人专利。 -/
  counterfeitsOthersPatent : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art216Elements :
    LegalModel (PatentCounterfeitingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 216 "1"
       "假冒他人专利，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "假冒他人专利 ∧ 情节严重的，第216条假冒专利罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第216条的构成要件：“假冒他人专利”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否假冒他人专利，是否情节严重。"] },
   fun f => f.counterfeitsOthersPatent.and f.seriousCircumstances⟩

theorem art216_elements_iff (f : PatentCounterfeitingFacts) :
    art216Elements.expected f = .established ↔
      f.counterfeitsOthersPatent = .established ∧ f.seriousCircumstances = .established := by
  unfold art216Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art216_elements_negated_iff (f : PatentCounterfeitingFacts) :
    art216Elements.expected f = .negated ↔
      f.counterfeitsOthersPatent = .negated ∨ f.seriousCircumstances = .negated := by
  unfold art216Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art216_elements_edges :
    art216Elements.expected ⟨.established, .established⟩ = .established ∧
    art216Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art216Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art216Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第216条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure PatentCounterfeitingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art216FixedTermBounds :
    LegalModel (PatentCounterfeitingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 216 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第216条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第216条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第216条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art216_fixed_term_bounds_iff (f : PatentCounterfeitingFixedTermFacts) :
    art216FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art216FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art216_fixed_term_bounds_negated_iff (f : PatentCounterfeitingFixedTermFacts) :
    art216FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art216FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art216_fixed_term_bounds_edges :
    art216FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art216FixedTermBounds.expected ⟨6⟩ = .established ∧
    art216FixedTermBounds.expected ⟨36⟩ = .established ∧
    art216FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art216Elements.reading.source.provision.article.base,
        art216Elements.reading.source.provision.paragraph),
      (art216FixedTermBounds.reading.source.provision.article.base,
        art216FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(216, "1"), (216, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art216FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPatentCounterfeiting
