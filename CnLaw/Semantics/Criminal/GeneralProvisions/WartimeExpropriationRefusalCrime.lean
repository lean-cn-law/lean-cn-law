import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百八十一条：战时拒绝军事征收、征用罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百八十一条：

战时拒绝军事征收、征用，情节严重的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第381条：
构成要件为“（战时拒绝军事征收 ∨ 战时拒绝军事征用） ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型。

本模块不认定立法缺陷。“战时”“军事征收”“军事征用”“拒绝”“情节严重”的认定、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeExpropriationRefusal

open CnLaw CnLaw.Organization

/-! ## 一、第381条：战时拒绝军事征收、征用罪的构成要件 -/

@[legal_model] structure WartimeExpropriationRefusalFacts where
  /-- 战时拒绝军事征收。 -/
  refusesMilitaryExpropriationInWartime : FactStatus
  /-- 战时拒绝军事征用。 -/
  refusesMilitaryRequisitionInWartime : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art381Elements :
    LegalModel (WartimeExpropriationRefusalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 381 "1"
       "战时拒绝军事征收、征用，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "（战时拒绝军事征收 ∨ 战时拒绝军事征用） ∧ 情节严重的，第381条战时拒绝军事征收、征用罪的构成要件成立；两种行为均不成立或者情节不严重的不成立。"
     scopeNote := "只核第381条的构成要件：“战时”“军事征收”“军事征用”“拒绝”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时拒绝军事征收，是否战时拒绝军事征用，是否情节严重。"] },
   fun f =>
     (f.refusesMilitaryExpropriationInWartime.or
       f.refusesMilitaryRequisitionInWartime).and f.seriousCircumstances⟩

theorem art381_elements_iff (f : WartimeExpropriationRefusalFacts) :
    art381Elements.expected f = .established ↔
      ((f.refusesMilitaryExpropriationInWartime = .established ∨
          f.refusesMilitaryRequisitionInWartime = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art381Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art381_elements_negated_iff (f : WartimeExpropriationRefusalFacts) :
    art381Elements.expected f = .negated ↔
      (f.refusesMilitaryExpropriationInWartime = .negated ∧
        f.refusesMilitaryRequisitionInWartime = .negated) ∨
      f.seriousCircumstances = .negated := by
  unfold art381Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art381_elements_edges :
    art381Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art381Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art381Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art381Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art381Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art381Elements.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art381Elements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第381条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure WartimeExpropriationRefusalFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art381FixedTermBounds :
    LegalModel (WartimeExpropriationRefusalFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 381 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第381条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第381条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第381条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art381_fixed_term_bounds_iff (f : WartimeExpropriationRefusalFixedTermFacts) :
    art381FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art381FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art381_fixed_term_bounds_negated_iff (f : WartimeExpropriationRefusalFixedTermFacts) :
    art381FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art381FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art381_fixed_term_bounds_edges :
    art381FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art381FixedTermBounds.expected ⟨6⟩ = .established ∧
    art381FixedTermBounds.expected ⟨36⟩ = .established ∧
    art381FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art381Elements.reading.source.provision.article.base,
        art381Elements.reading.source.provision.paragraph),
      (art381FixedTermBounds.reading.source.provision.article.base,
        art381FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(381, "1"), (381, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art381FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalWartimeExpropriationRefusal
