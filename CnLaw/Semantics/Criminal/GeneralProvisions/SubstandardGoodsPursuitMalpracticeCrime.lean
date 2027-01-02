import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十四条：放纵制售伪劣商品犯罪行为罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十四条：

对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员，徇私舞弊，不履行法律规定的追究职责，情节严重的，处五年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第414条：
构成要件为“对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员 ∧ 徇私舞弊 ∧ 不履行法律规定的追究职责 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）。拘役不在本模型。

本模块不认定立法缺陷。“对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员”“徇私舞弊”
“不履行法律规定的追究职责”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSubstandardGoodsPursuitMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第414条：放纵制售伪劣商品犯罪行为罪的构成要件 -/

@[legal_model] structure SubstandardGoodsPursuitMalpracticeFacts where
  /-- 对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员。 -/
  stateOrganStaffResponsibleForPursuit : FactStatus
  /-- 徇私舞弊。 -/
  engagesInFavoritismAndMalpractice : FactStatus
  /-- 不履行法律规定的追究职责。 -/
  failsToPerformStatutoryPursuitDuty : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art414Elements :
    LegalModel (SubstandardGoodsPursuitMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 414 "1"
       "对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员，徇私舞弊，不履行法律规定的追究职责，情节严重的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员 ∧ 徇私舞弊 ∧ 不履行法律规定的追究职责 ∧ 情节严重的，第414条放纵制售伪劣商品犯罪行为罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第414条的构成要件：“对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员”“徇私舞弊”“不履行法律规定的追究职责”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对生产、销售伪劣商品犯罪行为负有追究责任的国家机关工作人员，是否徇私舞弊，是否不履行法律规定的追究职责，是否情节严重。"] },
   fun f =>
     ((f.stateOrganStaffResponsibleForPursuit.and
       f.engagesInFavoritismAndMalpractice).and
       f.failsToPerformStatutoryPursuitDuty).and f.seriousCircumstances⟩

theorem art414_elements_iff (f : SubstandardGoodsPursuitMalpracticeFacts) :
    art414Elements.expected f = .established ↔
      (f.stateOrganStaffResponsibleForPursuit = .established ∧
        f.engagesInFavoritismAndMalpractice = .established ∧
        f.failsToPerformStatutoryPursuitDuty = .established ∧
          f.seriousCircumstances = .established) := by
  unfold art414Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art414_elements_negated_iff (f : SubstandardGoodsPursuitMalpracticeFacts) :
    art414Elements.expected f = .negated ↔
      (f.stateOrganStaffResponsibleForPursuit = .negated ∨
        f.engagesInFavoritismAndMalpractice = .negated ∨
        f.failsToPerformStatutoryPursuitDuty = .negated ∨
          f.seriousCircumstances = .negated) := by
  unfold art414Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art414_elements_edges :
    art414Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art414Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art414Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art414Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .negated ∧
    art414Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .negated ∧
    art414Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art414Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第414条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure SubstandardGoodsPursuitMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art414FixedTermBounds :
    LegalModel (SubstandardGoodsPursuitMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 414 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第414条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第414条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第414条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art414_fixed_term_bounds_iff (f : SubstandardGoodsPursuitMalpracticeFixedTermFacts) :
    art414FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art414FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art414_fixed_term_bounds_negated_iff (f : SubstandardGoodsPursuitMalpracticeFixedTermFacts) :
    art414FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art414FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art414_fixed_term_bounds_edges :
    art414FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art414FixedTermBounds.expected ⟨6⟩ = .established ∧
    art414FixedTermBounds.expected ⟨60⟩ = .established ∧
    art414FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art414Elements.reading.source.provision.article.base,
        art414Elements.reading.source.provision.paragraph),
      (art414FixedTermBounds.reading.source.provision.article.base,
        art414FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(414, "1"), (414, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art414FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalSubstandardGoodsPursuitMalpractice
