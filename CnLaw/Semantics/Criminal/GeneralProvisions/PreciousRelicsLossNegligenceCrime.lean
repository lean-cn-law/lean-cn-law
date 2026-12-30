import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十九条：失职造成珍贵文物损毁、流失罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十九条：

国家机关工作人员严重不负责任，造成珍贵文物损毁或者流失，后果严重的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第419条：
构成要件为“国家机关工作人员严重不负责任 ∧ （造成珍贵文物损毁 ∨ 造成珍贵文物流失） ∧ 后果严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）。拘役不在本模型。

本模块不认定立法缺陷。“国家机关工作人员”“严重不负责任”“珍贵文物”“损毁”“流失”“后果严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPreciousRelicsLossNegligence

open CnLaw CnLaw.Organization

/-! ## 一、第419条：失职造成珍贵文物损毁、流失罪的构成要件 -/

@[legal_model] structure PreciousRelicsLossNegligenceFacts where
  /-- 国家机关工作人员严重不负责任。 -/
  stateOrganStaffGrosslyNegligent : FactStatus
  /-- 造成珍贵文物损毁。 -/
  causesDamageToPreciousCulturalRelics : FactStatus
  /-- 造成珍贵文物流失。 -/
  causesLossOfPreciousCulturalRelics : FactStatus
  /-- 后果严重。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art419Elements :
    LegalModel (PreciousRelicsLossNegligenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 419 "1"
       "国家机关工作人员严重不负责任，造成珍贵文物损毁或者流失，后果严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "国家机关工作人员严重不负责任 ∧ （造成珍贵文物损毁 ∨ 造成珍贵文物流失） ∧ 后果严重的，第419条失职造成珍贵文物损毁、流失罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第419条的构成要件：“国家机关工作人员”“严重不负责任”“珍贵文物”“损毁”“流失”“后果严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关工作人员严重不负责任，是否造成珍贵文物损毁或者流失，是否后果严重。"] },
   fun f =>
     (f.stateOrganStaffGrosslyNegligent.and
       (f.causesDamageToPreciousCulturalRelics.or f.causesLossOfPreciousCulturalRelics)).and
       f.causesSeriousConsequences⟩

theorem art419_elements_iff (f : PreciousRelicsLossNegligenceFacts) :
    art419Elements.expected f = .established ↔
      (f.stateOrganStaffGrosslyNegligent = .established ∧
        (f.causesDamageToPreciousCulturalRelics = .established ∨
          f.causesLossOfPreciousCulturalRelics = .established) ∧
        f.causesSeriousConsequences = .established) := by
  unfold art419Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art419_elements_negated_iff (f : PreciousRelicsLossNegligenceFacts) :
    art419Elements.expected f = .negated ↔
      (f.stateOrganStaffGrosslyNegligent = .negated ∨
        (f.causesDamageToPreciousCulturalRelics = .negated ∧
          f.causesLossOfPreciousCulturalRelics = .negated) ∨
        f.causesSeriousConsequences = .negated) := by
  unfold art419Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art419_elements_edges :
    art419Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art419Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art419Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art419Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art419Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art419Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art419Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art419Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第419条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure PreciousRelicsLossNegligenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art419FixedTermBounds :
    LegalModel (PreciousRelicsLossNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 419 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第419条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第419条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第419条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art419_fixed_term_bounds_iff (f : PreciousRelicsLossNegligenceFixedTermFacts) :
    art419FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art419FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art419_fixed_term_bounds_negated_iff (f : PreciousRelicsLossNegligenceFixedTermFacts) :
    art419FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art419FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art419_fixed_term_bounds_edges :
    art419FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art419FixedTermBounds.expected ⟨6⟩ = .established ∧
    art419FixedTermBounds.expected ⟨36⟩ = .established ∧
    art419FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art419Elements.reading.source.provision.article.base,
        art419Elements.reading.source.provision.paragraph),
      (art419FixedTermBounds.reading.source.provision.article.base,
        art419FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(419, "1"), (419, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art419FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPreciousRelicsLossNegligence
