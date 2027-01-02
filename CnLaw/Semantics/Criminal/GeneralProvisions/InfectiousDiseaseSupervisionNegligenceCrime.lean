import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零九条：传染病防治失职罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零九条：

从事传染病防治的政府卫生行政部门的工作人员严重不负责任，导致传染病传播或者流行，情节严重的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第409条：
构成要件为“从事传染病防治的政府卫生行政部门的工作人员严重不负责任 ∧ （导致传染病传播 ∨ 导致传染病流行） ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型。

本模块不认定立法缺陷。“从事传染病防治的政府卫生行政部门的工作人员”“严重不负责任”“传染病传播或者流行”
“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInfectiousDiseaseSupervisionNegligence

open CnLaw CnLaw.Organization

/-! ## 一、第409条：传染病防治失职罪的构成要件 -/

@[legal_model] structure InfectiousDiseaseSupervisionNegligenceFacts where
  /-- 从事传染病防治的政府卫生行政部门的工作人员严重不负责任。 -/
  healthAdministrationStaffGrosslyNegligent : FactStatus
  /-- 导致传染病传播。 -/
  causesInfectiousDiseaseSpread : FactStatus
  /-- 导致传染病流行。 -/
  causesInfectiousDiseaseEpidemic : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art409Elements :
    LegalModel (InfectiousDiseaseSupervisionNegligenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 409 "1"
       "从事传染病防治的政府卫生行政部门的工作人员严重不负责任，导致传染病传播或者流行，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "从事传染病防治的政府卫生行政部门的工作人员严重不负责任 ∧ （导致传染病传播 ∨ 导致传染病流行） ∧ 情节严重的，第409条传染病防治失职罪的构成要件成立；工作人员严重不负责任被否定、情节严重被否定，或者传播与流行均被否定时不成立。"
     scopeNote := "只核第409条的构成要件：“从事传染病防治的政府卫生行政部门的工作人员”“严重不负责任”“传染病传播或者流行”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否从事传染病防治的政府卫生行政部门的工作人员严重不负责任，是否导致传染病传播或者流行，是否情节严重。"] },
   fun f =>
     (f.healthAdministrationStaffGrosslyNegligent.and
       (f.causesInfectiousDiseaseSpread.or f.causesInfectiousDiseaseEpidemic)).and
       f.seriousCircumstances⟩

theorem art409_elements_iff (f : InfectiousDiseaseSupervisionNegligenceFacts) :
    art409Elements.expected f = .established ↔
      (f.healthAdministrationStaffGrosslyNegligent = .established ∧
        (f.causesInfectiousDiseaseSpread = .established ∨
          f.causesInfectiousDiseaseEpidemic = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art409Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art409_elements_negated_iff (f : InfectiousDiseaseSupervisionNegligenceFacts) :
    art409Elements.expected f = .negated ↔
      (f.healthAdministrationStaffGrosslyNegligent = .negated ∨
        (f.causesInfectiousDiseaseSpread = .negated ∧
          f.causesInfectiousDiseaseEpidemic = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art409Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art409_elements_edges :
    art409Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art409Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art409Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art409Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art409Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art409Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art409Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art409Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第409条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure InfectiousDiseaseSupervisionNegligenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art409FixedTermBounds :
    LegalModel (InfectiousDiseaseSupervisionNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 409 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第409条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第409条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第409条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art409_fixed_term_bounds_iff (f : InfectiousDiseaseSupervisionNegligenceFixedTermFacts) :
    art409FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art409FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art409_fixed_term_bounds_negated_iff
    (f : InfectiousDiseaseSupervisionNegligenceFixedTermFacts) :
    art409FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art409FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art409_fixed_term_bounds_edges :
    art409FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art409FixedTermBounds.expected ⟨6⟩ = .established ∧
    art409FixedTermBounds.expected ⟨36⟩ = .established ∧
    art409FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art409Elements.reading.source.provision.article.base,
        art409Elements.reading.source.provision.paragraph),
      (art409FixedTermBounds.reading.source.provision.article.base,
        art409FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(409, "1"), (409, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art409FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalInfectiousDiseaseSupervisionNegligence
