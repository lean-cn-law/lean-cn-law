import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百三十条：逃避商检罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百三十条：

违反进出口商品检验法的规定，逃避商品检验，将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第230条：
构成要件为“违反进出口商品检验法的规定 ∧ 逃避商品检验 ∧ （将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口） ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役、罚金不在本模型。

本模块不认定立法缺陷。“违反进出口商品检验法的规定”“逃避商品检验”“必须经商检机构检验的进口/出口商品”“擅自销售、使用/擅自出口”“情节严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEvadingCommodityInspection

open CnLaw CnLaw.Organization

/-! ## 一、第230条：逃避商检罪的构成要件 -/

@[legal_model] structure EvadingCommodityInspectionFacts where
  /-- 违反进出口商品检验法的规定。 -/
  violatesInspectionLaw : FactStatus
  /-- 逃避商品检验。 -/
  evadesCommodityInspection : FactStatus
  /-- 将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口。 -/
  conductsUninspectedImportSaleOrUseOrExport : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art230Elements :
    LegalModel (EvadingCommodityInspectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 230 "1"
       "违反进出口商品检验法的规定，逃避商品检验，将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "违反进出口商品检验法的规定 ∧ 逃避商品检验 ∧ （未经检验擅自销售、使用进口商品或者未经检验合格擅自出口出口商品） ∧ 情节严重的，第230条逃避商检罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第230条的构成要件：“违反进出口商品检验法的规定”“逃避商品检验”“必须经商检机构检验的进口/出口商品”“擅自销售、使用/擅自出口”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反进出口商品检验法的规定，是否逃避商品检验，是否未经检验擅自销售、使用进口商品或者未经检验合格擅自出口出口商品，是否情节严重。"] },
   fun f =>
     ((f.violatesInspectionLaw.and f.evadesCommodityInspection).and
        f.conductsUninspectedImportSaleOrUseOrExport).and
       f.seriousCircumstances⟩

theorem art230_elements_iff (f : EvadingCommodityInspectionFacts) :
    art230Elements.expected f = .established ↔
      (f.violatesInspectionLaw = .established ∧
        f.evadesCommodityInspection = .established ∧
        f.conductsUninspectedImportSaleOrUseOrExport = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art230Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art230_elements_negated_iff (f : EvadingCommodityInspectionFacts) :
    art230Elements.expected f = .negated ↔
      (f.violatesInspectionLaw = .negated ∨
        f.evadesCommodityInspection = .negated ∨
        f.conductsUninspectedImportSaleOrUseOrExport = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art230Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art230_elements_edges :
    art230Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art230Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art230Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art230Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art230Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art230Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art230Elements.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第230条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure EvadingCommodityInspectionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art230FixedTermBounds :
    LegalModel (EvadingCommodityInspectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 230 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第230条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第230条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第230条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art230_fixed_term_bounds_iff (f : EvadingCommodityInspectionFixedTermFacts) :
    art230FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art230FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art230_fixed_term_bounds_negated_iff (f : EvadingCommodityInspectionFixedTermFacts) :
    art230FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art230FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art230_fixed_term_bounds_edges :
    art230FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art230FixedTermBounds.expected ⟨6⟩ = .established ∧
    art230FixedTermBounds.expected ⟨36⟩ = .established ∧
    art230FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art230Elements.reading.source.provision.article.base,
        art230Elements.reading.source.provision.paragraph),
      (art230FixedTermBounds.reading.source.provision.article.base,
        art230FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(230, "1"), (230, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art230FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalEvadingCommodityInspection
