import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十二条：妨害清算罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十二条：

公司、企业进行清算时，隐匿财产，对资产负债表或者财产清单作虚伪记载或者在未清偿债务前分配公司、企业财产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

本模块按「构成要件 → 有期徒刑幅度 → 罚金幅度」核验第162条：
构成要件为“公司、企业进行清算时 ∧ （隐匿财产，对资产负债表或者财产清单作虚伪记载 ∨ 在未清偿债务前分配公司、企业财产） ∧ 严重损害债权人或者其他人利益 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）；罚金幅度为二万元以上二十万元以下（2,000,000 分以上 20,000,000 分以下，1 元 = 100 分）。
拘役不在本模型；并处或者单处罚金的选择不在本模型。

本模块不认定立法缺陷。“公司、企业进行清算时”“隐匿财产”“虚伪记载”“未清偿债务前分配”“严重损害债权人或者其他人利益”
“直接负责的主管人员和其他直接责任人员”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLiquidatingCompanyFraud

open CnLaw CnLaw.Organization

/-! ## 一、第162条：妨害清算罪的构成要件 -/

@[legal_model] structure LiquidatingCompanyFraudFacts where
  /-- 公司、企业进行清算时。 -/
  inLiquidation : FactStatus
  /-- 隐匿财产，对资产负债表或者财产清单作虚伪记载或者在未清偿债务前分配公司、企业财产（聚合条文明列的行为方式）。 -/
  actsImpairingLiquidation : FactStatus
  /-- 严重损害债权人或者其他人利益。 -/
  seriouslyHarmsCreditorsOrOthers : FactStatus
  /-- 处罚对象为直接负责的主管人员和其他直接责任人员。 -/
  isDirectlyResponsiblePersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162Elements :
    LegalModel (LiquidatingCompanyFraudFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 162 "1"
       "公司、企业进行清算时，隐匿财产，对资产负债表或者财产清单作虚伪记载或者在未清偿债务前分配公司、企业财产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。"
     methods := [.literal]
     conclusion := "公司、企业进行清算时 ∧ 实施隐匿财产、虚伪记载或者未清偿债务前分配财产的行为 ∧ 严重损害债权人或者其他人利益 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员的，第162条妨害清算罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第162条的构成要件：“清算时”“隐匿财产、虚伪记载、未清偿债务前分配”“严重损害债权人或者其他人利益”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公司、企业进行清算时，是否实施隐匿财产、虚伪记载或者未清偿债务前分配财产的行为，是否严重损害债权人或者其他人利益，是否为直接负责的主管人员和其他直接责任人员。"] },
   fun f =>
     (((f.inLiquidation.and f.actsImpairingLiquidation).and
       f.seriouslyHarmsCreditorsOrOthers).and f.isDirectlyResponsiblePersonnel)⟩

theorem art162_elements_iff (f : LiquidatingCompanyFraudFacts) :
    art162Elements.expected f = .established ↔
      (f.inLiquidation = .established ∧
        f.actsImpairingLiquidation = .established ∧
        f.seriouslyHarmsCreditorsOrOthers = .established ∧
        f.isDirectlyResponsiblePersonnel = .established) := by
  unfold art162Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art162_elements_negated_iff (f : LiquidatingCompanyFraudFacts) :
    art162Elements.expected f = .negated ↔
      (f.inLiquidation = .negated ∨
        f.actsImpairingLiquidation = .negated ∨
        f.seriouslyHarmsCreditorsOrOthers = .negated ∨
        f.isDirectlyResponsiblePersonnel = .negated) := by
  unfold art162Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art162_elements_edges :
    art162Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art162Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art162Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art162Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art162Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art162Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art162Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第162条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure LiquidatingCompanyFraudFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162FixedTermBounds :
    LegalModel (LiquidatingCompanyFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 162 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第162条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第162条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art162_fixed_term_bounds_iff (f : LiquidatingCompanyFraudFixedTermFacts) :
    art162FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art162FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_fixed_term_bounds_negated_iff (f : LiquidatingCompanyFraudFixedTermFacts) :
    art162FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art162FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_fixed_term_bounds_edges :
    art162FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art162FixedTermBounds.expected ⟨6⟩ = .established ∧
    art162FixedTermBounds.expected ⟨60⟩ = .established ∧
    art162FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第162条罚金幅度：二万元以上二十万元以下（以分为单位） -/

@[legal_model] structure LiquidatingCompanyFraudFineFacts where
  /-- 拟判处的罚金数额（分，1 元 = 100 分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162FineBounds :
    LegalModel (LiquidatingCompanyFraudFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 162 "1"
       "并处或者单处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二万元以上二十万元以下为闭区间 2,000,000 分至 20,000,000 分（1 元 = 100 分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条罚金数额须在 2,000,000 分至 20,000,000 分之间（二万元以上二十万元以下，含本数，1 元 = 100 分）。"
     scopeNote := "只核第162条罚金的闭区间（第99条以上以下包括本数）；并处或者单处罚金的选择与缴纳强制措施不在本模型。"
     assumptions := ["1 元 = 100 分。"]
     externalFacts := ["法院拟判处的罚金数额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art162_fine_bounds_iff (f : LiquidatingCompanyFraudFineFacts) :
    art162FineBounds.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art162FineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_fine_bounds_negated_iff (f : LiquidatingCompanyFraudFineFacts) :
    art162FineBounds.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art162FineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_fine_bounds_edges :
    art162FineBounds.expected ⟨1_999_999⟩ = .negated ∧
    art162FineBounds.expected ⟨2_000_000⟩ = .established ∧
    art162FineBounds.expected ⟨20_000_000⟩ = .established ∧
    art162FineBounds.expected ⟨20_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art162Elements.reading.source.provision.article.base,
        art162Elements.reading.source.provision.paragraph),
      (art162FixedTermBounds.reading.source.provision.article.base,
        art162FixedTermBounds.reading.source.provision.paragraph),
      (art162FineBounds.reading.source.provision.article.base,
        art162FineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(162, "1"), (162, "1"), (162, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art162FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art162FineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalLiquidatingCompanyFraud
