import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十二条之二：虚假破产罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十二条之二：

公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产，实施虚假破产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

本模块按「构成要件 → 有期徒刑幅度 → 罚金幅度」核验第162条之二：
构成要件：公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产 ∧ 实施虚假破产 ∧ 严重损害债权人或者其他人利益；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月）；拘役不在本模型；
罚金幅度依第99条核定（并处或者单处二万元以上二十万元以下 = 20,000–200,000 元，含本数）。

本模块不认定立法缺陷。“隐匿财产、承担虚构的债务或者以其他方法转移、处分财产”“虚假破产”“严重损害债权人或者其他人利益”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFalseBankruptcy

open CnLaw CnLaw.Organization

/-! ## 一、第162条之二：构成要件 -/

@[legal_model] structure FalseBankruptcyFacts where
  /-- 公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产。 -/
  transfersOrDisposesPropertyByStatutoryMeans : FactStatus
  /-- 实施虚假破产。 -/
  implementsFalseBankruptcy : FactStatus
  /-- 严重损害债权人或者其他人利益。 -/
  seriouslyHarmsCreditorsOrOthersInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162_2Elements :
    LegalModel (FalseBankruptcyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 2) "1"
       "公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产，实施虚假破产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。"
     methods := [.literal]
     conclusion := "公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产 ∧ 实施虚假破产 ∧ 严重损害债权人或者其他人利益的，第162条之二虚假破产罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第162条之二的构成要件：“隐匿财产、承担虚构的债务或者以其他方法转移、处分财产”“虚假破产”“严重损害债权人或者其他人利益”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产，是否实施虚假破产，是否严重损害债权人或者其他人利益。"] },
   fun f =>
     (f.transfersOrDisposesPropertyByStatutoryMeans.and f.implementsFalseBankruptcy).and
       f.seriouslyHarmsCreditorsOrOthersInterests⟩

theorem art162_2_elements_iff (f : FalseBankruptcyFacts) :
    art162_2Elements.expected f = .established ↔
      (f.transfersOrDisposesPropertyByStatutoryMeans = .established ∧
        f.implementsFalseBankruptcy = .established ∧
        f.seriouslyHarmsCreditorsOrOthersInterests = .established) := by
  unfold art162_2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art162_2_elements_negated_iff (f : FalseBankruptcyFacts) :
    art162_2Elements.expected f = .negated ↔
      (f.transfersOrDisposesPropertyByStatutoryMeans = .negated ∨
        f.implementsFalseBankruptcy = .negated ∨
        f.seriouslyHarmsCreditorsOrOthersInterests = .negated) := by
  unfold art162_2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art162_2_elements_edges :
    art162_2Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art162_2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art162_2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art162_2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art162_2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art162_2Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第162条之二有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure FalseBankruptcyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162_2FixedTermBounds :
    LegalModel (FalseBankruptcyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 2) "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第162条之二五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条之二“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第162条之二有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art162_2_fixed_term_bounds_iff (f : FalseBankruptcyFixedTermFacts) :
    art162_2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art162_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_2_fixed_term_bounds_negated_iff (f : FalseBankruptcyFixedTermFacts) :
    art162_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art162_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_2_fixed_term_bounds_edges :
    art162_2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art162_2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art162_2FixedTermBounds.expected ⟨60⟩ = .established ∧
    art162_2FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第162条之二罚金幅度：二万元以上二十万元以下（第99条） -/

@[legal_model] structure FalseBankruptcyFineFacts where
  /-- 拟判处的罚金数额（元）。 -/
  fineYuan : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162_2FineBounds :
    LegalModel (FalseBankruptcyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 2) "1"
       "并处或者单处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条之二罚金数额须在 20,000 元至 200,000 元之间（二万元以上二十万元以下，含本数）。"
     scopeNote := "只核第162条之二罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000))⟩

theorem art162_2_fine_bounds_iff (f : FalseBankruptcyFineFacts) :
    art162_2FineBounds.expected f = .established ↔
      20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000 := by
  unfold art162_2FineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_2_fine_bounds_negated_iff (f : FalseBankruptcyFineFacts) :
    art162_2FineBounds.expected f = .negated ↔
      f.fineYuan < 20_000 ∨ 200_000 < f.fineYuan := by
  unfold art162_2FineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_2_fine_bounds_edges :
    art162_2FineBounds.expected ⟨19_999⟩ = .negated ∧
    art162_2FineBounds.expected ⟨20_000⟩ = .established ∧
    art162_2FineBounds.expected ⟨200_000⟩ = .established ∧
    art162_2FineBounds.expected ⟨200_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art162_2Elements.reading.source.provision.article,
        art162_2Elements.reading.source.provision.paragraph),
      (art162_2FixedTermBounds.reading.source.provision.article,
        art162_2FixedTermBounds.reading.source.provision.paragraph),
      (art162_2FineBounds.reading.source.provision.article,
        art162_2FineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 162 2 : ArticleId), "1"), ((.inserted 162 2 : ArticleId), "1"),
       ((.inserted 162 2 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art162_2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art162_2FineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalFalseBankruptcy
