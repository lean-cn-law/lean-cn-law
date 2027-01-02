import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十二条之一：隐匿、故意销毁会计凭证、会计帐簿、财务会计报告罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十二条之一：

隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度 → 罚金幅度 → 单位犯罪」核验第162条之一：
第一款构成要件：隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告 ∧ 情节严重；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月）；拘役不在本模型；
罚金幅度依第99条核定（并处或者单处二万元以上二十万元以下 = 20,000–200,000 元，含本数）；
第二款：单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款的规定处罚。

本模块不认定立法缺陷。“隐匿或者故意销毁”“依法应当保存的会计凭证、会计帐簿、财务会计报告”“情节严重”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAccountingDocuments

open CnLaw CnLaw.Organization

/-! ## 一、第162条之一第一款：构成要件 -/

@[legal_model] structure AccountingDocumentsFacts where
  /-- 隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告。 -/
  concealsOrIntentionallyDestroysDocuments : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162_1Elements :
    LegalModel (AccountingDocumentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 1) "1"
       "隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。"
     methods := [.literal]
     conclusion := "隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告 ∧ 情节严重的，第162条之一隐匿、故意销毁会计凭证、会计帐簿、财务会计报告罪构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第162条之一第一款的构成要件：“隐匿或者故意销毁”“依法应当保存的会计凭证、会计帐簿、财务会计报告”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，是否情节严重。"] },
   fun f => f.concealsOrIntentionallyDestroysDocuments.and f.seriousCircumstances⟩

theorem art162_1_elements_iff (f : AccountingDocumentsFacts) :
    art162_1Elements.expected f = .established ↔
      f.concealsOrIntentionallyDestroysDocuments = .established ∧
        f.seriousCircumstances = .established := by
  unfold art162_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art162_1_elements_negated_iff (f : AccountingDocumentsFacts) :
    art162_1Elements.expected f = .negated ↔
      f.concealsOrIntentionallyDestroysDocuments = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art162_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art162_1_elements_edges :
    art162_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art162_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art162_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art162_1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第162条之一第一款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure AccountingDocsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162_1FixedTermBounds :
    LegalModel (AccountingDocsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 1) "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第162条之一五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条之一“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第162条之一有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art162_1_fixed_term_bounds_iff (f : AccountingDocsFixedTermFacts) :
    art162_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art162_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_1_fixed_term_bounds_negated_iff (f : AccountingDocsFixedTermFacts) :
    art162_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art162_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_1_fixed_term_bounds_edges :
    art162_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art162_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art162_1FixedTermBounds.expected ⟨60⟩ = .established ∧
    art162_1FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第162条之一第一款罚金幅度：二万元以上二十万元以下（第99条） -/

@[legal_model] structure AccountingDocsFineFacts where
  /-- 拟判处的罚金数额（元）。 -/
  fineYuan : Nat
  deriving DecidableEq, Repr

@[legal_model] def art162_1FineBounds :
    LegalModel (AccountingDocsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 1) "1"
       "并处或者单处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第162条之一罚金数额须在 20,000 元至 200,000 元之间（二万元以上二十万元以下，含本数）。"
     scopeNote := "只核第162条之一罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000))⟩

theorem art162_1_fine_bounds_iff (f : AccountingDocsFineFacts) :
    art162_1FineBounds.expected f = .established ↔
      20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000 := by
  unfold art162_1FineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art162_1_fine_bounds_negated_iff (f : AccountingDocsFineFacts) :
    art162_1FineBounds.expected f = .negated ↔
      f.fineYuan < 20_000 ∨ 200_000 < f.fineYuan := by
  unfold art162_1FineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art162_1_fine_bounds_edges :
    art162_1FineBounds.expected ⟨19_999⟩ = .negated ∧
    art162_1FineBounds.expected ⟨20_000⟩ = .established ∧
    art162_1FineBounds.expected ⟨200_000⟩ = .established ∧
    art162_1FineBounds.expected ⟨200_001⟩ = .negated := by
  decide

/-! ## 四、第162条之一第二款：单位犯罪 -/

@[legal_model] structure AccountingDocsUnitFacts where
  /-- 单位犯前款罪。 -/
  unitCommitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art162_1UnitCrime :
    LegalModel (AccountingDocsUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 162 1) "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯前款罪的，第162条之一第二款对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚；否则不适用。"
     scopeNote := "只核第162条之一第二款单位犯罪的适用对象：“单位”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位犯前款罪。"] },
   fun f => f.unitCommitsCrime⟩

theorem art162_1_unit_crime_iff (f : AccountingDocsUnitFacts) :
    art162_1UnitCrime.expected f = .established ↔
      f.unitCommitsCrime = .established := by
  unfold art162_1UnitCrime
  rfl

theorem art162_1_unit_crime_negated_iff (f : AccountingDocsUnitFacts) :
    art162_1UnitCrime.expected f = .negated ↔
      f.unitCommitsCrime = .negated := by
  unfold art162_1UnitCrime
  rfl

theorem art162_1_unit_crime_edges :
    art162_1UnitCrime.expected ⟨.established⟩ = .established ∧
    art162_1UnitCrime.expected ⟨.negated⟩ = .negated ∧
    art162_1UnitCrime.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art162_1Elements.reading.source.provision.article,
        art162_1Elements.reading.source.provision.paragraph),
      (art162_1FixedTermBounds.reading.source.provision.article,
        art162_1FixedTermBounds.reading.source.provision.paragraph),
      (art162_1FineBounds.reading.source.provision.article,
        art162_1FineBounds.reading.source.provision.paragraph),
      (art162_1UnitCrime.reading.source.provision.article,
        art162_1UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 162 1 : ArticleId), "1"), ((.inserted 162 1 : ArticleId), "1"),
       ((.inserted 162 1 : ArticleId), "1"), ((.inserted 162 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art162_1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art162_1FineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalAccountingDocuments
