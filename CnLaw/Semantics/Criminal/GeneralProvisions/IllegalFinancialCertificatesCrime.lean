import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十八条：违规出具金融票证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十八条：

第一款：银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。

第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第188条：
构成要件为“银行或者其他金融机构的工作人员 ∧ 违反规定为他人出具信用证或者其他保函、票据、存单、资信证明（聚合条文明列的票证类别） ∧ 情节严重”；
法定刑分基本档与情节特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上有期徒刑依第45条上限十五年 = 60 至 180 个月）。拘役不在本模型；
第二款单位犯罪不在本模型。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“违反规定”“信用证或者其他保函、票据、存单、资信证明”“情节严重”“情节特别严重”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalFinancialCertificates

open CnLaw CnLaw.Organization

/-! ## 一、第188条第一款：违规出具金融票证罪的构成要件 -/

@[legal_model] structure IllegalFinancialCertificatesFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  isBankOrFinancialInstitutionEmployee : FactStatus
  /-- 违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明（聚合条文明列的票证类别）。 -/
  violatesRulesByIssuingCertificates : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art188Elements :
    LegalModel (IllegalFinancialCertificatesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员 ∧ 违反规定为他人出具信用证或者其他保函、票据、存单、资信证明 ∧ 情节严重的，第188条第一款违规出具金融票证罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第188条第一款的构成要件：“银行或者其他金融机构的工作人员”“违反规定”“信用证或者其他保函、票据、存单、资信证明”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否违反规定为他人出具信用证或者其他保函、票据、存单、资信证明，是否情节严重。"] },
   fun f =>
     (f.isBankOrFinancialInstitutionEmployee.and f.violatesRulesByIssuingCertificates).and
       f.seriousCircumstances⟩

theorem art188_elements_iff (f : IllegalFinancialCertificatesFacts) :
    art188Elements.expected f = .established ↔
      (f.isBankOrFinancialInstitutionEmployee = .established ∧
        f.violatesRulesByIssuingCertificates = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art188Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art188_elements_negated_iff (f : IllegalFinancialCertificatesFacts) :
    art188Elements.expected f = .negated ↔
      (f.isBankOrFinancialInstitutionEmployee = .negated ∨
        f.violatesRulesByIssuingCertificates = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art188Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art188_elements_edges :
    art188Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art188Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art188Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art188Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art188Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art188Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第188条第一款两档法定刑：基本档与情节特别严重档 -/

@[legal_model] structure IllegalFinancialCertificatesPenaltyFacts where
  /-- 第188条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第188条第一款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“情节特别严重的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art188PenaltyTiers :
    LegalModel (IllegalFinancialCertificatesPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "情节特别严重的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第188条第一款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定情节特别严重的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达特别严重的，处五年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处五年以上有期徒刑。"
     scopeNote := "只核第188条第一款基本档与情节特别严重档的选择；“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     externalFacts := ["第188条第一款构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art188_penalty_tiers_iff (f : IllegalFinancialCertificatesPenaltyFacts) :
    ((art188PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art188PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art188PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art188_penalty_tiers_negated_iff (f : IllegalFinancialCertificatesPenaltyFacts) :
    ((art188PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art188PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art188PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art188_penalty_tiers_exclusive (f : IllegalFinancialCertificatesPenaltyFacts) :
    ¬ ((art188PenaltyTiers.expected f).1 = .established ∧
        (art188PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art188_penalty_tiers_edges :
    (art188PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art188PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art188PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art188PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art188PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第188条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure IllegalFinancialCertificatesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art188BasicFixedTermBounds :
    LegalModel (IllegalFinancialCertificatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第188条第一款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第188条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第188条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art188_basic_fixed_term_bounds_iff (f : IllegalFinancialCertificatesFixedTermFacts) :
    art188BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art188BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art188_basic_fixed_term_bounds_negated_iff (f : IllegalFinancialCertificatesFixedTermFacts) :
    art188BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art188BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art188_basic_fixed_term_bounds_edges :
    art188BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art188BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art188BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art188BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art188AggravatedFixedTermBounds :
    LegalModel (IllegalFinancialCertificatesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第188条第一款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第188条第一款加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art188_aggravated_fixed_term_bounds_iff (f : IllegalFinancialCertificatesFixedTermFacts) :
    art188AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art188AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art188_aggravated_fixed_term_bounds_negated_iff
    (f : IllegalFinancialCertificatesFixedTermFacts) :
    art188AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art188AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art188_aggravated_fixed_term_bounds_edges :
    art188AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art188AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art188AggravatedFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art188AggravatedFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art188Elements.reading.source.provision.article.base,
        art188Elements.reading.source.provision.paragraph),
      (art188PenaltyTiers.reading.source.provision.article.base,
        art188PenaltyTiers.reading.source.provision.paragraph),
      (art188BasicFixedTermBounds.reading.source.provision.article.base,
        art188BasicFixedTermBounds.reading.source.provision.paragraph),
      (art188AggravatedFixedTermBounds.reading.source.provision.article.base,
        art188AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(188, "1"), (188, "1"), (188, "1"), (188, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art188BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art188AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第一款基本档）。
example : art188PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [188] := rfl

end CnLaw.Semantics.CriminalIllegalFinancialCertificates
