import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零五条：徇私舞弊发售发票、抵扣税款、出口退税罪、违法提供出口退税凭证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零五条（两款）：

第一款：税务机关的工作人员违反法律、行政法规的规定，在办理发售发票、抵扣税款、出口退税工作中，徇私舞弊，致使国家利益遭受重大损失的，处五年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处五年以上有期徒刑。
第二款：其他国家机关工作人员违反国家规定，在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中，徇私舞弊，致使国家利益遭受重大损失的，依照前款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」分别核验第405条两款：
第1款构成要件为“税务机关的工作人员违反法律、行政法规的规定 ∧ 在办理发售发票、抵扣税款、出口退税工作中徇私舞弊 ∧ 致使国家利益遭受重大损失”；
第2款构成要件为“其他国家机关工作人员违反国家规定 ∧ 在提供出口退税凭证的工作中徇私舞弊 ∧ 致使国家利益遭受重大损失”，依照前款（第1款）的规定处罚；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上依第45条上限十五年 = 60 至 180 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“税务机关的工作人员”“其他国家机关工作人员”“徇私舞弊”“发售发票、抵扣税款、出口退税工作”
“出口退税凭证”“重大损失”“特别重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTaxInvoiceRebateMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第405条第1款：徇私舞弊发售发票、抵扣税款、出口退税罪的构成要件 -/

@[legal_model] structure TaxInvoiceRebateMalpracticeFacts where
  /-- 税务机关的工作人员违反法律、行政法规的规定。 -/
  violatesLawsAndAdministrativeRegulations : FactStatus
  /-- 在办理发售发票、抵扣税款、出口退税工作中徇私舞弊。 -/
  engagesInFavoritismInTaxAdministrationWork : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art405Para1Elements :
    LegalModel (TaxInvoiceRebateMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
       "税务机关的工作人员违反法律、行政法规的规定，在办理发售发票、抵扣税款、出口退税工作中，徇私舞弊，致使国家利益遭受重大损失的，处五年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "税务机关的工作人员违反法律、行政法规的规定 ∧ 在办理发售发票、抵扣税款、出口退税工作中徇私舞弊 ∧ 致使国家利益遭受重大损失的，第405条第1款徇私舞弊发售发票、抵扣税款、出口退税罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第405条第1款的构成要件：“税务机关的工作人员”“徇私舞弊”“发售发票、抵扣税款、出口退税工作”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否税务机关工作人员违反法律、行政法规的规定，是否在办理发售发票、抵扣税款、出口退税工作中徇私舞弊，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (f.violatesLawsAndAdministrativeRegulations.and
       f.engagesInFavoritismInTaxAdministrationWork).and f.causesMajorLossToStateInterests⟩

theorem art405_para1_elements_iff (f : TaxInvoiceRebateMalpracticeFacts) :
    art405Para1Elements.expected f = .established ↔
      (f.violatesLawsAndAdministrativeRegulations = .established ∧
        f.engagesInFavoritismInTaxAdministrationWork = .established ∧
          f.causesMajorLossToStateInterests = .established) := by
  unfold art405Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art405_para1_elements_negated_iff (f : TaxInvoiceRebateMalpracticeFacts) :
    art405Para1Elements.expected f = .negated ↔
      (f.violatesLawsAndAdministrativeRegulations = .negated ∨
        f.engagesInFavoritismInTaxAdministrationWork = .negated ∨
          f.causesMajorLossToStateInterests = .negated) := by
  unfold art405Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art405_para1_elements_edges :
    art405Para1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art405Para1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art405Para1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art405Para1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art405Para1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art405Para1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第405条第1款两档法定刑：基本档与造成特别重大损失档 -/

@[legal_model] structure TaxInvoiceRebatePenaltyFacts where
  /-- 第405条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使国家利益遭受特别重大损失。 -/
  causesEspeciallyMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第405条第1款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“致使国家利益遭受特别重大损失的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art405PenaltyTiers :
    LegalModel (TaxInvoiceRebatePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
       "致使国家利益遭受特别重大损失的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第405条第1款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定致使国家利益遭受特别重大损失的，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使国家利益遭受特别重大损失的，处五年以下有期徒刑或者拘役；构成要件成立且致使国家利益遭受特别重大损失的，处五年以上有期徒刑。"
     scopeNote := "只核第405条第1款的基本档与特别重大损失档选择；“特别重大损失”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第405条第1款构成要件是否成立，是否致使国家利益遭受特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests)⟩

theorem art405_penalty_tiers_iff (f : TaxInvoiceRebatePenaltyFacts) :
    ((art405PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .negated) ∧
    ((art405PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .established) := by
  unfold art405PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art405_penalty_tiers_negated_iff (f : TaxInvoiceRebatePenaltyFacts) :
    ((art405PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .established) ∧
    ((art405PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .negated) := by
  unfold art405PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art405_penalty_tiers_exclusive (f : TaxInvoiceRebatePenaltyFacts) :
    ¬ ((art405PenaltyTiers.expected f).1 = .established ∧
        (art405PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art405_penalty_tiers_edges :
    (art405PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art405PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art405PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art405PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art405PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art405PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art405PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art405PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第405条第1款有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure TaxInvoiceRebateFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art405BasicFixedTermBounds :
    LegalModel (TaxInvoiceRebateFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第405条第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第405条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第405条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art405_basic_fixed_term_bounds_iff (f : TaxInvoiceRebateFixedTermFacts) :
    art405BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art405BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art405_basic_fixed_term_bounds_negated_iff (f : TaxInvoiceRebateFixedTermFacts) :
    art405BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art405BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art405_basic_fixed_term_bounds_edges :
    art405BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art405BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art405BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art405BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art405AggravatedFixedTermBounds :
    LegalModel (TaxInvoiceRebateFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
       "致使国家利益遭受特别重大损失的，处五年以上有期徒刑"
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
     conclusion := "第405条第1款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第405条第1款加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art405_aggravated_fixed_term_bounds_iff (f : TaxInvoiceRebateFixedTermFacts) :
    art405AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art405AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art405_aggravated_fixed_term_bounds_negated_iff (f : TaxInvoiceRebateFixedTermFacts) :
    art405AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art405AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art405_aggravated_fixed_term_bounds_edges :
    art405AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art405AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art405AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art405AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第405条第2款：违法提供出口退税凭证罪的构成要件 -/

@[legal_model] structure ExportTaxRebateCertificateFacts where
  /-- 其他国家机关工作人员违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中徇私舞弊。 -/
  engagesInFavoritismInExportRebateCertificateWork : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art405Para2Elements :
    LegalModel (ExportTaxRebateCertificateFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "2"
       "其他国家机关工作人员违反国家规定，在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中，徇私舞弊，致使国家利益遭受重大损失的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "其他国家机关工作人员违反国家规定 ∧ 在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中徇私舞弊 ∧ 致使国家利益遭受重大损失的，第405条第2款违法提供出口退税凭证罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第405条第2款的构成要件：“其他国家机关工作人员”“国家规定”“出口退税凭证”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为其他国家机关工作人员并违反国家规定，是否在提供出口退税凭证的工作中徇私舞弊，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (f.violatesStateRegulations.and
       f.engagesInFavoritismInExportRebateCertificateWork).and
       f.causesMajorLossToStateInterests⟩

theorem art405_para2_elements_iff (f : ExportTaxRebateCertificateFacts) :
    art405Para2Elements.expected f = .established ↔
      (f.violatesStateRegulations = .established ∧
        f.engagesInFavoritismInExportRebateCertificateWork = .established ∧
          f.causesMajorLossToStateInterests = .established) := by
  unfold art405Para2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art405_para2_elements_negated_iff (f : ExportTaxRebateCertificateFacts) :
    art405Para2Elements.expected f = .negated ↔
      (f.violatesStateRegulations = .negated ∨
        f.engagesInFavoritismInExportRebateCertificateWork = .negated ∨
          f.causesMajorLossToStateInterests = .negated) := by
  unfold art405Para2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art405_para2_elements_edges :
    art405Para2Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art405Para2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art405Para2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art405Para2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art405Para2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art405Para2Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 五、第405条第2款有期徒刑幅度：依照前款（第1款）基本档 6–60 月（第45条、第99条） -/

@[legal_model] structure ExportTaxRebateCertificateFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art405Para2FixedTermBounds :
    LegalModel (ExportTaxRebateCertificateFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "2"
       "其他国家机关工作人员违反国家规定，在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中，徇私舞弊，致使国家利益遭受重大损失的，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 405 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第405条第2款明定依照前款（第1款）的规定处罚；本模型只核对应第1款基本档“五年以下有期徒刑或者拘役”的五年以下幅度，第1款特别重大损失档不在本模型。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第405条第2款依照前款（第1款）规定处罚：对应第1款基本档“五年以下有期徒刑或者拘役”的宣告刑月数须在 6 至 60 个月之间（含本数）；第1款特别重大损失档不在本模型。"
     scopeNote := "只核第405条第2款依前款处罚中对应第1款基本档的五年以下有期徒刑闭区间（第45条六个月下限、第99条以下包括本数）；第1款特别重大损失档与拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art405_para2_fixed_term_bounds_iff (f : ExportTaxRebateCertificateFixedTermFacts) :
    art405Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art405Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art405_para2_fixed_term_bounds_negated_iff (f : ExportTaxRebateCertificateFixedTermFacts) :
    art405Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art405Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art405_para2_fixed_term_bounds_edges :
    art405Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art405Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art405Para2FixedTermBounds.expected ⟨60⟩ = .established ∧
    art405Para2FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art405Para1Elements.reading.source.provision.article.base,
        art405Para1Elements.reading.source.provision.paragraph),
      (art405PenaltyTiers.reading.source.provision.article.base,
        art405PenaltyTiers.reading.source.provision.paragraph),
      (art405BasicFixedTermBounds.reading.source.provision.article.base,
        art405BasicFixedTermBounds.reading.source.provision.paragraph),
      (art405AggravatedFixedTermBounds.reading.source.provision.article.base,
        art405AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art405Para2Elements.reading.source.provision.article.base,
        art405Para2Elements.reading.source.provision.paragraph),
      (art405Para2FixedTermBounds.reading.source.provision.article.base,
        art405Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(405, "1"), (405, "1"), (405, "1"), (405, "1"), (405, "2"), (405, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art405BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art405AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art405Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [405, 45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art405PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [405] := rfl

end CnLaw.Semantics.CriminalTaxInvoiceRebateMalpractice
