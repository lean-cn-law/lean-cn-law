import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十七条：伪造、变造金融票证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十七条：有下列情形之一，伪造、变造金融票证的，处五年以下有期徒刑或者拘役，
并处或者单处二万元以上二十万元以下罚金；情节严重的，处五年以上十年以下有期徒刑，
并处五万元以上五十万元以下罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，
并处五万元以上五十万元以下罚金或者没收财产：
（一）伪造、变造汇票、本票、支票的；
（二）伪造、变造委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的；
（三）伪造、变造信用证或者附随的单据、文件的；
（四）伪造信用卡的。
单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照前款的规定处罚。

本模块按「第177条第1款四项情形（第一至第四项）三值强 Kleene 析取 → 三档法定刑 →
三档有期徒刑幅度 → 三档罚金幅度 → 第2款单位犯罪转致」核验第177条：
四项情形任一成立（三值强 Kleene 析取）即构成要件成立，四项均否定方为否定；
三档法定刑按情节特别严重优先于情节严重、情节严重优先于基本档排他划分，三档互斥；
基本档“五年以下有期徒刑或者拘役”有期徒刑部分为 6–60 个月，情节严重档“五年以上十年以下”为
60–120 个月，情节特别严重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分为 120–180 个月
（第45条、第99条；无期徒刑不在本模型）；
基本档罚金“并处或者单处二万元以上二十万元以下”（2_000_000–20_000_000 分），
情节严重档与情节特别严重档罚金“并处五万元以上五十万元以下”（5_000_000–50_000_000 分，
特别严重档另有“或者没收财产”），以整数分精确表示。

本模块不认定立法缺陷。“汇票、本票、支票”“委托收款凭证、汇款凭证、银行存单等其他银行结算凭证”
“信用证或者附随的单据、文件”“信用卡”“情节严重”“情节特别严重”“单位”“直接负责的主管人员
和其他直接责任人员”的认定，拘役、无期徒刑、没收财产、罚金的具体适用、“并处或者单处”的裁量、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFinancialInstruments

open CnLaw CnLaw.Organization

/-! ## 一、第177条第1款：四项情形的构成要件 -/

@[legal_model] structure FinancialInstrumentsFacts where
  /-- 第（一）项：伪造、变造汇票、本票、支票。 -/
  forgesOrAltersBillCheque : FactStatus
  /-- 第（二）项：伪造、变造委托收款凭证、汇款凭证、银行存单等其他银行结算凭证。 -/
  forgesOrAltersBankSettlementVoucher : FactStatus
  /-- 第（三）项：伪造、变造信用证或者附随的单据、文件。 -/
  forgesOrAltersLetterOfCreditDocs : FactStatus
  /-- 第（四）项：伪造信用卡。 -/
  forgesCreditCard : FactStatus
  deriving DecidableEq, Repr

/-- 第177条第1款第（一）至（四）项情形的三值强 Kleene 析取：任一项成立即成立，
四项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第177条第1款第（一）至（四）项情形的三值析取辅助函数"]
def art177AnyItem (f : FinancialInstrumentsFacts) : FactStatus :=
  ((f.forgesOrAltersBillCheque.or f.forgesOrAltersBankSettlementVoucher).or
      f.forgesOrAltersLetterOfCreditDocs).or f.forgesCreditCard

theorem art177_any_item_established_iff (f : FinancialInstrumentsFacts) :
    art177AnyItem f = .established ↔
      f.forgesOrAltersBillCheque = .established ∨
        f.forgesOrAltersBankSettlementVoucher = .established ∨
          f.forgesOrAltersLetterOfCreditDocs = .established ∨
            f.forgesCreditCard = .established := by
  unfold art177AnyItem
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art177_any_item_negated_iff (f : FinancialInstrumentsFacts) :
    art177AnyItem f = .negated ↔
      f.forgesOrAltersBillCheque = .negated ∧
        f.forgesOrAltersBankSettlementVoucher = .negated ∧
          f.forgesOrAltersLetterOfCreditDocs = .negated ∧
            f.forgesCreditCard = .negated := by
  unfold art177AnyItem
  simp only [FactStatus.or_eq_negated_iff]
  grind

@[legal_model] def art177Elements :
    LegalModel (FinancialInstrumentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "有下列情形之一，伪造、变造金融票证的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal]
     conclusion := "第177条第1款第（一）至（四）项情形之一成立（三值强 Kleene 析取：任一项成立即成立，四项均否定方为否定，其余为未定）的，第177条伪造、变造金融票证罪构成要件成立；四项均不成立的不成立。"
     scopeNote := "只核第177条第1款四项情形之构成要件：第（一）项伪造、变造汇票、本票、支票；第（二）项伪造、变造委托收款凭证、汇款凭证、银行存单等其他银行结算凭证；第（三）项伪造、变造信用证或者附随的单据、文件；第（四）项伪造信用卡；“伪造”“变造”及各票证、凭证、单据、文件的认定由外部事实或有权解释核定。"
     externalFacts := ["第（一）至（四）项各情形是否成立。"] },
   fun f => art177AnyItem f⟩

theorem art177_elements_iff (f : FinancialInstrumentsFacts) :
    art177Elements.expected f = .established ↔
      f.forgesOrAltersBillCheque = .established ∨
        f.forgesOrAltersBankSettlementVoucher = .established ∨
          f.forgesOrAltersLetterOfCreditDocs = .established ∨
            f.forgesCreditCard = .established := by
  unfold art177Elements
  simp only [art177AnyItem, FactStatus.or_eq_established_iff]
  grind

theorem art177_elements_negated_iff (f : FinancialInstrumentsFacts) :
    art177Elements.expected f = .negated ↔
      f.forgesOrAltersBillCheque = .negated ∧
        f.forgesOrAltersBankSettlementVoucher = .negated ∧
          f.forgesOrAltersLetterOfCreditDocs = .negated ∧
            f.forgesCreditCard = .negated := by
  unfold art177Elements
  simp only [art177AnyItem, FactStatus.or_eq_negated_iff]
  grind

theorem art177_elements_edges :
    art177Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art177Elements.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art177Elements.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art177Elements.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art177Elements.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art177Elements.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art177Elements.expected ⟨.negated, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第177条第1款三档法定刑：基本档、情节严重档与情节特别严重档 -/

@[legal_model] structure Art177PenaltyFacts where
  /-- 第177条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第177条第1款三档法定刑分量：第一分量为“处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金”
基本档，第二分量为“情节严重的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”
情节严重档，第三分量为“情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产”
情节特别严重档。特别严重优先于严重，三档互斥。 -/
@[legal_model] def art177PenaltyTiers :
    LegalModel (Art177PenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "有下列情形之一，伪造、变造金融票证的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第177条第1款构成要件成立且情节严重、情节特别严重均为否定 → 基本档（五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金）；构成要件成立且情节严重成立、情节特别严重否定 → 情节严重档（五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立且情节特别严重成立 → 情节特别严重档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第177条第1款三档法定刑选择：情节特别严重优先于情节严重，三档按特别严重 → 严重 → 基本档排他划分；拘役、无期徒刑、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第177条第1款构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and (f.seriousCircumstances.not.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and (f.seriousCircumstances.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art177_penalty_tiers_iff (f : Art177PenaltyFacts) :
    ((art177PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art177PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art177PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art177PenaltyTiers
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art177_penalty_tiers_negated_iff (f : Art177PenaltyFacts) :
    ((art177PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art177PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art177PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art177PenaltyTiers
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art177_penalty_tiers_exclusive (f : Art177PenaltyFacts) :
    ¬ ((art177PenaltyTiers.expected f).1 = .established ∧
        (art177PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art177PenaltyTiers.expected f).1 = .established ∧
        (art177PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art177PenaltyTiers.expected f).2.1 = .established ∧
        (art177PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art177_penalty_tiers_edges :
    (art177PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art177PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art177PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art177PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art177PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art177PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art177PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art177PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art177PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第177条第1款三档有期徒刑幅度：基本档 6–60 月、情节严重档 60–120 月、情节特别严重档 120–180 月 -/

@[legal_model] structure Instrument177FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art177BasicFixedTermBounds :
    LegalModel (Instrument177FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第177条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第177条基本档“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第177条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art177_basic_fixed_term_bounds_iff (f : Instrument177FixedTermFacts) :
    art177BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art177BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_basic_fixed_term_bounds_negated_iff (f : Instrument177FixedTermFacts) :
    art177BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art177BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_basic_fixed_term_bounds_edges :
    art177BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art177BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art177BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art177BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art177SeriousFixedTermBounds :
    LegalModel (Instrument177FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第177条情节严重档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第177条情节严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第177条情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art177_serious_fixed_term_bounds_iff (f : Instrument177FixedTermFacts) :
    art177SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art177SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_serious_fixed_term_bounds_negated_iff (f : Instrument177FixedTermFacts) :
    art177SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art177SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_serious_fixed_term_bounds_edges :
    art177SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art177SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art177SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art177SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art177EspeciallySeriousFixedTermBounds :
    LegalModel (Instrument177FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第177条情节特别严重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分上限为十五年（180个月）；无期徒刑不在本模型。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第177条情节特别严重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分宣告刑月数须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第177条情节特别严重档“十年以上有期徒刑”的有期徒刑部分闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art177_especially_serious_fixed_term_bounds_iff (f : Instrument177FixedTermFacts) :
    art177EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art177EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_especially_serious_fixed_term_bounds_negated_iff (f : Instrument177FixedTermFacts) :
    art177EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art177EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_especially_serious_fixed_term_bounds_edges :
    art177EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art177EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art177EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art177EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第177条第1款三档罚金幅度：基本档二万元以上二十万元以下、情节严重档与情节特别严重档五万元以上五十万元以下 -/

@[legal_model] structure Instrument177FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art177BasicFineRange :
    LegalModel (Instrument177FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "并处或者单处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第177条基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第177条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art177_basic_fine_range_iff (f : Instrument177FineFacts) :
    art177BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art177BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_basic_fine_range_negated_iff (f : Instrument177FineFacts) :
    art177BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art177BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_basic_fine_range_edges :
    art177BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art177BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art177BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art177BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art177SeriousFineRange :
    LegalModel (Instrument177FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "情节严重的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     methods := [.literal]
     conclusion := "第177条情节严重档罚金须在五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第177条情节严重档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art177_serious_fine_range_iff (f : Instrument177FineFacts) :
    art177SeriousFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art177SeriousFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_serious_fine_range_negated_iff (f : Instrument177FineFacts) :
    art177SeriousFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art177SeriousFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_serious_fine_range_edges :
    art177SeriousFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art177SeriousFineRange.expected ⟨5_000_000⟩ = .established ∧
    art177SeriousFineRange.expected ⟨50_000_000⟩ = .established ∧
    art177SeriousFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

@[legal_model] def art177EspeciallySeriousFineRange :
    LegalModel (Instrument177FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第177条情节特别严重档罚金须在五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；该档“没收财产”不在本模型。"
     scopeNote := "只核第177条情节特别严重档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art177_especially_serious_fine_range_iff (f : Instrument177FineFacts) :
    art177EspeciallySeriousFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art177EspeciallySeriousFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art177_especially_serious_fine_range_negated_iff (f : Instrument177FineFacts) :
    art177EspeciallySeriousFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art177EspeciallySeriousFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art177_especially_serious_fine_range_edges :
    art177EspeciallySeriousFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art177EspeciallySeriousFineRange.expected ⟨5_000_000⟩ = .established ∧
    art177EspeciallySeriousFineRange.expected ⟨50_000_000⟩ = .established ∧
    art177EspeciallySeriousFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 五、第177条第2款：单位犯罪的双罚转致 -/

@[legal_model] structure Art177UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第177条第1款之罪。 -/
  commitsPara1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art177UnitCrime :
    LegalModel (Art177UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 177 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第177条第1款之罪的，第177条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     scopeNote := "只核第177条第2款的适用条件：单位 ∧ 犯前款罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前款处罚的具体裁量由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第177条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsPara1Crime⟩

theorem art177_unit_crime_iff (f : Art177UnitCrimeFacts) :
    art177UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsPara1Crime = .established := by
  unfold art177UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art177_unit_crime_negated_iff (f : Art177UnitCrimeFacts) :
    art177UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsPara1Crime = .negated := by
  unfold art177UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art177_unit_crime_edges :
    art177UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art177UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art177UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art177UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art177Elements.reading.source.provision.article.base,
        art177Elements.reading.source.provision.paragraph),
      (art177PenaltyTiers.reading.source.provision.article.base,
        art177PenaltyTiers.reading.source.provision.paragraph),
      (art177BasicFixedTermBounds.reading.source.provision.article.base,
        art177BasicFixedTermBounds.reading.source.provision.paragraph),
      (art177SeriousFixedTermBounds.reading.source.provision.article.base,
        art177SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art177EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art177EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art177BasicFineRange.reading.source.provision.article.base,
        art177BasicFineRange.reading.source.provision.paragraph),
      (art177SeriousFineRange.reading.source.provision.article.base,
        art177SeriousFineRange.reading.source.provision.paragraph),
      (art177EspeciallySeriousFineRange.reading.source.provision.article.base,
        art177EspeciallySeriousFineRange.reading.source.provision.paragraph),
      (art177UnitCrime.reading.source.provision.article.base,
        art177UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(177, "1"), (177, "1"), (177, "1"), (177, "1"), (177, "1"), (177, "1"), (177, "1"), (177, "1"), (177, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art177BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art177SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art177EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalFinancialInstruments
