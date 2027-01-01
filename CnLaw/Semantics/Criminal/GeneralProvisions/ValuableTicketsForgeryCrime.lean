import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十七条：伪造、倒卖伪造的有价票证罪与倒卖车票、船票罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百二十七条：

第一款：伪造或者倒卖伪造的车票、船票、邮票或者其他有价票证，数额较大的，处二年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金；数额巨大的，处二年以上七年以下有期徒刑，并处票证价额一倍以上五倍以下罚金。

第二款：倒卖车票、船票，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金倍数幅度」核验第227条：
第一款构成要件为“伪造或者倒卖伪造的车票、船票、邮票或者其他有价票证”；数额较大（未达巨大）为基本档（二年以下有期徒刑、拘役或者管制），数额巨大为加重档（二年以上七年以下有期徒刑），两档互斥；
第二款构成要件为“倒卖车票、船票 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月；二年以上七年以下 = 24 至 84 个月；三年以下 = 6 至 36 个月）。拘役、管制不在本模型；
罚金幅度为“票证价额一倍以上五倍以下”，即 票证价额 ≤ 罚金 ∧ 罚金 ≤ 5 × 票证价额（以分为单位）。

本模块不认定立法缺陷。“伪造或者倒卖伪造”“车票、船票、邮票或者其他有价票证”“数额较大”“数额巨大”“倒卖车票、船票”“情节严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalValuableTicketsForgery

open CnLaw CnLaw.Organization

/-! ## 一、第227条第一款：两档法定刑分量 -/

@[legal_model] structure ValuableTicketsPenaltyFacts where
  /-- 伪造或者倒卖伪造的车票、船票、邮票或者其他有价票证。 -/
  forgesOrResellsForgedValuableTickets : FactStatus
  /-- 数额较大。 -/
  amountLarge : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第227条第一款两档法定刑分量：第一分量为“数额较大的（未达巨大），处二年以下有期徒刑、拘役或者管制”基本档，
第二分量为“数额巨大的，处二年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art227PenaltyTiers :
    LegalModel (ValuableTicketsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "1"
       "数额巨大的，处二年以上七年以下有期徒刑，并处票证价额一倍以上五倍以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "1"
         "伪造或者倒卖伪造的车票、船票、邮票或者其他有价票证，数额较大的，处二年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金",
         .relatedProvision,
         "第227条第一款前半句规定基本档：数额较大的，处二年以下有期徒刑、拘役或者管制；后半句规定数额巨大的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "伪造或者倒卖伪造的有价票证且数额较大未达数额巨大的，处二年以下有期徒刑、拘役或者管制；数额巨大的，处二年以上七年以下有期徒刑；两档互斥。"
     scopeNote := "只核第227条第一款基本档（数额较大）与加重档（数额巨大）的选择，按条文文义将“数额巨大”作为“数额较大”之外的独立档次；“数额较大”“数额巨大”的认定与宣告刑裁量由外部核定；拘役、管制不在本模型。"
     assumptions := ["“数额巨大”按第227条第一款两档法定刑文义视为与“数额较大”互斥的独立档次。"]
     externalFacts := ["是否伪造或者倒卖伪造的有价票证，是否数额较大，是否数额巨大。"] },
   fun f =>
     (f.forgesOrResellsForgedValuableTickets.and (f.amountLarge.and f.amountHuge.not),
      f.forgesOrResellsForgedValuableTickets.and f.amountHuge)⟩

theorem art227_penalty_tiers_iff (f : ValuableTicketsPenaltyFacts) :
    ((art227PenaltyTiers.expected f).1 = .established ↔
      f.forgesOrResellsForgedValuableTickets = .established ∧
        f.amountLarge = .established ∧ f.amountHuge = .negated) ∧
    ((art227PenaltyTiers.expected f).2 = .established ↔
      f.forgesOrResellsForgedValuableTickets = .established ∧
        f.amountHuge = .established) := by
  unfold art227PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art227_penalty_tiers_negated_iff (f : ValuableTicketsPenaltyFacts) :
    ((art227PenaltyTiers.expected f).1 = .negated ↔
      f.forgesOrResellsForgedValuableTickets = .negated ∨ f.amountLarge = .negated ∨
        f.amountHuge = .established) ∧
    ((art227PenaltyTiers.expected f).2 = .negated ↔
      f.forgesOrResellsForgedValuableTickets = .negated ∨ f.amountHuge = .negated) := by
  unfold art227PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art227_penalty_tiers_exclusive (f : ValuableTicketsPenaltyFacts) :
    ¬ ((art227PenaltyTiers.expected f).1 = .established ∧
        (art227PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e l h => cases e <;> cases l <;> cases h <;> decide

theorem art227_penalty_tiers_edges :
    (art227PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art227PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art227PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art227PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art227PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art227PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art227PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art227PenaltyTiers.expected ⟨.negated, .established, .negated⟩).2 = .negated := by
  decide

/-! ## 二、第227条第一款有期徒刑幅度：基本档 6–24 月、加重档 24–84 月（第45条、第99条） -/

@[legal_model] structure ValuableTicketsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art227BasicFixedTermBounds :
    LegalModel (ValuableTicketsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "1"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第227条基本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月（2 × 12）为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第227条第一款基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第227条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12))⟩

theorem art227_basic_fixed_term_bounds_iff (f : ValuableTicketsFixedTermFacts) :
    art227BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12 := by
  unfold art227BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art227_basic_fixed_term_bounds_negated_iff (f : ValuableTicketsFixedTermFacts) :
    art227BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 2 * 12 < f.sentencedMonths := by
  unfold art227BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art227_basic_fixed_term_bounds_edges :
    art227BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art227BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art227BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art227BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art227AggravatedFixedTermBounds :
    LegalModel (ValuableTicketsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "1"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二年以上七年以下为闭区间 24 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第227条第一款加重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第227条第一款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art227_aggravated_fixed_term_bounds_iff (f : ValuableTicketsFixedTermFacts) :
    art227AggravatedFixedTermBounds.expected f = .established ↔
      2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art227AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art227_aggravated_fixed_term_bounds_negated_iff (f : ValuableTicketsFixedTermFacts) :
    art227AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 2 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art227AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art227_aggravated_fixed_term_bounds_edges :
    art227AggravatedFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art227AggravatedFixedTermBounds.expected ⟨24⟩ = .established ∧
    art227AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art227AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 三、第227条第一款罚金倍数幅度：票证价额一倍以上五倍以下 -/

@[legal_model] structure ValuableTicketsFineFacts where
  /-- 票证价额（分，1 元 = 100 分）。 -/
  priceFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art227ParagraphOneFineRatio :
    LegalModel (ValuableTicketsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "1"
       "并处或者单处票证价额一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金为票证价额一倍以上五倍以下（[票证价额, 5 × 票证价额]）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第227条第一款罚金数额须满足：票证价额 ≤ 罚金 ∧ 罚金 ≤ 5 × 票证价额（一倍以上五倍以下，含两端，以分为单位）。"
     scopeNote := "只核第227条第一款罚金占票证价额 1 倍至 5 倍的闭区间（第99条以上以下包括本数）。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["票证价额（分），拟判处的罚金数额（分）。"] },
   fun f => FactStatus.ofBool (decide (f.priceFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.priceFen))⟩

theorem art227_paragraph_one_fine_ratio_iff (f : ValuableTicketsFineFacts) :
    art227ParagraphOneFineRatio.expected f = .established ↔
      f.priceFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.priceFen := by
  unfold art227ParagraphOneFineRatio
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art227_paragraph_one_fine_ratio_negated_iff (f : ValuableTicketsFineFacts) :
    art227ParagraphOneFineRatio.expected f = .negated ↔
      f.fineFen < f.priceFen ∨ 5 * f.priceFen < f.fineFen := by
  unfold art227ParagraphOneFineRatio
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art227_paragraph_one_fine_ratio_edges :
    art227ParagraphOneFineRatio.expected ⟨10_000_000, 9_999_999⟩ = .negated ∧
    art227ParagraphOneFineRatio.expected ⟨10_000_000, 10_000_000⟩ = .established ∧
    art227ParagraphOneFineRatio.expected ⟨10_000_000, 50_000_000⟩ = .established ∧
    art227ParagraphOneFineRatio.expected ⟨10_000_000, 50_000_001⟩ = .negated := by
  decide

/-! ## 四、第227条第二款：倒卖车票、船票罪 -/

@[legal_model] structure ResellingTicketsFacts where
  /-- 倒卖车票、船票。 -/
  resellsTicketsOrBoatTickets : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art227ParagraphTwoElements :
    LegalModel (ResellingTicketsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "2"
       "倒卖车票、船票，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "倒卖车票、船票 ∧ 情节严重的，第227条第二款倒卖车票、船票罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第227条第二款的构成要件：“倒卖车票、船票”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否倒卖车票、船票，是否情节严重。"] },
   fun f => f.resellsTicketsOrBoatTickets.and f.seriousCircumstances⟩

theorem art227_paragraph_two_elements_iff (f : ResellingTicketsFacts) :
    art227ParagraphTwoElements.expected f = .established ↔
      f.resellsTicketsOrBoatTickets = .established ∧ f.seriousCircumstances = .established := by
  unfold art227ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art227_paragraph_two_elements_negated_iff (f : ResellingTicketsFacts) :
    art227ParagraphTwoElements.expected f = .negated ↔
      f.resellsTicketsOrBoatTickets = .negated ∨ f.seriousCircumstances = .negated := by
  unfold art227ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art227_paragraph_two_elements_edges :
    art227ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art227ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art227ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art227ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art227ParagraphTwoFixedTermBounds :
    LegalModel (ValuableTicketsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "2"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第227条第二款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第227条第二款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第227条第二款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art227_paragraph_two_fixed_term_bounds_iff (f : ValuableTicketsFixedTermFacts) :
    art227ParagraphTwoFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art227ParagraphTwoFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art227_paragraph_two_fixed_term_bounds_negated_iff
    (f : ValuableTicketsFixedTermFacts) :
    art227ParagraphTwoFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art227ParagraphTwoFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art227_paragraph_two_fixed_term_bounds_edges :
    art227ParagraphTwoFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art227ParagraphTwoFixedTermBounds.expected ⟨6⟩ = .established ∧
    art227ParagraphTwoFixedTermBounds.expected ⟨36⟩ = .established ∧
    art227ParagraphTwoFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art227ParagraphTwoFineRatio :
    LegalModel (ValuableTicketsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 227 "2"
       "并处或者单处票证价额一倍以上五倍以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金为票证价额一倍以上五倍以下（[票证价额, 5 × 票证价额]）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第227条第二款罚金数额须满足：票证价额 ≤ 罚金 ∧ 罚金 ≤ 5 × 票证价额（一倍以上五倍以下，含两端，以分为单位）。"
     scopeNote := "只核第227条第二款罚金占票证价额 1 倍至 5 倍的闭区间（第99条以上以下包括本数）。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["票证价额（分），拟判处的罚金数额（分）。"] },
   fun f => FactStatus.ofBool (decide (f.priceFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.priceFen))⟩

theorem art227_paragraph_two_fine_ratio_iff (f : ValuableTicketsFineFacts) :
    art227ParagraphTwoFineRatio.expected f = .established ↔
      f.priceFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.priceFen := by
  unfold art227ParagraphTwoFineRatio
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art227_paragraph_two_fine_ratio_negated_iff (f : ValuableTicketsFineFacts) :
    art227ParagraphTwoFineRatio.expected f = .negated ↔
      f.fineFen < f.priceFen ∨ 5 * f.priceFen < f.fineFen := by
  unfold art227ParagraphTwoFineRatio
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art227_paragraph_two_fine_ratio_edges :
    art227ParagraphTwoFineRatio.expected ⟨10_000_000, 9_999_999⟩ = .negated ∧
    art227ParagraphTwoFineRatio.expected ⟨10_000_000, 10_000_000⟩ = .established ∧
    art227ParagraphTwoFineRatio.expected ⟨10_000_000, 50_000_000⟩ = .established ∧
    art227ParagraphTwoFineRatio.expected ⟨10_000_000, 50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art227PenaltyTiers.reading.source.provision.article.base,
        art227PenaltyTiers.reading.source.provision.paragraph),
      (art227BasicFixedTermBounds.reading.source.provision.article.base,
        art227BasicFixedTermBounds.reading.source.provision.paragraph),
      (art227AggravatedFixedTermBounds.reading.source.provision.article.base,
        art227AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art227ParagraphOneFineRatio.reading.source.provision.article.base,
        art227ParagraphOneFineRatio.reading.source.provision.paragraph),
      (art227ParagraphTwoElements.reading.source.provision.article.base,
        art227ParagraphTwoElements.reading.source.provision.paragraph),
      (art227ParagraphTwoFixedTermBounds.reading.source.provision.article.base,
        art227ParagraphTwoFixedTermBounds.reading.source.provision.paragraph),
      (art227ParagraphTwoFineRatio.reading.source.provision.article.base,
        art227ParagraphTwoFineRatio.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(227, "1"), (227, "1"), (227, "1"), (227, "1"), (227, "2"), (227, "2"), (227, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art227BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art227AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art227ParagraphOneFineRatio.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art227ParagraphTwoFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art227ParagraphTwoFineRatio.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalValuableTicketsForgery
