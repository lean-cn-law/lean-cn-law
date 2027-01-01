import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百零九条：伪造、擅自制造或者出售伪造、擅自制造的发票罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百零九条：

第一款：伪造、擅自制造或者出售伪造、擅自制造的可以用于骗取出口退税、抵扣税款的其他发票的，处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金；数量巨大的，处三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金；数量特别巨大的，处七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。

第二款：伪造、擅自制造或者出售伪造、擅自制造的前款规定以外的其他发票的，处二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金；情节严重的，处二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金幅度」核验第209条：
第一款构成要件为“（伪造、擅自制造或者出售伪造、擅自制造的）+ 可以用于骗取出口退税、抵扣税款的其他发票”，分基本档（三年以下）、数量巨大档（三年以上七年以下）、数量特别巨大档（七年以上）三档，按数量等级互斥；
第二款构成要件为“（伪造、擅自制造或者出售伪造、擅自制造的）+ 前款规定以外的其他发票”，分基本档（二年以下）与情节严重档（二年以上七年以下）两档，互斥；
罚金按条文数额核定（以元为单位，含本数）：2 万–20 万元、5 万–50 万元、1 万–5 万元；没收财产不在本模型；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月；七年以上 = 84–180 个月；二年以下 = 6–24 个月；二年以上七年以下 = 24–84 个月）。

本模块不认定立法缺陷。“伪造、擅自制造或者出售伪造、擅自制造的发票”“可以用于骗取出口退税、抵扣税款的其他发票”“前款规定以外的其他发票”“数量巨大”“数量特别巨大”“情节严重”的认定、拘役、管制、没收财产、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForgedInvoices

open CnLaw CnLaw.Organization

@[legal_model] structure ParagraphOneElementsFacts where
  /-- 伪造、擅自制造。 -/
  conductsForgingOrUnauthorizedManufacturing : FactStatus
  /-- 出售伪造、擅自制造的。 -/
  sellsForgedOrUnauthorizedlyManufactured : FactStatus
  /-- 可以用于骗取出口退税、抵扣税款的其他发票。 -/
  targetsExportRefundOrDeductibleInvoices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art209ParagraphOneElements :
    LegalModel (ParagraphOneElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "伪造、擅自制造或者出售伪造、擅自制造的可以用于骗取出口退税、抵扣税款的其他发票的，处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金；数量巨大的，处三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金；数量特别巨大的，处七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal]
     conclusion := "（伪造、擅自制造或者出售伪造、擅自制造的）∧ 可以用于骗取出口退税、抵扣税款的其他发票的，第209条第一款构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第209条第一款的构成要件：“伪造、擅自制造”“出售伪造、擅自制造的”“可以用于骗取出口退税、抵扣税款的其他发票”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造、擅自制造，是否出售伪造、擅自制造的，是否属于可以用于骗取出口退税、抵扣税款的其他发票。"] },
   fun f => (f.conductsForgingOrUnauthorizedManufacturing.or f.sellsForgedOrUnauthorizedlyManufactured).and f.targetsExportRefundOrDeductibleInvoices⟩

theorem art209_paragraph_one_elements_iff (f : ParagraphOneElementsFacts) :
    art209ParagraphOneElements.expected f = .established ↔
      ((f.conductsForgingOrUnauthorizedManufacturing = .established ∨
        f.sellsForgedOrUnauthorizedlyManufactured = .established) ∧
        f.targetsExportRefundOrDeductibleInvoices = .established) := by
  unfold art209ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art209_paragraph_one_elements_negated_iff (f : ParagraphOneElementsFacts) :
    art209ParagraphOneElements.expected f = .negated ↔
      ((f.conductsForgingOrUnauthorizedManufacturing = .negated ∧
        f.sellsForgedOrUnauthorizedlyManufactured = .negated) ∨
        f.targetsExportRefundOrDeductibleInvoices = .negated) := by
  unfold art209ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art209_paragraph_one_elements_edges :
    art209ParagraphOneElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art209ParagraphOneElements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art209ParagraphOneElements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art209ParagraphOneElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art209ParagraphOneElements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art209ParagraphOneElements.expected ⟨.negated, .negated, .established⟩ = .negated := by
  decide

@[legal_model] structure ParagraphOneTierFacts where
  /-- 第209条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数量巨大。 -/
  hugeQuantity : FactStatus
  /-- 数量特别巨大。 -/
  especiallyHugeQuantity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art209Para1BasicTier :
    LegalModel (ParagraphOneTierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 数量未达巨大 ∧ 未达特别巨大的，第209条第一款基本档（三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金）；三要件之一不成立的不适用基本档。"
     scopeNote := "只核第209条第一款基本档的适用条件（未达数量巨大、未达数量特别巨大）；“数量巨大”“数量特别巨大”的认定由外部事实或有权解释核定。"
     assumptions := ["“数量特别巨大”按第209条第一款三档法定刑文义视为与“数量巨大”互斥的独立档次。"]
     externalFacts := ["第一款构成要件是否成立，是否数量巨大，是否数量特别巨大。"] },
   fun f => (f.elementsEstablished.and f.hugeQuantity.not).and f.especiallyHugeQuantity.not⟩

theorem art209_para1_basic_tier_iff (f : ParagraphOneTierFacts) :
    art209Para1BasicTier.expected f = .established ↔
      (f.elementsEstablished = .established ∧ f.hugeQuantity = .negated ∧
        f.especiallyHugeQuantity = .negated) := by
  unfold art209Para1BasicTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art209_para1_basic_tier_negated_iff (f : ParagraphOneTierFacts) :
    art209Para1BasicTier.expected f = .negated ↔
      (f.elementsEstablished = .negated ∨ f.hugeQuantity = .established ∨
        f.especiallyHugeQuantity = .established) := by
  unfold art209Para1BasicTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art209_para1_basic_tier_edges :
    art209Para1BasicTier.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art209Para1BasicTier.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art209Para1BasicTier.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art209Para1BasicTier.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art209Para1BasicTier.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] def art209Para1HugeTier :
    LegalModel (ParagraphOneTierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "数量巨大的，处三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 数量巨大 ∧ 未达数量特别巨大的，第209条第一款数量巨大档（三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金）；三要件之一不成立的不适用本档。"
     scopeNote := "只核第209条第一款数量巨大档的适用条件；“数量巨大”“数量特别巨大”的认定由外部事实或有权解释核定。"
     assumptions := ["“数量特别巨大”按第209条第一款三档法定刑文义视为与“数量巨大”互斥的独立档次。"]
     externalFacts := ["第一款构成要件是否成立，是否数量巨大，是否数量特别巨大。"] },
   fun f => (f.elementsEstablished.and f.hugeQuantity).and f.especiallyHugeQuantity.not⟩

theorem art209_para1_huge_tier_iff (f : ParagraphOneTierFacts) :
    art209Para1HugeTier.expected f = .established ↔
      (f.elementsEstablished = .established ∧ f.hugeQuantity = .established ∧
        f.especiallyHugeQuantity = .negated) := by
  unfold art209Para1HugeTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art209_para1_huge_tier_negated_iff (f : ParagraphOneTierFacts) :
    art209Para1HugeTier.expected f = .negated ↔
      (f.elementsEstablished = .negated ∨ f.hugeQuantity = .negated ∨
        f.especiallyHugeQuantity = .established) := by
  unfold art209Para1HugeTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art209_para1_huge_tier_edges :
    art209Para1HugeTier.expected ⟨.established, .established, .negated⟩ = .established ∧
    art209Para1HugeTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art209Para1HugeTier.expected ⟨.established, .established, .established⟩ = .negated ∧
    art209Para1HugeTier.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art209Para1HugeTier.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] def art209Para1EspeciallyHugeTier :
    LegalModel (ParagraphOneTierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "数量特别巨大的，处七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 数量特别巨大的，第209条第一款数量特别巨大档（七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产；没收财产不在本模型）；二要件之一不成立的不适用本档。"
     scopeNote := "只核第209条第一款数量特别巨大档的适用条件；“数量特别巨大”的认定与没收财产由外部事实或有权解释核定。"
     externalFacts := ["第一款构成要件是否成立，是否数量特别巨大。"] },
   fun f => f.elementsEstablished.and f.especiallyHugeQuantity⟩

theorem art209_para1_especially_huge_tier_iff (f : ParagraphOneTierFacts) :
    art209Para1EspeciallyHugeTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.especiallyHugeQuantity = .established := by
  unfold art209Para1EspeciallyHugeTier
  simp only [FactStatus.and_eq_established_iff]

theorem art209_para1_especially_huge_tier_negated_iff (f : ParagraphOneTierFacts) :
    art209Para1EspeciallyHugeTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallyHugeQuantity = .negated := by
  unfold art209Para1EspeciallyHugeTier
  simp only [FactStatus.and_eq_negated_iff]

theorem art209_para1_especially_huge_tier_edges :
    art209Para1EspeciallyHugeTier.expected ⟨.established, .negated, .established⟩ = .established ∧
    art209Para1EspeciallyHugeTier.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art209Para1EspeciallyHugeTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art209Para1EspeciallyHugeTier.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

theorem art209_para1_tiers_exclusive (f : ParagraphOneTierFacts) :
    ¬ (art209Para1BasicTier.expected f = .established ∧
        art209Para1HugeTier.expected f = .established) ∧
    ¬ (art209Para1BasicTier.expected f = .established ∧
        art209Para1EspeciallyHugeTier.expected f = .established) ∧
    ¬ (art209Para1HugeTier.expected f = .established ∧
        art209Para1EspeciallyHugeTier.expected f = .established) := by
  cases f with
  | mk e h s => cases e <;> cases h <;> cases s <;> decide

@[legal_model] structure ParagraphTwoElementsFacts where
  /-- 伪造、擅自制造。 -/
  conductsForgingOrUnauthorizedManufacturing : FactStatus
  /-- 出售伪造、擅自制造的。 -/
  sellsForgedOrUnauthorizedlyManufactured : FactStatus
  /-- 前款规定以外的其他发票。 -/
  targetsOtherInvoices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art209ParagraphTwoElements :
    LegalModel (ParagraphTwoElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "伪造、擅自制造或者出售伪造、擅自制造的前款规定以外的其他发票的，处二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金；情节严重的，处二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal]
     conclusion := "（伪造、擅自制造或者出售伪造、擅自制造的）∧ 前款规定以外的其他发票的，第209条第二款构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第209条第二款的构成要件：“伪造、擅自制造”“出售伪造、擅自制造的”“前款规定以外的其他发票”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造、擅自制造，是否出售伪造、擅自制造的，是否属于前款规定以外的其他发票。"] },
   fun f => (f.conductsForgingOrUnauthorizedManufacturing.or f.sellsForgedOrUnauthorizedlyManufactured).and f.targetsOtherInvoices⟩

theorem art209_paragraph_two_elements_iff (f : ParagraphTwoElementsFacts) :
    art209ParagraphTwoElements.expected f = .established ↔
      ((f.conductsForgingOrUnauthorizedManufacturing = .established ∨
        f.sellsForgedOrUnauthorizedlyManufactured = .established) ∧
        f.targetsOtherInvoices = .established) := by
  unfold art209ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art209_paragraph_two_elements_negated_iff (f : ParagraphTwoElementsFacts) :
    art209ParagraphTwoElements.expected f = .negated ↔
      ((f.conductsForgingOrUnauthorizedManufacturing = .negated ∧
        f.sellsForgedOrUnauthorizedlyManufactured = .negated) ∨
        f.targetsOtherInvoices = .negated) := by
  unfold art209ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art209_paragraph_two_elements_edges :
    art209ParagraphTwoElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art209ParagraphTwoElements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art209ParagraphTwoElements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art209ParagraphTwoElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art209ParagraphTwoElements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ParagraphTwoTierFacts where
  /-- 第209条第二款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art209Para2BasicTier :
    LegalModel (ParagraphTwoTierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "处二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 情节未达严重的，第209条第二款基本档（二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金）；二要件之一不成立的不适用基本档。"
     scopeNote := "只核第209条第二款基本档的适用条件（情节未达严重）；“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["第二款构成要件是否成立，是否情节严重。"] },
   fun f => f.elementsEstablished.and f.seriousCircumstances.not⟩

theorem art209_para2_basic_tier_iff (f : ParagraphTwoTierFacts) :
    art209Para2BasicTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated := by
  unfold art209Para2BasicTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art209_para2_basic_tier_negated_iff (f : ParagraphTwoTierFacts) :
    art209Para2BasicTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established := by
  unfold art209Para2BasicTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art209_para2_basic_tier_edges :
    art209Para2BasicTier.expected ⟨.established, .negated⟩ = .established ∧
    art209Para2BasicTier.expected ⟨.established, .established⟩ = .negated ∧
    art209Para2BasicTier.expected ⟨.negated, .negated⟩ = .negated ∧
    art209Para2BasicTier.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] def art209Para2SeriousTier :
    LegalModel (ParagraphTwoTierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "情节严重的，处二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 情节严重的，第209条第二款情节严重档（二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金）；二要件之一不成立的不适用本档。"
     scopeNote := "只核第209条第二款情节严重档的适用条件；“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["第二款构成要件是否成立，是否情节严重。"] },
   fun f => f.elementsEstablished.and f.seriousCircumstances⟩

theorem art209_para2_serious_tier_iff (f : ParagraphTwoTierFacts) :
    art209Para2SeriousTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established := by
  unfold art209Para2SeriousTier
  simp only [FactStatus.and_eq_established_iff]

theorem art209_para2_serious_tier_negated_iff (f : ParagraphTwoTierFacts) :
    art209Para2SeriousTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated := by
  unfold art209Para2SeriousTier
  simp only [FactStatus.and_eq_negated_iff]

theorem art209_para2_serious_tier_edges :
    art209Para2SeriousTier.expected ⟨.established, .established⟩ = .established ∧
    art209Para2SeriousTier.expected ⟨.negated, .established⟩ = .negated ∧
    art209Para2SeriousTier.expected ⟨.established, .negated⟩ = .negated ∧
    art209Para2SeriousTier.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

theorem art209_para2_tiers_exclusive (f : ParagraphTwoTierFacts) :
    ¬ (art209Para2BasicTier.expected f = .established ∧
        art209Para2SeriousTier.expected f = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

@[legal_model] structure FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] structure FineFacts where
  /-- 拟判处的罚金数额（元）。 -/
  fineYuan : Nat
  deriving DecidableEq, Repr

@[legal_model] def art209Para1BasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第一款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第209条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art209Para1BasicFixedTermBounds_iff (f : FixedTermFacts) :
    art209Para1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art209Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para1BasicFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art209Para1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art209Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para1BasicFixedTermBounds_edges :
    art209Para1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art209Para1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art209Para1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art209Para1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art209Para1HugeFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第一款数量巨大档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第209条第一款数量巨大档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art209Para1HugeFixedTermBounds_iff (f : FixedTermFacts) :
    art209Para1HugeFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art209Para1HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para1HugeFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art209Para1HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art209Para1HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para1HugeFixedTermBounds_edges :
    art209Para1HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art209Para1HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art209Para1HugeFixedTermBounds.expected ⟨84⟩ = .established ∧
    art209Para1HugeFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art209Para1EspeciallyHugeFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "处七年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第一款数量特别巨大档“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（第45条十五年上限、第99条以上包括本数）；没收财产不在本模型。"
     scopeNote := "只核第209条第一款数量特别巨大档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）；没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (7 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art209Para1EspeciallyHugeFixedTermBounds_iff (f : FixedTermFacts) :
    art209Para1EspeciallyHugeFixedTermBounds.expected f = .established ↔
      7 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art209Para1EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para1EspeciallyHugeFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art209Para1EspeciallyHugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 7 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art209Para1EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para1EspeciallyHugeFixedTermBounds_edges :
    art209Para1EspeciallyHugeFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art209Para1EspeciallyHugeFixedTermBounds.expected ⟨84⟩ = .established ∧
    art209Para1EspeciallyHugeFixedTermBounds.expected ⟨180⟩ = .established ∧
    art209Para1EspeciallyHugeFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art209Para2BasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第二款基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第209条第二款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12))⟩

theorem art209Para2BasicFixedTermBounds_iff (f : FixedTermFacts) :
    art209Para2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12 := by
  unfold art209Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para2BasicFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art209Para2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 2 * 12 < f.sentencedMonths := by
  unfold art209Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para2BasicFixedTermBounds_edges :
    art209Para2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art209Para2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art209Para2BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art209Para2BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art209Para2SeriousFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第二款情节严重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第209条第二款情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art209Para2SeriousFixedTermBounds_iff (f : FixedTermFacts) :
    art209Para2SeriousFixedTermBounds.expected f = .established ↔
      2 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art209Para2SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para2SeriousFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art209Para2SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 2 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art209Para2SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para2SeriousFixedTermBounds_edges :
    art209Para2SeriousFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art209Para2SeriousFixedTermBounds.expected ⟨24⟩ = .established ∧
    art209Para2SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art209Para2SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art209Para1BasicFineBounds :
    LegalModel (FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第一款基本档罚金数额须在 20,000 元至 200,000 元之间（二万元以上二十万元以下，含本数）。"
     scopeNote := "只核第209条第一款基本档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000))⟩

theorem art209Para1BasicFineBounds_iff (f : FineFacts) :
    art209Para1BasicFineBounds.expected f = .established ↔
      20_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 200_000 := by
  unfold art209Para1BasicFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para1BasicFineBounds_negated_iff (f : FineFacts) :
    art209Para1BasicFineBounds.expected f = .negated ↔
      f.fineYuan < 20_000 ∨ 200_000 < f.fineYuan := by
  unfold art209Para1BasicFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para1BasicFineBounds_edges :
    art209Para1BasicFineBounds.expected ⟨19999⟩ = .negated ∧
    art209Para1BasicFineBounds.expected ⟨20000⟩ = .established ∧
    art209Para1BasicFineBounds.expected ⟨200000⟩ = .established ∧
    art209Para1BasicFineBounds.expected ⟨200001⟩ = .negated := by
  decide

@[legal_model] def art209Para1HugeFineBounds :
    LegalModel (FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "1"
       "并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第一款数量巨大档罚金数额须在 50,000 元至 500,000 元之间（五万元以上五十万元以下，含本数）。"
     scopeNote := "只核第209条第一款数量巨大档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000))⟩

theorem art209Para1HugeFineBounds_iff (f : FineFacts) :
    art209Para1HugeFineBounds.expected f = .established ↔
      50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000 := by
  unfold art209Para1HugeFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para1HugeFineBounds_negated_iff (f : FineFacts) :
    art209Para1HugeFineBounds.expected f = .negated ↔
      f.fineYuan < 50_000 ∨ 500_000 < f.fineYuan := by
  unfold art209Para1HugeFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para1HugeFineBounds_edges :
    art209Para1HugeFineBounds.expected ⟨49999⟩ = .negated ∧
    art209Para1HugeFineBounds.expected ⟨50000⟩ = .established ∧
    art209Para1HugeFineBounds.expected ⟨500000⟩ = .established ∧
    art209Para1HugeFineBounds.expected ⟨500001⟩ = .negated := by
  decide

@[legal_model] def art209Para2BasicFineBounds :
    LegalModel (FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "并处或者单处一万元以上五万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第二款基本档罚金数额须在 10,000 元至 50,000 元之间（一万元以上五万元以下，含本数）。"
     scopeNote := "只核第209条第二款基本档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (10_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 50_000))⟩

theorem art209Para2BasicFineBounds_iff (f : FineFacts) :
    art209Para2BasicFineBounds.expected f = .established ↔
      10_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 50_000 := by
  unfold art209Para2BasicFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para2BasicFineBounds_negated_iff (f : FineFacts) :
    art209Para2BasicFineBounds.expected f = .negated ↔
      f.fineYuan < 10_000 ∨ 50_000 < f.fineYuan := by
  unfold art209Para2BasicFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para2BasicFineBounds_edges :
    art209Para2BasicFineBounds.expected ⟨9999⟩ = .negated ∧
    art209Para2BasicFineBounds.expected ⟨10000⟩ = .established ∧
    art209Para2BasicFineBounds.expected ⟨50000⟩ = .established ∧
    art209Para2BasicFineBounds.expected ⟨50001⟩ = .negated := by
  decide

@[legal_model] def art209Para2SeriousFineBounds :
    LegalModel (FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 209 "2"
       "并处五万元以上五十万元以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第209条第二款情节严重档罚金数额须在 50,000 元至 500,000 元之间（五万元以上五十万元以下，含本数）。"
     scopeNote := "只核第209条第二款情节严重档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000))⟩

theorem art209Para2SeriousFineBounds_iff (f : FineFacts) :
    art209Para2SeriousFineBounds.expected f = .established ↔
      50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000 := by
  unfold art209Para2SeriousFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art209Para2SeriousFineBounds_negated_iff (f : FineFacts) :
    art209Para2SeriousFineBounds.expected f = .negated ↔
      f.fineYuan < 50_000 ∨ 500_000 < f.fineYuan := by
  unfold art209Para2SeriousFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art209Para2SeriousFineBounds_edges :
    art209Para2SeriousFineBounds.expected ⟨49999⟩ = .negated ∧
    art209Para2SeriousFineBounds.expected ⟨50000⟩ = .established ∧
    art209Para2SeriousFineBounds.expected ⟨500000⟩ = .established ∧
    art209Para2SeriousFineBounds.expected ⟨500001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art209ParagraphOneElements.reading.source.provision.article.base,
        art209ParagraphOneElements.reading.source.provision.paragraph),
      (art209Para1BasicTier.reading.source.provision.article.base,
        art209Para1BasicTier.reading.source.provision.paragraph),
      (art209Para1HugeTier.reading.source.provision.article.base,
        art209Para1HugeTier.reading.source.provision.paragraph),
      (art209Para1EspeciallyHugeTier.reading.source.provision.article.base,
        art209Para1EspeciallyHugeTier.reading.source.provision.paragraph),
      (art209ParagraphTwoElements.reading.source.provision.article.base,
        art209ParagraphTwoElements.reading.source.provision.paragraph),
      (art209Para2BasicTier.reading.source.provision.article.base,
        art209Para2BasicTier.reading.source.provision.paragraph),
      (art209Para2SeriousTier.reading.source.provision.article.base,
        art209Para2SeriousTier.reading.source.provision.paragraph),
      (art209Para1BasicFixedTermBounds.reading.source.provision.article.base,
        art209Para1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art209Para1HugeFixedTermBounds.reading.source.provision.article.base,
        art209Para1HugeFixedTermBounds.reading.source.provision.paragraph),
      (art209Para1EspeciallyHugeFixedTermBounds.reading.source.provision.article.base,
        art209Para1EspeciallyHugeFixedTermBounds.reading.source.provision.paragraph),
      (art209Para2BasicFixedTermBounds.reading.source.provision.article.base,
        art209Para2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art209Para2SeriousFixedTermBounds.reading.source.provision.article.base,
        art209Para2SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art209Para1BasicFineBounds.reading.source.provision.article.base,
        art209Para1BasicFineBounds.reading.source.provision.paragraph),
      (art209Para1HugeFineBounds.reading.source.provision.article.base,
        art209Para1HugeFineBounds.reading.source.provision.paragraph),
      (art209Para2BasicFineBounds.reading.source.provision.article.base,
        art209Para2BasicFineBounds.reading.source.provision.paragraph),
      (art209Para2SeriousFineBounds.reading.source.provision.article.base,
        art209Para2SeriousFineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(209, "1"), (209, "1"), (209, "1"), (209, "1"),
       (209, "2"), (209, "2"), (209, "2"),
       (209, "1"), (209, "1"), (209, "1"), (209, "2"), (209, "2"),
       (209, "1"), (209, "1"), (209, "2"), (209, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art209Para1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art209Para1HugeFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art209Para1EspeciallyHugeFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art209Para2BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art209Para2SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art209Para1BasicFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art209Para1HugeFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art209Para2BasicFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art209Para2SeriousFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalForgedInvoices
