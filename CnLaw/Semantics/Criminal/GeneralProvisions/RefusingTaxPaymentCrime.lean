import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百零二条：抗税罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第六节
危害税收征管罪：
第二百零二条：以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，
并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，
并处拒缴税款一倍以上五倍以下罚金。

本模块按「第202条构成要件 → 第202条两档法定刑 → 基本档有期徒刑幅度 → 情节严重档有期徒刑幅度 →
一倍以上五倍以下罚金幅度」核验第202条：
构成要件为“以暴力、威胁方法 ∧ 拒不缴纳税款”；
两档法定刑为“三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金”与
“情节严重 → 三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金”，互斥；
基本档“三年以下”有期徒刑幅度为 6–36 个月，情节严重档“三年以上七年以下”为 36–84 个月（第45条、第99条）；
罚金以拒缴税款为基数，为“一倍以上五倍以下”（拒缴税款大于零且不超过罚金五倍）。

本模块不认定立法缺陷。“暴力、威胁方法”“拒不缴纳税款”“情节严重”的认定，拘役、罚金的具体数额、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定；第211条的单位犯罪转致条款列举
第201、203、204、207、208、209条，未列举第202条，本模块不设单位犯罪转致。
-/

namespace CnLaw.Semantics.CriminalRefusingTaxPayment

open CnLaw CnLaw.Organization

/-! ## 一、第202条：抗税罪的构成要件 -/

@[legal_model] structure RefusingTaxPaymentFacts where
  /-- 以暴力、威胁方法。 -/
  violenceOrThreat : FactStatus
  /-- 拒不缴纳税款。 -/
  refusesToPayTax : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art202Elements :
    LegalModel (RefusingTaxPaymentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。"
     methods := [.literal]
     conclusion := "以暴力、威胁方法拒不缴纳税款的，第202条抗税罪构成要件成立；以暴力、威胁方法或者拒不缴纳税款之一不成立的不成立。"
     scopeNote := "只核第202条的构成要件：以暴力、威胁方法 ∧ 拒不缴纳税款；“暴力、威胁方法”“拒不缴纳税款”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以暴力、威胁方法，是否拒不缴纳税款。"] },
   fun f => f.violenceOrThreat.and f.refusesToPayTax⟩

theorem art202_elements_iff (f : RefusingTaxPaymentFacts) :
    art202Elements.expected f = .established ↔
      f.violenceOrThreat = .established ∧ f.refusesToPayTax = .established := by
  unfold art202Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art202_elements_negated_iff (f : RefusingTaxPaymentFacts) :
    art202Elements.expected f = .negated ↔
      f.violenceOrThreat = .negated ∨ f.refusesToPayTax = .negated := by
  unfold art202Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art202_elements_edges :
    art202Elements.expected ⟨.established, .established⟩ = .established ∧
    art202Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art202Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art202Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第202条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure RefusingTaxPaymentTierFacts where
  /-- 第202条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第202条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金”
基本档，第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金”
情节严重档。 -/
@[legal_model] def art202PenaltyTiers :
    LegalModel (RefusingTaxPaymentTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "以暴力、威胁方法拒不缴纳税款的，处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第202条构成要件成立且不构成情节严重的 → 三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金；构成要件成立且情节严重的 → 三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金；两档互斥。"
     scopeNote := "只核第202条两档法定刑选择；“情节严重”的认定、拘役、罚金数额与宣告刑裁量不在本模型。"
     externalFacts := ["第202条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art202_penalty_tiers_iff (f : RefusingTaxPaymentTierFacts) :
    ((art202PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .negated) ∧
    ((art202PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art202PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art202_penalty_tiers_negated_iff (f : RefusingTaxPaymentTierFacts) :
    ((art202PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art202PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art202PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art202_penalty_tiers_exclusive (f : RefusingTaxPaymentTierFacts) :
    ¬ ((art202PenaltyTiers.expected f).1 = .established ∧
        (art202PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art202_penalty_tiers_edges :
    (art202PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art202PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art202PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art202PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art202PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art202PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第202条基本档有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure RefusingTaxPaymentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art202BasicFixedTermBounds :
    LegalModel (RefusingTaxPaymentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "处三年以下有期徒刑或者拘役，并处拒缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第202条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第202条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第202条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art202_basic_fixed_term_bounds_iff (f : RefusingTaxPaymentFixedTermFacts) :
    art202BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art202BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_basic_fixed_term_bounds_negated_iff (f : RefusingTaxPaymentFixedTermFacts) :
    art202BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art202BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_basic_fixed_term_bounds_edges :
    art202BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art202BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art202BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art202BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第202条情节严重档有期徒刑幅度：三年以上七年以下 = 36–84 个月（第45条、第99条） -/

@[legal_model] def art202SeriousFixedTermBounds :
    LegalModel (RefusingTaxPaymentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第202条情节严重档“三年以上七年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第202条情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第202条情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art202_serious_fixed_term_bounds_iff (f : RefusingTaxPaymentFixedTermFacts) :
    art202SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art202SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_serious_fixed_term_bounds_negated_iff (f : RefusingTaxPaymentFixedTermFacts) :
    art202SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art202SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_serious_fixed_term_bounds_edges :
    art202SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art202SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art202SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art202SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 五、第202条罚金幅度：拒缴税款一倍以上五倍以下 -/

@[legal_model] structure RefusingTaxPaymentFineFacts where
  /-- 拒缴税款（单位：分，1元=100分）。 -/
  refusedTaxFen : Nat
  /-- 拟判处的罚金（单位：分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art202FineRange :
    LegalModel (RefusingTaxPaymentFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 202 "1"
       "并处拒缴税款一倍以上五倍以下罚金；情节严重的，处三年以上七年以下有期徒刑，并处拒缴税款一倍以上五倍以下罚金"
     methods := [.literal]
     conclusion := "第202条两档罚金均以拒缴税款为基数，为“一倍以上五倍以下”：拒缴税款须大于零，罚金不低于拒缴税款且不超过拒缴税款的五倍。"
     scopeNote := "只核第202条“拒缴税款一倍以上五倍以下”的罚金幅度；“并处”的具体适用、罚款与罚金的竞合、宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分；拒缴税款须大于零。"]
     externalFacts := ["拒缴税款金额与拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool
     (decide (0 < f.refusedTaxFen ∧ f.refusedTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.refusedTaxFen))⟩

theorem art202_fine_range_iff (f : RefusingTaxPaymentFineFacts) :
    art202FineRange.expected f = .established ↔
      0 < f.refusedTaxFen ∧ f.refusedTaxFen ≤ f.fineFen ∧ f.fineFen ≤ 5 * f.refusedTaxFen := by
  unfold art202FineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art202_fine_range_negated_iff (f : RefusingTaxPaymentFineFacts) :
    art202FineRange.expected f = .negated ↔
      f.refusedTaxFen = 0 ∨ f.fineFen < f.refusedTaxFen ∨ 5 * f.refusedTaxFen < f.fineFen := by
  unfold art202FineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art202_fine_range_edges :
    art202FineRange.expected ⟨0, 0⟩ = .negated ∧
    art202FineRange.expected ⟨10_000, 9_999⟩ = .negated ∧
    art202FineRange.expected ⟨10_000, 10_000⟩ = .established ∧
    art202FineRange.expected ⟨10_000, 50_000⟩ = .established ∧
    art202FineRange.expected ⟨10_000, 50_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art202Elements.reading.source.provision.article.base,
        art202Elements.reading.source.provision.paragraph),
      (art202PenaltyTiers.reading.source.provision.article.base,
        art202PenaltyTiers.reading.source.provision.paragraph),
      (art202BasicFixedTermBounds.reading.source.provision.article.base,
        art202BasicFixedTermBounds.reading.source.provision.paragraph),
      (art202SeriousFixedTermBounds.reading.source.provision.article.base,
        art202SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art202FineRange.reading.source.provision.article.base,
        art202FineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(202, "1"), (202, "1"), (202, "1"), (202, "1"), (202, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art202BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art202SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalRefusingTaxPayment
