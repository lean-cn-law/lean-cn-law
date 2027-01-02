import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十七条：吸收客户资金不入账罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百八十七条：银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大
损失的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额特别巨大或者造成
特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的
规定处罚。

本模块核验第187条：第1款构成要件（银行或者其他金融机构的工作人员 ∧ 吸收客户资金不入帐 ∧
（数额巨大 ∨ 造成重大损失））、第1款两档法定刑（基本档与数额特别巨大或者造成特别重大损失的
加重档）、第1款两档有期徒刑幅度（基本档 6–60 个月、加重档 60–180 个月，第45条、第99条）、
第1款两档罚金区间（基本档二万元以上二十万元以下、加重档五万元以上五十万元以下，以整数分
精确核验）、第2款单位犯前款罪的双罚转致。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“吸收客户资金不入帐”“数额巨大”
“造成重大损失”“数额特别巨大”“造成特别重大损失”“单位”“直接负责的主管人员和其他直接
责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbsorbingCustomerFundsOffBook

open CnLaw CnLaw.Organization

/-! ## 一、第187条第1款：吸收客户资金不入账罪的构成要件 -/

@[legal_model] structure Art187ElementsFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  financialInstitutionStaff : FactStatus
  /-- 吸收客户资金不入帐。 -/
  absorbsCustomerFundsOffBook : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 造成重大损失。 -/
  causesMajorLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art187Elements :
    LegalModel (Art187ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大损失的"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大损失的，第187条第1款吸收客户资金不入账罪构成要件成立；主体、不入帐行为或数额巨大/造成重大损失任一要件不成立的不成立。"
     scopeNote := "只核第187条第1款构成要件：银行或者其他金融机构的工作人员 ∧ 吸收客户资金不入帐 ∧ （数额巨大 ∨ 造成重大损失）；“银行或者其他金融机构的工作人员”“吸收客户资金不入帐”“数额巨大”“造成重大损失”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否吸收客户资金不入帐，是否数额巨大，是否造成重大损失。"] },
   fun f => f.financialInstitutionStaff.and
     (f.absorbsCustomerFundsOffBook.and (f.amountHuge.or f.causesMajorLoss))⟩

theorem art187_elements_iff (f : Art187ElementsFacts) :
    art187Elements.expected f = .established ↔
      f.financialInstitutionStaff = .established ∧
        f.absorbsCustomerFundsOffBook = .established ∧
          (f.amountHuge = .established ∨ f.causesMajorLoss = .established) := by
  unfold art187Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff] <;> grind

theorem art187_elements_negated_iff (f : Art187ElementsFacts) :
    art187Elements.expected f = .negated ↔
      f.financialInstitutionStaff = .negated ∨ f.absorbsCustomerFundsOffBook = .negated ∨
        (f.amountHuge = .negated ∧ f.causesMajorLoss = .negated) := by
  unfold art187Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff] <;> grind

theorem art187_elements_edges :
    art187Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art187Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .established ∧
    art187Elements.expected ⟨.negated, .established, .established, .established⟩ =
        .negated ∧
    art187Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .negated ∧
    art187Elements.expected ⟨.established, .established, .negated, .negated⟩ =
        .negated ∧
    art187Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art187Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined ∧
    art187Elements.expected ⟨.established, .established, .undetermined, .negated⟩ =
        .undetermined := by
  decide

/-! ## 二、第187条第1款两档法定刑：基本档与数额特别巨大或者造成特别重大损失加重档 -/

@[legal_model] structure Art187PenaltyFacts where
  /-- 第187条第1款基本构成要件成立（含数额巨大或者造成重大损失）。 -/
  elementsEstablished : FactStatus
  /-- 数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  /-- 造成特别重大损失。 -/
  causesEspeciallyMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第187条第1款两档法定刑分量：第一分量为“处五年以下有期徒刑或者拘役，并处二万元以上
二十万元以下罚金”基本档，第二分量为“数额特别巨大或者造成特别重大损失的，处五年以上有期
徒刑，并处五万元以上五十万元以下罚金”加重档。加重档情节成立时优先适用加重档，两档互斥。 -/
@[legal_model] def art187PenaltyTiers :
    LegalModel (Art187PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大损失的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第187条第1款基本构成要件成立且数额特别巨大、造成特别重大损失均为否定 → 基本档（五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金）；构成要件成立且数额特别巨大或者造成特别重大损失 → 加重档（五年以上有期徒刑，并处五万元以上五十万元以下罚金）；两档互斥。"
     scopeNote := "只核第187条第1款两档法定刑选择：数额特别巨大或者造成特别重大损失成立进入加重档，否定且基本构成要件成立为基本档；拘役、罚金具体适用与宣告刑裁量不在本模型。"
     externalFacts := ["第187条第1款基本构成要件是否成立，数额是否特别巨大，是否造成特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.amountEspeciallyHuge.or f.causesEspeciallyMajorLoss).not,
      f.elementsEstablished.and
        (f.amountEspeciallyHuge.or f.causesEspeciallyMajorLoss))⟩

theorem art187_penalty_tiers_iff (f : Art187PenaltyFacts) :
    ((art187PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountEspeciallyHuge = .negated ∧
        f.causesEspeciallyMajorLoss = .negated) ∧
    ((art187PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        (f.amountEspeciallyHuge = .established ∨
          f.causesEspeciallyMajorLoss = .established)) := by
  unfold art187PenaltyTiers
  cases f with
  | mk e a b => cases e <;> cases a <;> cases b <;> decide

theorem art187_penalty_tiers_negated_iff (f : Art187PenaltyFacts) :
    ((art187PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.amountEspeciallyHuge = .established ∨
          f.causesEspeciallyMajorLoss = .established) ∧
    ((art187PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.amountEspeciallyHuge = .negated ∧ f.causesEspeciallyMajorLoss = .negated)) := by
  unfold art187PenaltyTiers
  cases f with
  | mk e a b => cases e <;> cases a <;> cases b <;> decide

theorem art187_penalty_tiers_exclusive (f : Art187PenaltyFacts) :
    ¬ ((art187PenaltyTiers.expected f).1 = .established ∧
        (art187PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e h l => cases e <;> cases h <;> cases l <;> decide

theorem art187_penalty_tiers_edges :
    (art187PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art187PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .established ∧
    (art187PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art187PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art187PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.negated, .established, .established⟩).2 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art187PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 三、第187条第1款两档有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure Art187FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art187BasicFixedTermBounds :
    LegalModel (Art187FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第187条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第187条基本档“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第187条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art187_basic_fixed_term_bounds_iff (f : Art187FixedTermFacts) :
    art187BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art187BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_basic_fixed_term_bounds_negated_iff (f : Art187FixedTermFacts) :
    art187BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art187BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_basic_fixed_term_bounds_edges :
    art187BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art187BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art187BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art187BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art187AggravatedFixedTermBounds :
    LegalModel (Art187FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第187条加重档“五年以上有期徒刑”的单一有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑部分以60个月为下限且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第187条加重档“五年以上有期徒刑”的有期徒刑部分宣告刑月数须在 60 至 180 个月之间（含本数，第45条十五年上限）；罚金不在本模型。"
     scopeNote := "只核第187条加重档有期徒刑部分的闭区间（60个月下限、第45条十五年上限180个月）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art187_aggravated_fixed_term_bounds_iff (f : Art187FixedTermFacts) :
    art187AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art187AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_aggravated_fixed_term_bounds_negated_iff (f : Art187FixedTermFacts) :
    art187AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art187AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_aggravated_fixed_term_bounds_edges :
    art187AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art187AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art187AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art187AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第187条第1款两档罚金区间：基本档二万元以上二十万元以下；加重档五万元以上五十万元以下 -/

@[legal_model] structure Art187FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art187BasicFineRange :
    LegalModel (Art187FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第187条基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第187条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art187_basic_fine_range_iff (f : Art187FineFacts) :
    art187BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art187BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_basic_fine_range_negated_iff (f : Art187FineFacts) :
    art187BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art187BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_basic_fine_range_edges :
    art187BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art187BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art187BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art187BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art187AggravatedFineRange :
    LegalModel (Art187FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金"
     methods := [.literal]
     conclusion := "第187条加重档罚金须在五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）。"
     scopeNote := "只核第187条加重档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art187_aggravated_fine_range_iff (f : Art187FineFacts) :
    art187AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art187AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_aggravated_fine_range_negated_iff (f : Art187FineFacts) :
    art187AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art187AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_aggravated_fine_range_edges :
    art187AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art187AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art187AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art187AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 五、第187条第2款：单位犯前款罪的双罚转致 -/

@[legal_model] structure Art187UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第187条第1款之罪。 -/
  commitsParagraph1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art187UnitCrime :
    LegalModel (Art187UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第187条第1款之罪的，第187条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     scopeNote := "只核第187条第2款的适用条件：单位 ∧ 犯第187条第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前款的量刑由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第187条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraph1Crime⟩

theorem art187_unit_crime_iff (f : Art187UnitCrimeFacts) :
    art187UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraph1Crime = .established := by
  unfold art187UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art187_unit_crime_negated_iff (f : Art187UnitCrimeFacts) :
    art187UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraph1Crime = .negated := by
  unfold art187UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art187_unit_crime_edges :
    art187UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art187UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art187UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art187UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art187UnitCrime.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art187Elements.reading.source.provision.article.base,
        art187Elements.reading.source.provision.paragraph),
      (art187PenaltyTiers.reading.source.provision.article.base,
        art187PenaltyTiers.reading.source.provision.paragraph),
      (art187BasicFixedTermBounds.reading.source.provision.article.base,
        art187BasicFixedTermBounds.reading.source.provision.paragraph),
      (art187AggravatedFixedTermBounds.reading.source.provision.article.base,
        art187AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art187BasicFineRange.reading.source.provision.article.base,
        art187BasicFineRange.reading.source.provision.paragraph),
      (art187AggravatedFineRange.reading.source.provision.article.base,
        art187AggravatedFineRange.reading.source.provision.paragraph),
      (art187UnitCrime.reading.source.provision.article.base,
        art187UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(187, "1"), (187, "1"), (187, "1"), (187, "1"), (187, "1"), (187, "1"), (187, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art187BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art187AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalAbsorbingCustomerFundsOffBook
