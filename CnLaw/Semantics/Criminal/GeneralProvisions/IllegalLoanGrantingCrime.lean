import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十六条：违法发放贷款罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百八十六条第一款：银行或者其他金融机构的工作人员违反国家规定发放贷款，数额巨大或者
造成重大损失的，处五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金；数额特别巨大
或者造成特别重大损失的，处五年以上有期徒刑，并处二万元以上二十万元以下罚金。
第二款：银行或者其他金融机构的工作人员违反国家规定，向关系人发放贷款的，依照前款的规定
从重处罚。
第三款：单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照前两款的规定处罚。
第四款：关系人的范围，依照《中华人民共和国商业银行法》和有关金融法规确定。

本模块核验第186条四款：第一款构成要件（银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧
发放贷款 ∧ （数额巨大 ∨ 造成重大损失））、两档法定刑（基本档与数额特别巨大或者造成特别重大
损失的加重档）、两档有期徒刑幅度（6–60 个月、60–180 个月）、两档罚金区间
（一万元以上十万元以下：1_000_000–10_000_000 分；二万元以上二十万元以下：
2_000_000–20_000_000 分）；第二款向关系人发放贷款的从重处罚适用条件；第三款单位犯罪的双罚
转致；第四款关系人范围留待《商业银行法》和有关金融法规确定。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“违反国家规定”“发放贷款”“数额巨大”
“造成重大损失”“数额特别巨大”“造成特别重大损失”“向关系人发放贷款”“关系人”“单位”
“直接负责的主管人员和其他直接责任人员”的认定（含具体数额与损失标准），拘役、罚金数额的
裁量、从重处罚的具体幅度、对单位判处罚金的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部
事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalLoanGranting

open CnLaw CnLaw.Organization

/-! ## 一、第186条第1款：违法发放贷款罪的构成要件 -/

@[legal_model] structure Art186ElementsFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  financialInstitutionStaff : FactStatus
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 发放贷款。 -/
  grantsLoans : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 造成重大损失。 -/
  causesMajorLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art186Elements :
    LegalModel (Art186ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "银行或者其他金融机构的工作人员违反国家规定发放贷款，数额巨大或者造成重大损失的"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员违反国家规定发放贷款，数额巨大或者造成重大损失的，第186条第1款违法发放贷款罪构成要件成立；主体、违规、发放贷款行为或数额巨大/造成重大损失任一要件不成立的不成立。"
     scopeNote := "只核第186条第1款构成要件：银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧ 发放贷款 ∧ （数额巨大 ∨ 造成重大损失）；“银行或者其他金融机构的工作人员”“违反国家规定”“发放贷款”“数额巨大”“造成重大损失”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否违反国家规定，是否发放贷款，是否数额巨大，是否造成重大损失。"] },
   fun f => f.financialInstitutionStaff.and
     (f.violatesStateRegulations.and (f.grantsLoans.and (f.amountHuge.or f.causesMajorLoss)))⟩

theorem art186_elements_iff (f : Art186ElementsFacts) :
    art186Elements.expected f = .established ↔
      f.financialInstitutionStaff = .established ∧
        f.violatesStateRegulations = .established ∧ f.grantsLoans = .established ∧
          (f.amountHuge = .established ∨ f.causesMajorLoss = .established) := by
  unfold art186Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff] <;> grind

theorem art186_elements_negated_iff (f : Art186ElementsFacts) :
    art186Elements.expected f = .negated ↔
      f.financialInstitutionStaff = .negated ∨ f.violatesStateRegulations = .negated ∨
        f.grantsLoans = .negated ∨
          (f.amountHuge = .negated ∧ f.causesMajorLoss = .negated) := by
  unfold art186Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff] <;> grind

theorem art186_elements_edges :
    art186Elements.expected ⟨.established, .established, .established, .negated, .established⟩ =
        .established ∧
    art186Elements.expected ⟨.established, .established, .established, .established, .negated⟩ =
        .established ∧
    art186Elements.expected ⟨.negated, .established, .established, .established, .established⟩ =
        .negated ∧
    art186Elements.expected ⟨.established, .negated, .established, .established, .established⟩ =
        .negated ∧
    art186Elements.expected ⟨.established, .established, .negated, .established, .established⟩ =
        .negated ∧
    art186Elements.expected ⟨.established, .established, .established, .negated, .negated⟩ =
        .negated ∧
    art186Elements.expected ⟨.undetermined, .established, .established, .established, .established⟩ =
        .undetermined ∧
    art186Elements.expected ⟨.established, .established, .established, .negated, .undetermined⟩ =
        .undetermined ∧
    art186Elements.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
        .undetermined := by
  decide

/-! ## 二、第186条第1款两档法定刑：基本档与数额特别巨大或者造成特别重大损失加重档 -/

@[legal_model] structure Art186PenaltyFacts where
  /-- 第186条第1款基本构成要件成立（含数额巨大或者造成重大损失）。 -/
  elementsEstablished : FactStatus
  /-- 数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  /-- 造成特别重大损失。 -/
  causesEspeciallyMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第186条第1款两档法定刑分量：第一分量为“处五年以下有期徒刑或者拘役，并处一万元以上
十万元以下罚金”基本档，第二分量为“数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，
并处二万元以上二十万元以下罚金”加重档。加重档情节成立时优先适用加重档，两档互斥。 -/
@[legal_model] def art186PenaltyTiers :
    LegalModel (Art186PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "银行或者其他金融机构的工作人员违反国家规定发放贷款，数额巨大或者造成重大损失的，处五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金；数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处二万元以上二十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第186条第1款基本构成要件成立且数额特别巨大、造成特别重大损失均为否定 → 基本档（五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金）；构成要件成立且数额特别巨大或者造成特别重大损失 → 加重档（五年以上有期徒刑，并处二万元以上二十万元以下罚金）；两档互斥。"
     scopeNote := "只核第186条第1款两档法定刑选择：数额特别巨大或者造成特别重大损失成立进入加重档，否定且基本构成要件成立为基本档；拘役、罚金具体适用、从重处罚幅度与宣告刑裁量不在本模型。"
     externalFacts := ["第186条第1款基本构成要件是否成立，数额是否特别巨大，是否造成特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.amountEspeciallyHuge.or f.causesEspeciallyMajorLoss).not,
      f.elementsEstablished.and
        (f.amountEspeciallyHuge.or f.causesEspeciallyMajorLoss))⟩

theorem art186_penalty_tiers_iff (f : Art186PenaltyFacts) :
    ((art186PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountEspeciallyHuge = .negated ∧
        f.causesEspeciallyMajorLoss = .negated) ∧
    ((art186PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        (f.amountEspeciallyHuge = .established ∨
          f.causesEspeciallyMajorLoss = .established)) := by
  unfold art186PenaltyTiers
  cases f with
  | mk e a b => cases e <;> cases a <;> cases b <;> decide

theorem art186_penalty_tiers_negated_iff (f : Art186PenaltyFacts) :
    ((art186PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.amountEspeciallyHuge = .established ∨
          f.causesEspeciallyMajorLoss = .established) ∧
    ((art186PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.amountEspeciallyHuge = .negated ∧ f.causesEspeciallyMajorLoss = .negated)) := by
  unfold art186PenaltyTiers
  cases f with
  | mk e a b => cases e <;> cases a <;> cases b <;> decide

theorem art186_penalty_tiers_exclusive (f : Art186PenaltyFacts) :
    ¬ ((art186PenaltyTiers.expected f).1 = .established ∧
        (art186PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e h l => cases e <;> cases h <;> cases l <;> decide

theorem art186_penalty_tiers_edges :
    (art186PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art186PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art186PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art186PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .established ∧
    (art186PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art186PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art186PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art186PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art186PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art186PenaltyTiers.expected ⟨.negated, .established, .established⟩).2 = .negated ∧
    (art186PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art186PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 三、第186条第1款两档有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure Art186FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art186BasicFixedTermBounds :
    LegalModel (Art186FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "处五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第186条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第186条基本档“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第186条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art186_basic_fixed_term_bounds_iff (f : Art186FixedTermFacts) :
    art186BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art186BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art186_basic_fixed_term_bounds_negated_iff (f : Art186FixedTermFacts) :
    art186BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art186BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art186_basic_fixed_term_bounds_edges :
    art186BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art186BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art186BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art186BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art186AggravatedFixedTermBounds :
    LegalModel (Art186FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第186条加重档“五年以上有期徒刑”的单一有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑部分以60个月为下限且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第186条加重档“五年以上有期徒刑”的有期徒刑部分宣告刑月数须在 60 至 180 个月之间（含本数，第45条十五年上限）；罚金不在本模型。"
     scopeNote := "只核第186条加重档有期徒刑部分的闭区间（60个月下限、第45条十五年上限180个月）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art186_aggravated_fixed_term_bounds_iff (f : Art186FixedTermFacts) :
    art186AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art186AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art186_aggravated_fixed_term_bounds_negated_iff (f : Art186FixedTermFacts) :
    art186AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art186AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art186_aggravated_fixed_term_bounds_edges :
    art186AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art186AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art186AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art186AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第186条第1款两档罚金区间：基本档一万元以上十万元以下；加重档二万元以上二十万元以下 -/

@[legal_model] structure Art186FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art186BasicFineRange :
    LegalModel (Art186FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "并处一万元以上十万元以下罚金"
     methods := [.literal]
     conclusion := "第186条基本档罚金须在一万元以上十万元以下（1_000_000 ≤ 罚金 ≤ 10_000_000 分，含本数）。"
     scopeNote := "只核第186条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000))⟩

theorem art186_basic_fine_range_iff (f : Art186FineFacts) :
    art186BasicFineRange.expected f = .established ↔
      1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000 := by
  unfold art186BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art186_basic_fine_range_negated_iff (f : Art186FineFacts) :
    art186BasicFineRange.expected f = .negated ↔
      f.fineFen < 1_000_000 ∨ 10_000_000 < f.fineFen := by
  unfold art186BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art186_basic_fine_range_edges :
    art186BasicFineRange.expected ⟨999_999⟩ = .negated ∧
    art186BasicFineRange.expected ⟨1_000_000⟩ = .established ∧
    art186BasicFineRange.expected ⟨10_000_000⟩ = .established ∧
    art186BasicFineRange.expected ⟨10_000_001⟩ = .negated := by
  decide

@[legal_model] def art186AggravatedFineRange :
    LegalModel (Art186FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "1"
       "数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第186条加重档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第186条加重档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art186_aggravated_fine_range_iff (f : Art186FineFacts) :
    art186AggravatedFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art186AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art186_aggravated_fine_range_negated_iff (f : Art186FineFacts) :
    art186AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art186AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art186_aggravated_fine_range_edges :
    art186AggravatedFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art186AggravatedFineRange.expected ⟨2_000_000⟩ = .established ∧
    art186AggravatedFineRange.expected ⟨20_000_000⟩ = .established ∧
    art186AggravatedFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

/-! ## 五、第186条第2款：向关系人发放贷款的从重处罚适用条件 -/

@[legal_model] structure Art186RelatedPartyFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  financialInstitutionStaff : FactStatus
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 向关系人发放贷款。 -/
  issuesLoansToRelatedParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art186RelatedPartyLoan :
    LegalModel (Art186RelatedPartyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "2"
       "银行或者其他金融机构的工作人员违反国家规定，向关系人发放贷款的，依照前款的规定从重处罚"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员违反国家规定，向关系人发放贷款的，第186条第2款成立：依照第186条第1款的规定从重处罚；第186条第4款规定关系人的范围依照《中华人民共和国商业银行法》和有关金融法规确定。"
     scopeNote := "只核第186条第2款的适用条件：银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧ 向关系人发放贷款；“关系人”的范围依第186条第4款由《中华人民共和国商业银行法》和有关金融法规确定，从重处罚的具体幅度不在本模型。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否违反国家规定，是否向关系人发放贷款。"] },
   fun f => f.financialInstitutionStaff.and
     (f.violatesStateRegulations.and f.issuesLoansToRelatedParty)⟩

theorem art186_related_party_loan_iff (f : Art186RelatedPartyFacts) :
    art186RelatedPartyLoan.expected f = .established ↔
      f.financialInstitutionStaff = .established ∧
        f.violatesStateRegulations = .established ∧
          f.issuesLoansToRelatedParty = .established := by
  unfold art186RelatedPartyLoan
  simp only [FactStatus.and_eq_established_iff]

theorem art186_related_party_loan_negated_iff (f : Art186RelatedPartyFacts) :
    art186RelatedPartyLoan.expected f = .negated ↔
      f.financialInstitutionStaff = .negated ∨
        f.violatesStateRegulations = .negated ∨
          f.issuesLoansToRelatedParty = .negated := by
  unfold art186RelatedPartyLoan
  simp only [FactStatus.and_eq_negated_iff]

theorem art186_related_party_loan_edges :
    art186RelatedPartyLoan.expected ⟨.established, .established, .established⟩ = .established ∧
    art186RelatedPartyLoan.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art186RelatedPartyLoan.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art186RelatedPartyLoan.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art186RelatedPartyLoan.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 六、第186条第3款：单位犯前两款罪的双罚转致 -/

@[legal_model] structure Art186UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第186条第1款之罪。 -/
  commitsPara1Crime : FactStatus
  /-- 犯第186条第2款之罪。 -/
  commitsPara2Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art186UnitCrime :
    LegalModel (Art186UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 186 "3"
       "单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前两款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第186条第1款或者第2款之罪的，第186条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前两款的规定处罚。"
     scopeNote := "只核第186条第3款的适用条件：单位 ∧ （犯第186条第1款罪 ∨ 犯第186条第2款罪）；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前两款的量刑由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第186条第1款之罪，是否犯第186条第2款之罪。"] },
   fun f => f.isUnit.and (f.commitsPara1Crime.or f.commitsPara2Crime)⟩

theorem art186_unit_crime_iff (f : Art186UnitCrimeFacts) :
    art186UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧
        (f.commitsPara1Crime = .established ∨ f.commitsPara2Crime = .established) := by
  unfold art186UnitCrime
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art186_unit_crime_negated_iff (f : Art186UnitCrimeFacts) :
    art186UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨
        (f.commitsPara1Crime = .negated ∧ f.commitsPara2Crime = .negated) := by
  unfold art186UnitCrime
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art186_unit_crime_edges :
    art186UnitCrime.expected ⟨.established, .established, .negated⟩ = .established ∧
    art186UnitCrime.expected ⟨.established, .negated, .established⟩ = .established ∧
    art186UnitCrime.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art186UnitCrime.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art186UnitCrime.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art186UnitCrime.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art186Elements.reading.source.provision.article.base,
        art186Elements.reading.source.provision.paragraph),
      (art186PenaltyTiers.reading.source.provision.article.base,
        art186PenaltyTiers.reading.source.provision.paragraph),
      (art186BasicFixedTermBounds.reading.source.provision.article.base,
        art186BasicFixedTermBounds.reading.source.provision.paragraph),
      (art186AggravatedFixedTermBounds.reading.source.provision.article.base,
        art186AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art186BasicFineRange.reading.source.provision.article.base,
        art186BasicFineRange.reading.source.provision.paragraph),
      (art186AggravatedFineRange.reading.source.provision.article.base,
        art186AggravatedFineRange.reading.source.provision.paragraph),
      (art186RelatedPartyLoan.reading.source.provision.article.base,
        art186RelatedPartyLoan.reading.source.provision.paragraph),
      (art186UnitCrime.reading.source.provision.article.base,
        art186UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(186, "1"), (186, "1"), (186, "1"), (186, "1"), (186, "1"), (186, "1"), (186, "2"),
        (186, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art186BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art186AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalIllegalLoanGranting
