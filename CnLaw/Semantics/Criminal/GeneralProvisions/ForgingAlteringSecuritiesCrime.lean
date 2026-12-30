import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十八条：伪造、变造国家有价证券罪；伪造、变造股票、公司、企业债券罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十八条第一款：伪造、变造国库券或者国家发行的其他有价证券，数额较大的，
处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；数额巨大的，
处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，
处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。
第二款：伪造、变造股票或者公司、企业债券，数额较大的，处三年以下有期徒刑或者拘役，
并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，
并处二万元以上二十万元以下罚金。
第三款：单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照前两款的规定处罚。

本模块核验第178条三款：第一款（伪造、变造国库券或者国家发行的其他有价证券）的构成要件
（伪造或变造 ∧ 国库券或国家发行的其他有价证券 ∧ 数额较大）、三档法定刑、三档有期徒刑
幅度（6–36、36–120、120–180 个月）与两档罚金区间（二万元以上二十万元以下、五万元以上
五十万元以下）；第二款（伪造、变造股票或者公司、企业债券）的构成要件（伪造或变造 ∧ 股票
或公司、企业债券 ∧ 数额较大）、两档法定刑、两档有期徒刑幅度（6–36、36–120 个月）与两档
罚金区间（一万元以上十万元以下、二万元以上二十万元以下）；第三款单位犯罪的双罚转致。
金额以整数分精确表示（1元=100分），有期徒刑依第45条、第99条按月折算核验。

本模块不认定立法缺陷。“伪造”“变造”“国库券”“国家发行的其他有价证券”“股票”“公司、企业债券”
“数额较大”“数额巨大”“数额特别巨大”“单位”“直接负责的主管人员和其他直接责任人员”的认定
（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForgingAlteringSecurities

open CnLaw CnLaw.Organization

/-! ## 一、第178条第1款：伪造、变造国家有价证券罪的构成要件 -/

@[legal_model] structure Art178Para1ElementsFacts where
  /-- 伪造。 -/
  forges : FactStatus
  /-- 变造。 -/
  alters : FactStatus
  /-- 国库券。 -/
  treasuryBonds : FactStatus
  /-- 国家发行的其他有价证券。 -/
  otherStateSecurities : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art178Para1Elements :
    LegalModel (Art178Para1ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "伪造、变造国库券或者国家发行的其他有价证券，数额较大的"
     methods := [.literal]
     conclusion := "伪造或者变造国库券或者国家发行的其他有价证券，数额较大的，第178条第1款伪造、变造国家有价证券罪构成要件成立；行为（伪造或变造）、对象（国库券或国家发行的其他有价证券）、数额较大任一要件不成立的不成立。"
     scopeNote := "只核第178条第1款构成要件：（伪造 ∨ 变造） ∧ （国库券 ∨ 国家发行的其他有价证券） ∧ 数额较大；“伪造”“变造”“国库券”“国家发行的其他有价证券”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否伪造，是否变造，对象是否国库券，是否国家发行的其他有价证券，是否达到数额较大。"] },
   fun f => (f.forges.or f.alters).and
     ((f.treasuryBonds.or f.otherStateSecurities).and f.amountRelativelyLarge)⟩

theorem art178_para1_elements_iff (f : Art178Para1ElementsFacts) :
    art178Para1Elements.expected f = .established ↔
      (f.forges = .established ∨ f.alters = .established) ∧
        (f.treasuryBonds = .established ∨ f.otherStateSecurities = .established) ∧
          f.amountRelativelyLarge = .established := by
  unfold art178Para1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art178_para1_elements_negated_iff (f : Art178Para1ElementsFacts) :
    art178Para1Elements.expected f = .negated ↔
      (f.forges = .negated ∧ f.alters = .negated) ∨
        (f.treasuryBonds = .negated ∧ f.otherStateSecurities = .negated) ∨
          f.amountRelativelyLarge = .negated := by
  unfold art178Para1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art178_para1_elements_edges :
    art178Para1Elements.expected ⟨.established, .established, .established, .established, .established⟩ =
        .established ∧
    art178Para1Elements.expected ⟨.established, .negated, .established, .established, .established⟩ =
        .established ∧
    art178Para1Elements.expected ⟨.negated, .negated, .established, .established, .established⟩ =
        .negated ∧
    art178Para1Elements.expected ⟨.negated, .established, .established, .established, .established⟩ =
        .established ∧
    art178Para1Elements.expected ⟨.negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art178Para1Elements.expected ⟨.negated, .negated, .negated, .established, .established⟩ =
        .negated ∧
    art178Para1Elements.expected ⟨.negated, .negated, .established, .established, .negated⟩ =
        .negated ∧
    art178Para1Elements.expected ⟨.undetermined, .negated, .established, .established, .established⟩ =
        .undetermined ∧
    art178Para1Elements.expected ⟨.negated, .negated, .undetermined, .established, .established⟩ =
        .negated ∧
    art178Para1Elements.expected ⟨.established, .negated, .undetermined, .negated, .established⟩ =
        .undetermined := by
  decide

/-! ## 二、第178条第1款三档法定刑：基本档、数额巨大档与数额特别巨大档 -/

@[legal_model] structure Art178Para1PenaltyFacts where
  /-- 第178条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第178条第1款三档法定刑分量：第一分量为“数额较大的，处三年以下有期徒刑或者拘役，
并处或者单处二万元以上二十万元以下罚金”基本档，第二分量为“数额巨大的，处三年以上十年以下
有期徒刑，并处五万元以上五十万元以下罚金”数额巨大档，第三分量为“数额特别巨大的，
处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产”数额特别巨大档。
数额特别巨大优先于数额巨大，三档互斥。 -/
@[legal_model] def art178Para1PenaltyTiers :
    LegalModel (Art178Para1PenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "伪造、变造国库券或者国家发行的其他有价证券，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "第178条第1款构成要件成立且数额巨大、数额特别巨大均为否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金）；构成要件成立且数额巨大成立、数额特别巨大否定 → 数额巨大档（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立且数额特别巨大成立 → 数额特别巨大档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第178条第1款三档法定刑选择：数额特别巨大优先于数额巨大，三档按特别巨大 → 巨大 → 基本档排他划分；拘役、无期徒刑、没收财产、罚金具体适用与宣告刑裁量不在本模型。"
     externalFacts := ["第178条第1款构成要件是否成立，数额是否巨大，数额是否特别巨大。"] },
   fun f =>
     (f.elementsEstablished.and (f.amountHuge.not.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and (f.amountHuge.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and f.amountEspeciallyHuge)⟩

theorem art178_para1_penalty_tiers_iff (f : Art178Para1PenaltyFacts) :
    ((art178Para1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art178Para1PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .established ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art178Para1PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.amountEspeciallyHuge = .established) := by
  unfold art178Para1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art178_para1_penalty_tiers_negated_iff (f : Art178Para1PenaltyFacts) :
    ((art178Para1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art178Para1PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art178Para1PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountEspeciallyHuge = .negated) := by
  unfold art178Para1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art178_para1_penalty_tiers_exclusive (f : Art178Para1PenaltyFacts) :
    ¬ ((art178Para1PenaltyTiers.expected f).1 = .established ∧
        (art178Para1PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art178Para1PenaltyTiers.expected f).1 = .established ∧
        (art178Para1PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art178Para1PenaltyTiers.expected f).2.1 = .established ∧
        (art178Para1PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e h t => cases e <;> cases h <;> cases t <;> decide

theorem art178_para1_penalty_tiers_edges :
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art178Para1PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art178Para1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第178条第1款三档有期徒刑幅度：基本档 6–36 月、数额巨大档 36–120 月、数额特别巨大档有期徒刑部分 120–180 月（第45条、第99条） -/

@[legal_model] structure Art178FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art178Para1BasicFixedTermBounds :
    LegalModel (Art178FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "数额较大的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第178条第1款基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第178条第1款基本档“三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第178条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art178_para1_basic_fixed_term_bounds_iff (f : Art178FixedTermFacts) :
    art178Para1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art178Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para1_basic_fixed_term_bounds_negated_iff (f : Art178FixedTermFacts) :
    art178Para1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art178Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para1_basic_fixed_term_bounds_edges :
    art178Para1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art178Para1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art178Para1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art178Para1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art178Para1HugeFixedTermBounds :
    LegalModel (Art178FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第178条第1款数额巨大档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第178条第1款数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第178条第1款数额巨大档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art178_para1_huge_fixed_term_bounds_iff (f : Art178FixedTermFacts) :
    art178Para1HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art178Para1HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para1_huge_fixed_term_bounds_negated_iff (f : Art178FixedTermFacts) :
    art178Para1HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art178Para1HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para1_huge_fixed_term_bounds_edges :
    art178Para1HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art178Para1HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art178Para1HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art178Para1HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art178Para1EspeciallyHugeFixedTermBounds :
    LegalModel (Art178FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第178条第1款数额特别巨大档有期徒刑部分上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑部分以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第178条第1款数额特别巨大档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第178条第1款数额特别巨大档有期徒刑部分的闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（无期徒刑不在本模型）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art178_para1_especially_huge_fixed_term_bounds_iff (f : Art178FixedTermFacts) :
    art178Para1EspeciallyHugeFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art178Para1EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para1_especially_huge_fixed_term_bounds_negated_iff
    (f : Art178FixedTermFacts) :
    art178Para1EspeciallyHugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art178Para1EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para1_especially_huge_fixed_term_bounds_edges :
    art178Para1EspeciallyHugeFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art178Para1EspeciallyHugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art178Para1EspeciallyHugeFixedTermBounds.expected ⟨180⟩ = .established ∧
    art178Para1EspeciallyHugeFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第178条第1款两档罚金区间：基本档二万元以上二十万元以下；数额巨大档与数额特别巨大档五万元以上五十万元以下 -/

@[legal_model] structure Art178FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art178Para1BasicFineRange :
    LegalModel (Art178FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "并处或者单处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第178条第1款基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）；条文“并处或者单处”允许单处罚金，本模型只核罚金数额区间。"
     scopeNote := "只核第178条第1款基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art178_para1_basic_fine_range_iff (f : Art178FineFacts) :
    art178Para1BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art178Para1BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para1_basic_fine_range_negated_iff (f : Art178FineFacts) :
    art178Para1BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art178Para1BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para1_basic_fine_range_edges :
    art178Para1BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art178Para1BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art178Para1BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art178Para1BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art178Para1AggravatedFineRange :
    LegalModel (Art178FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第178条第1款数额巨大档与数额特别巨大档罚金均为五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；数额特别巨大档的“没收财产”不在本模型。"
     scopeNote := "只核第178条第1款数额巨大档与数额特别巨大档“五万元以上五十万元以下”罚金幅度（两档数值区间相同）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art178_para1_aggravated_fine_range_iff (f : Art178FineFacts) :
    art178Para1AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art178Para1AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para1_aggravated_fine_range_negated_iff (f : Art178FineFacts) :
    art178Para1AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art178Para1AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para1_aggravated_fine_range_edges :
    art178Para1AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art178Para1AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art178Para1AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art178Para1AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 五、第178条第2款：伪造、变造股票、公司、企业债券罪的构成要件 -/

@[legal_model] structure Art178Para2ElementsFacts where
  /-- 伪造。 -/
  forges : FactStatus
  /-- 变造。 -/
  alters : FactStatus
  /-- 股票。 -/
  stocks : FactStatus
  /-- 公司、企业债券。 -/
  companyOrEnterpriseBonds : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art178Para2Elements :
    LegalModel (Art178Para2ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "伪造、变造股票或者公司、企业债券，数额较大的"
     methods := [.literal]
     conclusion := "伪造或者变造股票或者公司、企业债券，数额较大的，第178条第2款伪造、变造股票、公司、企业债券罪构成要件成立；行为（伪造或变造）、对象（股票或公司、企业债券）、数额较大任一要件不成立的不成立。"
     scopeNote := "只核第178条第2款构成要件：（伪造 ∨ 变造） ∧ （股票 ∨ 公司、企业债券） ∧ 数额较大；“伪造”“变造”“股票”“公司、企业债券”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否伪造，是否变造，对象是否股票，是否公司、企业债券，是否达到数额较大。"] },
   fun f => (f.forges.or f.alters).and
     ((f.stocks.or f.companyOrEnterpriseBonds).and f.amountRelativelyLarge)⟩

theorem art178_para2_elements_iff (f : Art178Para2ElementsFacts) :
    art178Para2Elements.expected f = .established ↔
      (f.forges = .established ∨ f.alters = .established) ∧
        (f.stocks = .established ∨ f.companyOrEnterpriseBonds = .established) ∧
          f.amountRelativelyLarge = .established := by
  unfold art178Para2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art178_para2_elements_negated_iff (f : Art178Para2ElementsFacts) :
    art178Para2Elements.expected f = .negated ↔
      (f.forges = .negated ∧ f.alters = .negated) ∨
        (f.stocks = .negated ∧ f.companyOrEnterpriseBonds = .negated) ∨
          f.amountRelativelyLarge = .negated := by
  unfold art178Para2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art178_para2_elements_edges :
    art178Para2Elements.expected ⟨.established, .established, .established, .established, .established⟩ =
        .established ∧
    art178Para2Elements.expected ⟨.established, .negated, .established, .established, .established⟩ =
        .established ∧
    art178Para2Elements.expected ⟨.negated, .negated, .established, .established, .established⟩ =
        .negated ∧
    art178Para2Elements.expected ⟨.negated, .established, .established, .established, .established⟩ =
        .established ∧
    art178Para2Elements.expected ⟨.negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art178Para2Elements.expected ⟨.negated, .negated, .negated, .established, .established⟩ =
        .negated ∧
    art178Para2Elements.expected ⟨.negated, .negated, .established, .established, .negated⟩ =
        .negated ∧
    art178Para2Elements.expected ⟨.undetermined, .negated, .established, .established, .established⟩ =
        .undetermined ∧
    art178Para2Elements.expected ⟨.negated, .negated, .undetermined, .established, .established⟩ =
        .negated ∧
    art178Para2Elements.expected ⟨.established, .negated, .undetermined, .negated, .established⟩ =
        .undetermined := by
  decide

/-! ## 六、第178条第2款两档法定刑：基本档与数额巨大档 -/

@[legal_model] structure Art178Para2PenaltyFacts where
  /-- 第178条第2款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第178条第2款两档法定刑分量：第一分量为“数额较大的，处三年以下有期徒刑或者拘役，
并处或者单处一万元以上十万元以下罚金”基本档，第二分量为“数额巨大的，处三年以上十年以下
有期徒刑，并处二万元以上二十万元以下罚金”数额巨大档。两档互斥。 -/
@[legal_model] def art178Para2PenaltyTiers :
    LegalModel (Art178Para2PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "伪造、变造股票或者公司、企业债券，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第178条第2款构成要件成立且数额巨大否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金）；构成要件成立且数额巨大成立 → 数额巨大档（三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金）；两档互斥。"
     scopeNote := "只核第178条第2款两档法定刑选择：数额巨大成立进入数额巨大档，否定且构成要件成立为基本档；拘役、罚金具体适用与宣告刑裁量不在本模型。"
     externalFacts := ["第178条第2款构成要件是否成立，数额是否巨大。"] },
   fun f => (f.elementsEstablished.and f.amountHuge.not,
      f.elementsEstablished.and f.amountHuge)⟩

theorem art178_para2_penalty_tiers_iff (f : Art178Para2PenaltyFacts) :
    ((art178Para2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated) ∧
    ((art178Para2PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .established) := by
  unfold art178Para2PenaltyTiers
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art178_para2_penalty_tiers_negated_iff (f : Art178Para2PenaltyFacts) :
    ((art178Para2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established) ∧
    ((art178Para2PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated) := by
  unfold art178Para2PenaltyTiers
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art178_para2_penalty_tiers_exclusive (f : Art178Para2PenaltyFacts) :
    ¬ ((art178Para2PenaltyTiers.expected f).1 = .established ∧
        (art178Para2PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art178_para2_penalty_tiers_edges :
    (art178Para2PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art178Para2PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art178Para2PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art178Para2PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art178Para2PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art178Para2PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art178Para2PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art178Para2PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 七、第178条第2款两档有期徒刑幅度：基本档 6–36 月、数额巨大档 36–120 月 -/

@[legal_model] def art178Para2BasicFixedTermBounds :
    LegalModel (Art178FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第178条第2款基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第178条第2款基本档“三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第178条第2款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art178_para2_basic_fixed_term_bounds_iff (f : Art178FixedTermFacts) :
    art178Para2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art178Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para2_basic_fixed_term_bounds_negated_iff (f : Art178FixedTermFacts) :
    art178Para2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art178Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para2_basic_fixed_term_bounds_edges :
    art178Para2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art178Para2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art178Para2BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art178Para2BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art178Para2HugeFixedTermBounds :
    LegalModel (Art178FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第178条第2款数额巨大档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第178条第2款数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第178条第2款数额巨大档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art178_para2_huge_fixed_term_bounds_iff (f : Art178FixedTermFacts) :
    art178Para2HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art178Para2HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para2_huge_fixed_term_bounds_negated_iff (f : Art178FixedTermFacts) :
    art178Para2HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art178Para2HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para2_huge_fixed_term_bounds_edges :
    art178Para2HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art178Para2HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art178Para2HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art178Para2HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 八、第178条第2款两档罚金区间：基本档一万元以上十万元以下；数额巨大档二万元以上二十万元以下 -/

@[legal_model] def art178Para2BasicFineRange :
    LegalModel (Art178FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "并处或者单处一万元以上十万元以下罚金"
     methods := [.literal]
     conclusion := "第178条第2款基本档罚金须在一万元以上十万元以下（1_000_000 ≤ 罚金 ≤ 10_000_000 分，含本数）；条文“并处或者单处”允许单处罚金，本模型只核罚金数额区间。"
     scopeNote := "只核第178条第2款基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000))⟩

theorem art178_para2_basic_fine_range_iff (f : Art178FineFacts) :
    art178Para2BasicFineRange.expected f = .established ↔
      1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000 := by
  unfold art178Para2BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para2_basic_fine_range_negated_iff (f : Art178FineFacts) :
    art178Para2BasicFineRange.expected f = .negated ↔
      f.fineFen < 1_000_000 ∨ 10_000_000 < f.fineFen := by
  unfold art178Para2BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para2_basic_fine_range_edges :
    art178Para2BasicFineRange.expected ⟨999_999⟩ = .negated ∧
    art178Para2BasicFineRange.expected ⟨1_000_000⟩ = .established ∧
    art178Para2BasicFineRange.expected ⟨10_000_000⟩ = .established ∧
    art178Para2BasicFineRange.expected ⟨10_000_001⟩ = .negated := by
  decide

@[legal_model] def art178Para2HugeFineRange :
    LegalModel (Art178FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "2"
       "数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第178条第2款数额巨大档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第178条第2款数额巨大档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art178_para2_huge_fine_range_iff (f : Art178FineFacts) :
    art178Para2HugeFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art178Para2HugeFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art178_para2_huge_fine_range_negated_iff (f : Art178FineFacts) :
    art178Para2HugeFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art178Para2HugeFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art178_para2_huge_fine_range_edges :
    art178Para2HugeFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art178Para2HugeFineRange.expected ⟨2_000_000⟩ = .established ∧
    art178Para2HugeFineRange.expected ⟨20_000_000⟩ = .established ∧
    art178Para2HugeFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

/-! ## 九、第178条第3款：单位犯前两款罪的双罚转致 -/

@[legal_model] structure Art178UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第178条第1款之罪。 -/
  commitsPara1Crime : FactStatus
  /-- 犯第178条第2款之罪。 -/
  commitsPara2Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art178UnitCrime :
    LegalModel (Art178UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 178 "3"
       "单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前两款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第178条第1款或者第2款之罪的，第178条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第178条第1款或者第2款的规定处罚。"
     scopeNote := "只核第178条第3款的适用条件：单位 ∧ （犯第178条第1款罪 ∨ 犯第178条第2款罪）；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前两款的具体量刑由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第178条第1款之罪，是否犯第178条第2款之罪。"] },
   fun f => f.isUnit.and (f.commitsPara1Crime.or f.commitsPara2Crime)⟩

theorem art178_unit_crime_iff (f : Art178UnitCrimeFacts) :
    art178UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧
        (f.commitsPara1Crime = .established ∨ f.commitsPara2Crime = .established) := by
  unfold art178UnitCrime
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art178_unit_crime_negated_iff (f : Art178UnitCrimeFacts) :
    art178UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨
        (f.commitsPara1Crime = .negated ∧ f.commitsPara2Crime = .negated) := by
  unfold art178UnitCrime
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art178_unit_crime_edges :
    art178UnitCrime.expected ⟨.established, .established, .negated⟩ = .established ∧
    art178UnitCrime.expected ⟨.established, .negated, .established⟩ = .established ∧
    art178UnitCrime.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art178UnitCrime.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art178UnitCrime.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art178UnitCrime.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art178Para1Elements.reading.source.provision.article.base,
        art178Para1Elements.reading.source.provision.paragraph),
      (art178Para1PenaltyTiers.reading.source.provision.article.base,
        art178Para1PenaltyTiers.reading.source.provision.paragraph),
      (art178Para1BasicFixedTermBounds.reading.source.provision.article.base,
        art178Para1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art178Para1HugeFixedTermBounds.reading.source.provision.article.base,
        art178Para1HugeFixedTermBounds.reading.source.provision.paragraph),
      (art178Para1EspeciallyHugeFixedTermBounds.reading.source.provision.article.base,
        art178Para1EspeciallyHugeFixedTermBounds.reading.source.provision.paragraph),
      (art178Para1BasicFineRange.reading.source.provision.article.base,
        art178Para1BasicFineRange.reading.source.provision.paragraph),
      (art178Para1AggravatedFineRange.reading.source.provision.article.base,
        art178Para1AggravatedFineRange.reading.source.provision.paragraph),
      (art178Para2Elements.reading.source.provision.article.base,
        art178Para2Elements.reading.source.provision.paragraph),
      (art178Para2PenaltyTiers.reading.source.provision.article.base,
        art178Para2PenaltyTiers.reading.source.provision.paragraph),
      (art178Para2BasicFixedTermBounds.reading.source.provision.article.base,
        art178Para2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art178Para2HugeFixedTermBounds.reading.source.provision.article.base,
        art178Para2HugeFixedTermBounds.reading.source.provision.paragraph),
      (art178Para2BasicFineRange.reading.source.provision.article.base,
        art178Para2BasicFineRange.reading.source.provision.paragraph),
      (art178Para2HugeFineRange.reading.source.provision.article.base,
        art178Para2HugeFineRange.reading.source.provision.paragraph),
      (art178UnitCrime.reading.source.provision.article.base,
        art178UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(178, "1"), (178, "1"), (178, "1"), (178, "1"), (178, "1"), (178, "1"), (178, "1"),
        (178, "2"), (178, "2"), (178, "2"), (178, "2"), (178, "2"), (178, "2"),
        (178, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art178Para1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art178Para1HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art178Para1EspeciallyHugeFixedTermBounds.supporting.map
      (fun s => s.provision.article.base) = [45, 99] := rfl
example :
    art178Para2BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art178Para2HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalForgingAlteringSecurities
