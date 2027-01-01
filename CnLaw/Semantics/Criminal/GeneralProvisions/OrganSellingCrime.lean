import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百三十四条之一：组织出卖人体器官罪及相关转致

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百三十四条之一：

组织他人出卖人体器官的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。

未经本人同意摘取其器官，或者摘取不满十八周岁的人的器官，或者强迫、欺骗他人捐献器官的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。

违背本人生前意愿摘取其尸体器官，或者本人生前未表示同意，违反国家规定，违背其近亲属意愿摘取其尸体器官的，依照本法第三百零二条的规定定罪处罚。

本模块按「构成要件与两档法定刑 → 有期徒刑幅度 → 第二、三款转致」核验第234条之一：
第一款：组织他人出卖人体器官 ∧ 情节未达严重 → 五年以下有期徒刑并处罚金；情节严重 → 五年以上有期徒刑，并处罚金或者没收财产（没收财产不在本模型）；两档互斥；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月；五年以上 = 60–180 个月，第45条十五年上限）；
第二款：未经本人同意摘取其器官 ∨ 摘取不满十八周岁的人的器官 ∨ 强迫、欺骗他人捐献器官 → 依照第234条、第232条的规定定罪处罚；另以年龄数值模型核“不满十八周岁”（年龄 < 18）；
第三款：违背本人生前意愿摘取尸体器官 ∨ （本人生前未表示同意 ∧ 违反国家规定 ∧ 违背其近亲属意愿）摘取尸体器官 → 依照第302条的规定定罪处罚。

本模块不认定立法缺陷。“组织他人出卖人体器官”“情节严重”“未经本人同意”“强迫、欺骗”“生前意愿”“违反国家规定”“近亲属”的认定，第234条、第232条、第302条的构成要件与量刑，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganSelling

open CnLaw CnLaw.Organization

/-! ## 一、第234条之一第一款：组织他人出卖人体器官的两档法定刑 -/

@[legal_model] structure OrganSellingFacts where
  /-- 组织他人出卖人体器官。 -/
  organizesOthersToSellOrgans : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第234条之一第一款两档法定刑：第一分量为“组织他人出卖人体器官（情节未达严重）的，处五年以下有期徒刑，并处罚金”基本档，
第二分量为“情节严重的，处五年以上有期徒刑，并处罚金或者没收财产”加重档（没收财产不在本模型）。 -/
@[legal_model] def art234_1PenaltyTiers :
    LegalModel (OrganSellingFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "1"
       "组织他人出卖人体器官的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "组织他人出卖人体器官 ∧ 情节未达严重的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产（没收财产不在本模型）；两档互斥。"
     scopeNote := "只核第234条之一第一款基本档与情节严重档的选择：“组织他人出卖人体器官”“情节严重”的认定与宣告刑裁量由外部核定；没收财产不在本模型。"
     externalFacts := ["是否组织他人出卖人体器官，是否情节严重。"] },
   fun f =>
     (f.organizesOthersToSellOrgans.and f.seriousCircumstances.not,
      f.organizesOthersToSellOrgans.and f.seriousCircumstances)⟩

theorem art234_1_penalty_tiers_iff (f : OrganSellingFacts) :
    ((art234_1PenaltyTiers.expected f).1 = .established ↔
      f.organizesOthersToSellOrgans = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art234_1PenaltyTiers.expected f).2 = .established ↔
      f.organizesOthersToSellOrgans = .established ∧ f.seriousCircumstances = .established) := by
  unfold art234_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art234_1_penalty_tiers_negated_iff (f : OrganSellingFacts) :
    ((art234_1PenaltyTiers.expected f).1 = .negated ↔
      f.organizesOthersToSellOrgans = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art234_1PenaltyTiers.expected f).2 = .negated ↔
      f.organizesOthersToSellOrgans = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art234_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art234_1_penalty_tiers_exclusive (f : OrganSellingFacts) :
    ¬ ((art234_1PenaltyTiers.expected f).1 = .established ∧
        (art234_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk o s => cases o <;> cases s <;> decide

theorem art234_1_penalty_tiers_edges :
    (art234_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art234_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art234_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art234_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art234_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art234_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art234_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art234_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第234条之一第一款有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure OrganSellingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art234_1BasicFixedTermBounds :
    LegalModel (OrganSellingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "1"
       "处五年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第234条之一基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第234条之一第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）。"
     scopeNote := "只核第234条之一第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art234_1_basic_fixed_term_bounds_iff (f : OrganSellingFixedTermFacts) :
    art234_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art234_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art234_1_basic_fixed_term_bounds_negated_iff (f : OrganSellingFixedTermFacts) :
    art234_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art234_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art234_1_basic_fixed_term_bounds_edges :
    art234_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art234_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art234_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art234_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art234_1AggravatedFixedTermBounds :
    LegalModel (OrganSellingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "1"
       "处五年以上有期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故第234条之一加重档“五年以上有期徒刑”以十五年为上限（15 × 12 个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第234条之一第一款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条以上包括本数）；没收财产不在本模型。"
     scopeNote := "只核第234条之一第一款加重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）；没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art234_1_aggravated_fixed_term_bounds_iff (f : OrganSellingFixedTermFacts) :
    art234_1AggravatedFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art234_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art234_1_aggravated_fixed_term_bounds_negated_iff (f : OrganSellingFixedTermFacts) :
    art234_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art234_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art234_1_aggravated_fixed_term_bounds_edges :
    art234_1AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art234_1AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art234_1AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art234_1AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 三、第234条之一第二款：未经同意、摘取未成年人器官、强迫欺骗捐献的转致 -/

@[legal_model] structure OrganRemovalWithoutConsentFacts where
  /-- 未经本人同意摘取其器官。 -/
  removesWithoutConsent : FactStatus
  /-- 摘取不满十八周岁的人的器官。 -/
  removesFromPersonUnder18 : FactStatus
  /-- 强迫、欺骗他人捐献器官。 -/
  forcesOrDeceivesDonation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art234_1ParagraphTwoReferral :
    LegalModel (OrganRemovalWithoutConsentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "2"
       "未经本人同意摘取其器官，或者摘取不满十八周岁的人的器官，或者强迫、欺骗他人捐献器官的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "未经本人同意摘取其器官 ∨ 摘取不满十八周岁的人的器官 ∨ 强迫、欺骗他人捐献器官的，第234条之一第二款依照第234条、第232条的规定定罪处罚；三情形均不成立的不适用。"
     scopeNote := "只核第234条之一第二款三种情形的择一转致（依照第234条、第232条定罪处罚）：“未经本人同意”“强迫、欺骗”的认定由外部事实或有权解释核定；未成年人年龄另见数值模型。"
     externalFacts := ["是否未经本人同意摘取其器官，是否摘取不满十八周岁的人的器官，是否强迫、欺骗他人捐献器官。"] },
   fun f =>
     (f.removesWithoutConsent.or f.removesFromPersonUnder18).or
       f.forcesOrDeceivesDonation⟩

theorem art234_1_paragraph_two_referral_iff (f : OrganRemovalWithoutConsentFacts) :
    art234_1ParagraphTwoReferral.expected f = .established ↔
      (f.removesWithoutConsent = .established ∨
        f.removesFromPersonUnder18 = .established ∨
        f.forcesOrDeceivesDonation = .established) := by
  unfold art234_1ParagraphTwoReferral
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art234_1_paragraph_two_referral_negated_iff (f : OrganRemovalWithoutConsentFacts) :
    art234_1ParagraphTwoReferral.expected f = .negated ↔
      (f.removesWithoutConsent = .negated ∧
        f.removesFromPersonUnder18 = .negated ∧
        f.forcesOrDeceivesDonation = .negated) := by
  unfold art234_1ParagraphTwoReferral
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art234_1_paragraph_two_referral_edges :
    art234_1ParagraphTwoReferral.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art234_1ParagraphTwoReferral.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art234_1ParagraphTwoReferral.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art234_1ParagraphTwoReferral.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art234_1ParagraphTwoReferral.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 四、第234条之一第二款：摘取不满十八周岁的人的器官（年龄数值模型） -/

@[legal_model] structure MinorOrganRemovalAgeFacts where
  /-- 器官提供者年龄（周岁）。 -/
  donorAgeYears : Nat
  /-- 摘取其器官。 -/
  removesOrgans : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art234_1MinorOrganRemoval :
    LegalModel (MinorOrganRemovalAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "2"
       "摘取不满十八周岁的人的器官"
     methods := [.literal]
     conclusion := "摘取器官 ∧ 器官提供者年龄 < 18 周岁的，属于第234条之一第二款“摘取不满十八周岁的人的器官”；二要件之一不成立的不属于。"
     scopeNote := "只核第234条之一第二款“摘取不满十八周岁的人的器官”的年龄要件；摘取行为与年龄认定由外部事实或有权解释核定。"
     externalFacts := ["器官提供者年龄（周岁），是否摘取其器官。"] },
   fun f =>
     f.removesOrgans.and (FactStatus.ofBool (decide (f.donorAgeYears < 18)))⟩

theorem art234_1_minor_organ_removal_iff (f : MinorOrganRemovalAgeFacts) :
    art234_1MinorOrganRemoval.expected f = .established ↔
      f.removesOrgans = .established ∧ f.donorAgeYears < 18 := by
  unfold art234_1MinorOrganRemoval
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art234_1_minor_organ_removal_negated_iff (f : MinorOrganRemovalAgeFacts) :
    art234_1MinorOrganRemoval.expected f = .negated ↔
      f.removesOrgans = .negated ∨ 18 ≤ f.donorAgeYears := by
  unfold art234_1MinorOrganRemoval
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art234_1_minor_organ_removal_edges :
    art234_1MinorOrganRemoval.expected ⟨17, .established⟩ = .established ∧
    art234_1MinorOrganRemoval.expected ⟨18, .established⟩ = .negated ∧
    art234_1MinorOrganRemoval.expected ⟨17, .negated⟩ = .negated := by
  decide

/-! ## 五、第234条之一第三款：尸体器官的转致（第302条） -/

@[legal_model] structure CadaverOrganRemovalFacts where
  /-- 违背本人生前意愿摘取其尸体器官。 -/
  againstDeceasedWish : FactStatus
  /-- 本人生前未表示同意。 -/
  noConsentBeforeDeath : FactStatus
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 违背其近亲属意愿。 -/
  againstCloseRelativesWish : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art234_1ParagraphThreeReferral :
    LegalModel (CadaverOrganRemovalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 234 1) "3"
       "违背本人生前意愿摘取其尸体器官，或者本人生前未表示同意，违反国家规定，违背其近亲属意愿摘取其尸体器官的，依照本法第三百零二条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "违背本人生前意愿摘取其尸体器官 ∨ （本人生前未表示同意 ∧ 违反国家规定 ∧ 违背其近亲属意愿）摘取其尸体器官的，第234条之一第三款依照第302条的规定定罪处罚；否则不适用。"
     scopeNote := "只核第234条之一第三款两种情形的转致（依照第302条定罪处罚）：“本人生前意愿”“近亲属意愿”“违反国家规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违背本人生前意愿，是否本人生前未表示同意，是否违反国家规定，是否违背其近亲属意愿。"] },
   fun f =>
     f.againstDeceasedWish.or
       ((f.noConsentBeforeDeath.and f.violatesStateRegulations).and
         f.againstCloseRelativesWish)⟩

theorem art234_1_paragraph_three_referral_iff (f : CadaverOrganRemovalFacts) :
    art234_1ParagraphThreeReferral.expected f = .established ↔
      (f.againstDeceasedWish = .established ∨
        (f.noConsentBeforeDeath = .established ∧
          f.violatesStateRegulations = .established ∧
          f.againstCloseRelativesWish = .established)) := by
  unfold art234_1ParagraphThreeReferral
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

theorem art234_1_paragraph_three_referral_negated_iff (f : CadaverOrganRemovalFacts) :
    art234_1ParagraphThreeReferral.expected f = .negated ↔
      (f.againstDeceasedWish = .negated ∧
        (f.noConsentBeforeDeath = .negated ∨
          f.violatesStateRegulations = .negated ∨
          f.againstCloseRelativesWish = .negated)) := by
  unfold art234_1ParagraphThreeReferral
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]
  grind

theorem art234_1_paragraph_three_referral_edges :
    art234_1ParagraphThreeReferral.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art234_1ParagraphThreeReferral.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    art234_1ParagraphThreeReferral.expected ⟨.negated, .established, .established, .negated⟩ = .negated ∧
    art234_1ParagraphThreeReferral.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art234_1ParagraphThreeReferral.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art234_1PenaltyTiers.reading.source.provision.article,
        art234_1PenaltyTiers.reading.source.provision.paragraph),
      (art234_1BasicFixedTermBounds.reading.source.provision.article,
        art234_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art234_1AggravatedFixedTermBounds.reading.source.provision.article,
        art234_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art234_1ParagraphTwoReferral.reading.source.provision.article,
        art234_1ParagraphTwoReferral.reading.source.provision.paragraph),
      (art234_1MinorOrganRemoval.reading.source.provision.article,
        art234_1MinorOrganRemoval.reading.source.provision.paragraph),
      (art234_1ParagraphThreeReferral.reading.source.provision.article,
        art234_1ParagraphThreeReferral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 234 1 : ArticleId), "1"), ((.inserted 234 1 : ArticleId), "1"),
       ((.inserted 234 1 : ArticleId), "1"), ((.inserted 234 1 : ArticleId), "2"),
       ((.inserted 234 1 : ArticleId), "2"), ((.inserted 234 1 : ArticleId), "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art234_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art234_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalOrganSelling
