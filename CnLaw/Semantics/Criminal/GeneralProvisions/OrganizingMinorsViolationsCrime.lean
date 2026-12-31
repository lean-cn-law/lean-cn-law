import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十二条之二：组织未成年人进行违反治安管理活动罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百六十二条之二：

组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

本模块按「两档法定刑 → 年龄要件 → 有期徒刑幅度」核验第262条之二：
构成要件：组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动；
两档法定刑：情节未达严重 → 三年以下有期徒刑或者拘役，并处罚金；情节严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥；
“未成年人”以年龄数值模型核（年龄 < 18，见 `assumptions`）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上七年以下 = 36–84 个月）。

本模块不认定立法缺陷。“组织”“盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动”“情节严重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganizingMinorsViolations

open CnLaw CnLaw.Organization

/-! ## 一、第262条之二：两档法定刑 -/

@[legal_model] structure OrganizingMinorsViolationsFacts where
  /-- 组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动。 -/
  organizesMinorToViolatePublicSecurity : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第262条之二两档法定刑：第一分量为“（情节未达严重的）处三年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art262_2PenaltyTiers :
    LegalModel (OrganizingMinorsViolationsFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 2) "1"
       "组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动 ∧ 情节未达严重的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第262条之二基本档与情节严重档的选择：“组织”“盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动”“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否组织未成年人进行盗窃、诈骗、抢夺、敲诈勒索等违反治安管理活动，是否情节严重。"] },
   fun f =>
     (f.organizesMinorToViolatePublicSecurity.and f.seriousCircumstances.not,
      f.organizesMinorToViolatePublicSecurity.and f.seriousCircumstances)⟩

theorem art262_2_penalty_tiers_iff (f : OrganizingMinorsViolationsFacts) :
    ((art262_2PenaltyTiers.expected f).1 = .established ↔
      f.organizesMinorToViolatePublicSecurity = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art262_2PenaltyTiers.expected f).2 = .established ↔
      f.organizesMinorToViolatePublicSecurity = .established ∧ f.seriousCircumstances = .established) := by
  unfold art262_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art262_2_penalty_tiers_negated_iff (f : OrganizingMinorsViolationsFacts) :
    ((art262_2PenaltyTiers.expected f).1 = .negated ↔
      f.organizesMinorToViolatePublicSecurity = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art262_2PenaltyTiers.expected f).2 = .negated ↔
      f.organizesMinorToViolatePublicSecurity = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art262_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art262_2_penalty_tiers_exclusive (f : OrganizingMinorsViolationsFacts) :
    ¬ ((art262_2PenaltyTiers.expected f).1 = .established ∧
        (art262_2PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk o s => cases o <;> cases s <;> decide

theorem art262_2_penalty_tiers_edges :
    (art262_2PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art262_2PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art262_2PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art262_2PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art262_2PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art262_2PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art262_2PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第262条之二：未成年人年龄要件（年龄数值模型） -/

@[legal_model] structure MinorAgeFacts where
  /-- 被组织者年龄（周岁）。 -/
  minorAgeYears : Nat
  /-- 组织其进行违反治安管理活动。 -/
  organizesViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art262_2MinorAgeRequirement :
    LegalModel (MinorAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 2) "1"
       "组织未成年人"
     methods := [.literal]
     conclusion := "组织违反治安管理活动 ∧ 被组织者年龄 < 18 周岁的，属于第262条之二“未成年人”要件；二要件之一不成立的不属于。"
     scopeNote := "只核第262条之二“未成年人”的年龄要件（按未满十八周岁理解）；被组织者身份与组织行为由外部事实或有权解释核定。"
     assumptions := ["“未成年人”按未满十八周岁理解（与第17条刑事责任年龄语境一致）。"]
     externalFacts := ["被组织者年龄（周岁），是否组织其进行违反治安管理活动。"] },
   fun f =>
     f.organizesViolation.and (FactStatus.ofBool (decide (f.minorAgeYears < 18)))⟩

theorem art262_2_minor_age_requirement_iff (f : MinorAgeFacts) :
    art262_2MinorAgeRequirement.expected f = .established ↔
      f.organizesViolation = .established ∧ f.minorAgeYears < 18 := by
  unfold art262_2MinorAgeRequirement
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art262_2_minor_age_requirement_negated_iff (f : MinorAgeFacts) :
    art262_2MinorAgeRequirement.expected f = .negated ↔
      f.organizesViolation = .negated ∨ 18 ≤ f.minorAgeYears := by
  unfold art262_2MinorAgeRequirement
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art262_2_minor_age_requirement_edges :
    art262_2MinorAgeRequirement.expected ⟨17, .established⟩ = .established ∧
    art262_2MinorAgeRequirement.expected ⟨18, .established⟩ = .negated ∧
    art262_2MinorAgeRequirement.expected ⟨17, .negated⟩ = .negated := by
  decide

/-! ## 三、第262条之二有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure OrganizingMinorsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art262_2BasicFixedTermBounds :
    LegalModel (OrganizingMinorsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 2) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第262条之二基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第262条之二基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第262条之二基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art262_2_basic_fixed_term_bounds_iff (f : OrganizingMinorsFixedTermFacts) :
    art262_2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art262_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_2_basic_fixed_term_bounds_negated_iff (f : OrganizingMinorsFixedTermFacts) :
    art262_2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art262_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_2_basic_fixed_term_bounds_edges :
    art262_2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art262_2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art262_2BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art262_2BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art262_2AggravatedFixedTermBounds :
    LegalModel (OrganizingMinorsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 262 2) "1"
       "处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第262条之二加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第262条之二加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12))⟩

theorem art262_2_aggravated_fixed_term_bounds_iff (f : OrganizingMinorsFixedTermFacts) :
    art262_2AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 7 * 12 := by
  unfold art262_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_2_aggravated_fixed_term_bounds_negated_iff (f : OrganizingMinorsFixedTermFacts) :
    art262_2AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 7 * 12 < f.sentencedMonths := by
  unfold art262_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_2_aggravated_fixed_term_bounds_edges :
    art262_2AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art262_2AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art262_2AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art262_2AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art262_2PenaltyTiers.reading.source.provision.article,
        art262_2PenaltyTiers.reading.source.provision.paragraph),
      (art262_2MinorAgeRequirement.reading.source.provision.article,
        art262_2MinorAgeRequirement.reading.source.provision.paragraph),
      (art262_2BasicFixedTermBounds.reading.source.provision.article,
        art262_2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art262_2AggravatedFixedTermBounds.reading.source.provision.article,
        art262_2AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 262 2 : ArticleId), "1"), ((.inserted 262 2 : ArticleId), "1"),
       ((.inserted 262 2 : ArticleId), "1"), ((.inserted 262 2 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art262_2BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art262_2AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalOrganizingMinorsViolations
