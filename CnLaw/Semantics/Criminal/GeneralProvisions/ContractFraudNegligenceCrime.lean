import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十七条：签订、履行合同失职被骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十七条：

国有公司、企业、事业单位直接负责的主管人员，在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第167条：
构成要件为“国有公司、企业、事业单位直接负责的主管人员 ∧ 在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失”；
法定刑分基本档与特别重大损失档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。拘役不在本模型。

本模块不认定立法缺陷。“国有公司、企业、事业单位直接负责的主管人员”“签订、履行合同过程中”“严重不负责任被诈骗”
“国家利益遭受重大损失”“特别重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalContractFraudNegligence

open CnLaw CnLaw.Organization

/-! ## 一、第167条：签订、履行合同失职被骗罪的构成要件 -/

@[legal_model] structure ContractFraudNegligenceFacts where
  /-- 国有公司、企业、事业单位直接负责的主管人员。 -/
  isDirectlyResponsiblePersonnelOfStateEntity : FactStatus
  /-- 在签订、履行合同过程中。 -/
  inSigningOrPerformingContracts : FactStatus
  /-- 因严重不负责任被诈骗。 -/
  seriousIrresponsibilityDefrauded : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art167Elements :
    LegalModel (ContractFraudNegligenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 167 "1"
       "国有公司、企业、事业单位直接负责的主管人员，在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "国有公司、企业、事业单位直接负责的主管人员 ∧ 在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失的，第167条签订、履行合同失职被骗罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第167条的构成要件：“直接负责的主管人员”“签订、履行合同过程中”“严重不负责任被诈骗”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为国有公司、企业、事业单位直接负责的主管人员，是否在签订、履行合同过程中，是否因严重不负责任被诈骗，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (((f.isDirectlyResponsiblePersonnelOfStateEntity.and
       f.inSigningOrPerformingContracts).and f.seriousIrresponsibilityDefrauded).and
       f.causesMajorLossToStateInterests)⟩

theorem art167_elements_iff (f : ContractFraudNegligenceFacts) :
    art167Elements.expected f = .established ↔
      (f.isDirectlyResponsiblePersonnelOfStateEntity = .established ∧
        f.inSigningOrPerformingContracts = .established ∧
        f.seriousIrresponsibilityDefrauded = .established ∧
        f.causesMajorLossToStateInterests = .established) := by
  unfold art167Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art167_elements_negated_iff (f : ContractFraudNegligenceFacts) :
    art167Elements.expected f = .negated ↔
      (f.isDirectlyResponsiblePersonnelOfStateEntity = .negated ∨
        f.inSigningOrPerformingContracts = .negated ∨
        f.seriousIrresponsibilityDefrauded = .negated ∨
        f.causesMajorLossToStateInterests = .negated) := by
  unfold art167Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art167_elements_edges :
    art167Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art167Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art167Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art167Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art167Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art167Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art167Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第167条两档法定刑：基本档与特别重大损失档 -/

@[legal_model] structure ContractFraudNegligencePenaltyFacts where
  /-- 第167条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使国家利益遭受特别重大损失。 -/
  causesEspeciallyMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第167条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art167PenaltyTiers :
    LegalModel (ContractFraudNegligencePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 167 "1"
       "致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 167 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第167条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致特别重大损失的，处三年以下有期徒刑或者拘役；构成要件成立且致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第167条基本档与特别重大损失档的选择；“特别重大损失”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     externalFacts := ["第167条构成要件是否成立，是否致使国家利益遭受特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests)⟩

theorem art167_penalty_tiers_iff (f : ContractFraudNegligencePenaltyFacts) :
    ((art167PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .negated) ∧
    ((art167PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .established) := by
  unfold art167PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art167_penalty_tiers_negated_iff (f : ContractFraudNegligencePenaltyFacts) :
    ((art167PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .established) ∧
    ((art167PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .negated) := by
  unfold art167PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art167_penalty_tiers_exclusive (f : ContractFraudNegligencePenaltyFacts) :
    ¬ ((art167PenaltyTiers.expected f).1 = .established ∧
        (art167PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art167_penalty_tiers_edges :
    (art167PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art167PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art167PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art167PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art167PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art167PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art167PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art167PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第167条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ContractFraudNegligenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art167BasicFixedTermBounds :
    LegalModel (ContractFraudNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 167 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第167条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第167条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第167条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art167_basic_fixed_term_bounds_iff (f : ContractFraudNegligenceFixedTermFacts) :
    art167BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art167BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art167_basic_fixed_term_bounds_negated_iff
    (f : ContractFraudNegligenceFixedTermFacts) :
    art167BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art167BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art167_basic_fixed_term_bounds_edges :
    art167BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art167BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art167BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art167BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art167AggravatedFixedTermBounds :
    LegalModel (ContractFraudNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 167 "1"
       "致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑"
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
     conclusion := "第167条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第167条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art167_aggravated_fixed_term_bounds_iff (f : ContractFraudNegligenceFixedTermFacts) :
    art167AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art167AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art167_aggravated_fixed_term_bounds_negated_iff
    (f : ContractFraudNegligenceFixedTermFacts) :
    art167AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art167AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art167_aggravated_fixed_term_bounds_edges :
    art167AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art167AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art167AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art167AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art167Elements.reading.source.provision.article.base,
        art167Elements.reading.source.provision.paragraph),
      (art167PenaltyTiers.reading.source.provision.article.base,
        art167PenaltyTiers.reading.source.provision.paragraph),
      (art167BasicFixedTermBounds.reading.source.provision.article.base,
        art167BasicFixedTermBounds.reading.source.provision.paragraph),
      (art167AggravatedFixedTermBounds.reading.source.provision.article.base,
        art167AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(167, "1"), (167, "1"), (167, "1"), (167, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art167BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art167AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art167PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [167] := rfl

end CnLaw.Semantics.CriminalContractFraudNegligence
