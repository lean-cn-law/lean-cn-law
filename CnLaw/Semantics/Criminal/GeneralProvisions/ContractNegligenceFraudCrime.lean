import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零六条：国家机关工作人员签订、履行合同失职被骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零六条：

国家机关工作人员在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第406条：
构成要件为“国家机关工作人员在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失”；
法定刑分基本档与造成特别重大损失档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“国家机关工作人员”“签订、履行合同过程中”“严重不负责任”“被诈骗”“重大损失”“特别重大损失”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalContractNegligenceFraud

open CnLaw CnLaw.Organization

/-! ## 一、第406条：国家机关工作人员签订、履行合同失职被骗罪的构成要件 -/

@[legal_model] structure ContractNegligenceFraudFacts where
  /-- 国家机关工作人员在签订、履行合同过程中。 -/
  stateOrganStaffInContractProcess : FactStatus
  /-- 因严重不负责任被诈骗。 -/
  grosslyNegligentAndDefrauded : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art406Elements :
    LegalModel (ContractNegligenceFraudFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 406 "1"
       "国家机关工作人员在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "国家机关工作人员在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失的，第406条国家机关工作人员签订、履行合同失职被骗罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第406条的构成要件：“国家机关工作人员”“签订、履行合同过程中”“严重不负责任”“被诈骗”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关工作人员在签订、履行合同过程中，是否因严重不负责任被诈骗，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (f.stateOrganStaffInContractProcess.and f.grosslyNegligentAndDefrauded).and
       f.causesMajorLossToStateInterests⟩

theorem art406_elements_iff (f : ContractNegligenceFraudFacts) :
    art406Elements.expected f = .established ↔
      (f.stateOrganStaffInContractProcess = .established ∧
        f.grosslyNegligentAndDefrauded = .established ∧
          f.causesMajorLossToStateInterests = .established) := by
  unfold art406Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art406_elements_negated_iff (f : ContractNegligenceFraudFacts) :
    art406Elements.expected f = .negated ↔
      (f.stateOrganStaffInContractProcess = .negated ∨
        f.grosslyNegligentAndDefrauded = .negated ∨
          f.causesMajorLossToStateInterests = .negated) := by
  unfold art406Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art406_elements_edges :
    art406Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art406Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art406Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art406Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art406Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art406Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第406条两档法定刑：基本档与造成特别重大损失档 -/

@[legal_model] structure ContractNegligenceFraudPenaltyFacts where
  /-- 第406条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使国家利益遭受特别重大损失。 -/
  causesEspeciallyMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第406条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art406PenaltyTiers :
    LegalModel (ContractNegligenceFraudPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 406 "1"
       "致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 406 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第406条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使国家利益遭受特别重大损失的，处三年以下有期徒刑或者拘役；构成要件成立且致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第406条的基本档与特别重大损失档选择；“特别重大损失”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第406条构成要件是否成立，是否致使国家利益遭受特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLossToStateInterests)⟩

theorem art406_penalty_tiers_iff (f : ContractNegligenceFraudPenaltyFacts) :
    ((art406PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .negated) ∧
    ((art406PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateInterests = .established) := by
  unfold art406PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art406_penalty_tiers_negated_iff (f : ContractNegligenceFraudPenaltyFacts) :
    ((art406PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .established) ∧
    ((art406PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateInterests = .negated) := by
  unfold art406PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art406_penalty_tiers_exclusive (f : ContractNegligenceFraudPenaltyFacts) :
    ¬ ((art406PenaltyTiers.expected f).1 = .established ∧
        (art406PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art406_penalty_tiers_edges :
    (art406PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art406PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art406PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art406PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art406PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art406PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art406PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art406PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第406条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ContractNegligenceFraudFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art406BasicFixedTermBounds :
    LegalModel (ContractNegligenceFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 406 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第406条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第406条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第406条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art406_basic_fixed_term_bounds_iff (f : ContractNegligenceFraudFixedTermFacts) :
    art406BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art406BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art406_basic_fixed_term_bounds_negated_iff (f : ContractNegligenceFraudFixedTermFacts) :
    art406BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art406BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art406_basic_fixed_term_bounds_edges :
    art406BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art406BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art406BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art406BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art406AggravatedFixedTermBounds :
    LegalModel (ContractNegligenceFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 406 "1"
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
     conclusion := "第406条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第406条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art406_aggravated_fixed_term_bounds_iff (f : ContractNegligenceFraudFixedTermFacts) :
    art406AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art406AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art406_aggravated_fixed_term_bounds_negated_iff (f : ContractNegligenceFraudFixedTermFacts) :
    art406AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art406AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art406_aggravated_fixed_term_bounds_edges :
    art406AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art406AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art406AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art406AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art406Elements.reading.source.provision.article.base,
        art406Elements.reading.source.provision.paragraph),
      (art406PenaltyTiers.reading.source.provision.article.base,
        art406PenaltyTiers.reading.source.provision.paragraph),
      (art406BasicFixedTermBounds.reading.source.provision.article.base,
        art406BasicFixedTermBounds.reading.source.provision.paragraph),
      (art406AggravatedFixedTermBounds.reading.source.provision.article.base,
        art406AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(406, "1"), (406, "1"), (406, "1"), (406, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art406BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art406AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art406PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [406] := rfl

end CnLaw.Semantics.CriminalContractNegligenceFraud
