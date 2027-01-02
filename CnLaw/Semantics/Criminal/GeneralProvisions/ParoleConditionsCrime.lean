import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十一条：假释的条件与禁止

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十一条：

第一款：被判处有期徒刑的犯罪分子，执行原判刑期二分之一以上，被判处无期徒刑的犯罪分子，实际执行十三年以上，如果认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险的，可以假释。如果有特殊情况，经最高人民法院核准，可以不受上述执行刑期的限制。

第二款：对累犯以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑的犯罪分子，不得假释。

第三款：对犯罪分子决定假释时，应当考虑其假释后对所居住社区的影响。

本模块按「执行刑期阈值 → 不得假释的排除要件」核验第81条：
第一款有期徒刑执行刑期阈值：“执行原判刑期二分之一以上”，即 2 × 已执行刑期 ≥ 原判刑期（月数）；
第一款无期徒刑执行刑期阈值：“实际执行十三年以上”，即实际执行月数 ≥ 156（13 × 12）；
第二款不得假释情形：“累犯 ∨ 因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑”。
“认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险”“特殊情况经最高人民法院核准”“假释后对所居住社区的影响”不在本模型。

本模块不认定立法缺陷。“原判刑期”“已执行刑期”“实际执行”“累犯”“累犯以外的所列暴力性犯罪”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalParoleConditions

open CnLaw CnLaw.Organization

/-! ## 一、第81条第一款：有期徒刑执行原判刑期二分之一以上 -/

@[legal_model] structure FixedTermParoleThresholdFacts where
  /-- 原判有期徒刑刑期（月，1 年 = 12 个月）。 -/
  originalTermMonths : Nat
  /-- 已执行刑期（月）。 -/
  executedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art81FixedTermExecutionThreshold :
    LegalModel (FixedTermParoleThresholdFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 81 "1"
       "被判处有期徒刑的犯罪分子，执行原判刑期二分之一以上"
     methods := [.literal, .systematic]
     conclusion := "被判处有期徒刑的犯罪分子执行原判刑期二分之一以上，即 2 × 已执行刑期 ≥ 原判刑期（月数）。"
     scopeNote := "只核第81条第一款有期徒刑执行刑期阈值“执行原判刑期二分之一以上”（2 × 已执行 ≥ 原判刑期）；“认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险”与特殊情况经最高人民法院核准不在本模型。"
     assumptions := ["一年按12个月折算，刑期以整月表示。"]
     externalFacts := ["原判有期徒刑刑期月数，已执行刑期月数。"] },
   fun f => FactStatus.ofBool (decide (f.originalTermMonths ≤ 2 * f.executedMonths))⟩

theorem art81_fixed_term_execution_threshold_iff (f : FixedTermParoleThresholdFacts) :
    art81FixedTermExecutionThreshold.expected f = .established ↔
      f.originalTermMonths ≤ 2 * f.executedMonths := by
  unfold art81FixedTermExecutionThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art81_fixed_term_execution_threshold_negated_iff (f : FixedTermParoleThresholdFacts) :
    art81FixedTermExecutionThreshold.expected f = .negated ↔
      2 * f.executedMonths < f.originalTermMonths := by
  unfold art81FixedTermExecutionThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art81_fixed_term_execution_threshold_edges :
    art81FixedTermExecutionThreshold.expected ⟨60, 29⟩ = .negated ∧
    art81FixedTermExecutionThreshold.expected ⟨60, 30⟩ = .established ∧
    art81FixedTermExecutionThreshold.expected ⟨60, 31⟩ = .established := by
  decide

/-! ## 二、第81条第一款：无期徒刑实际执行十三年以上 -/

@[legal_model] structure LifeParoleThresholdFacts where
  /-- 实际执行刑期（月，1 年 = 12 个月）。 -/
  actualExecutedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art81LifeExecutionThreshold :
    LegalModel (LifeParoleThresholdFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 81 "1"
       "被判处无期徒刑的犯罪分子，实际执行十三年以上"
     methods := [.literal, .systematic]
     conclusion := "被判处无期徒刑的犯罪分子实际执行十三年以上，即实际执行月数 ≥ 156（13 × 12）。"
     scopeNote := "只核第81条第一款无期徒刑实际执行刑期阈值“十三年以上”（≥ 156 个月）；“认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险”与特殊情况经最高人民法院核准不在本模型。"
     assumptions := ["一年按12个月折算，刑期以整月表示。"]
     externalFacts := ["实际执行刑期月数。"] },
   fun f => FactStatus.ofBool (decide (13 * 12 ≤ f.actualExecutedMonths))⟩

theorem art81_life_execution_threshold_iff (f : LifeParoleThresholdFacts) :
    art81LifeExecutionThreshold.expected f = .established ↔
      13 * 12 ≤ f.actualExecutedMonths := by
  unfold art81LifeExecutionThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art81_life_execution_threshold_negated_iff (f : LifeParoleThresholdFacts) :
    art81LifeExecutionThreshold.expected f = .negated ↔
      f.actualExecutedMonths < 13 * 12 := by
  unfold art81LifeExecutionThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art81_life_execution_threshold_edges :
    art81LifeExecutionThreshold.expected ⟨155⟩ = .negated ∧
    art81LifeExecutionThreshold.expected ⟨156⟩ = .established ∧
    art81LifeExecutionThreshold.expected ⟨157⟩ = .established := by
  decide

/-! ## 三、第81条第二款：不得假释的排除要件 -/

@[legal_model] structure ParoleExclusionFacts where
  /-- 累犯。 -/
  isRecidivist : FactStatus
  /-- 因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑。 -/
  sentencedForListedViolentCrimes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81ParoleExclusion :
    LegalModel (ParoleExclusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 81 "2"
       "对累犯以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑的犯罪分子，不得假释。"
     methods := [.literal]
     conclusion := "属累犯 ∨ 因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑的犯罪分子的，第81条第二款不得假释；二者均不成立的不成立。"
     scopeNote := "只核第81条第二款不得假释的排除要件：“累犯”“所列暴力性犯罪被判处十年以上有期徒刑、无期徒刑”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为累犯，是否因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑。"] },
   fun f => f.isRecidivist.or f.sentencedForListedViolentCrimes⟩

theorem art81_parole_exclusion_iff (f : ParoleExclusionFacts) :
    art81ParoleExclusion.expected f = .established ↔
      (f.isRecidivist = .established ∨
        f.sentencedForListedViolentCrimes = .established) := by
  unfold art81ParoleExclusion
  simp only [FactStatus.or_eq_established_iff]

theorem art81_parole_exclusion_negated_iff (f : ParoleExclusionFacts) :
    art81ParoleExclusion.expected f = .negated ↔
      (f.isRecidivist = .negated ∧
        f.sentencedForListedViolentCrimes = .negated) := by
  unfold art81ParoleExclusion
  simp only [FactStatus.or_eq_negated_iff]

theorem art81_parole_exclusion_edges :
    art81ParoleExclusion.expected ⟨.established, .negated⟩ = .established ∧
    art81ParoleExclusion.expected ⟨.negated, .established⟩ = .established ∧
    art81ParoleExclusion.expected ⟨.negated, .negated⟩ = .negated ∧
    art81ParoleExclusion.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art81ParoleExclusion.expected ⟨.undetermined, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art81FixedTermExecutionThreshold.reading.source.provision.article.base,
        art81FixedTermExecutionThreshold.reading.source.provision.paragraph),
      (art81LifeExecutionThreshold.reading.source.provision.article.base,
        art81LifeExecutionThreshold.reading.source.provision.paragraph),
      (art81ParoleExclusion.reading.source.provision.article.base,
        art81ParoleExclusion.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(81, "1"), (81, "1"), (81, "2")] := rfl

end CnLaw.Semantics.CriminalParoleConditions
