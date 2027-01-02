import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十一条：又犯罪的并罚（先减后并）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十一条：

判决宣告以后，刑罚执行完毕以前，被判刑的犯罪分子又犯罪的，应当对新犯的罪作出判决，把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。

本模块按「构成要件 → 前罪未执行刑期计算」核验第71条：
构成要件为“判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 被判刑的犯罪分子又犯罪”；
“前罪没有执行的刑罚”即“前罪原判刑期 − 已执行刑期”（以“已执行刑期 ≤ 前罪原判刑期 ∧ 前罪没有执行的刑罚 + 已执行刑期 = 前罪原判刑期”表述，避免截断减法）。
第69条数罪并罚的总和刑期上限与上升、下降规则不在本模型（既有台账关于第70条与第71条上限倒挂的线索未被本模型的简单未执行刑期计算所覆盖或抹除，留待第69条模型处理）。

本模块不认定立法缺陷。“判决宣告以后”“刑罚执行完毕以前”“又犯罪”的认定、数罪并罚的具体裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCombinedPunishmentNewCrime

open CnLaw CnLaw.Organization

/-! ## 一、第71条：又犯罪并罚的构成要件 -/

@[legal_model] structure CombinedPunishmentNewCrimeFacts where
  /-- 判决宣告以后。 -/
  afterJudgmentPronounced : FactStatus
  /-- 刑罚执行完毕以前。 -/
  beforeSentenceCompleted : FactStatus
  /-- 被判刑的犯罪分子又犯罪。 -/
  commitsNewCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71Elements :
    LegalModel (CombinedPunishmentNewCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 71 "1"
       "判决宣告以后，刑罚执行完毕以前，被判刑的犯罪分子又犯罪的，应当对新犯的罪作出判决，把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。"
     methods := [.literal]
     conclusion := "判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 被判刑的犯罪分子又犯罪的，第71条又犯罪并罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第71条又犯罪并罚的构成要件：“判决宣告以后”“刑罚执行完毕以前”“又犯罪”的认定由外部事实或有权解释核定；第69条数罪并罚的上限规则不在本模型。"
     externalFacts := ["是否在判决宣告以后、刑罚执行完毕以前，被判刑的犯罪分子是否又犯罪。"] },
   fun f =>
     (f.afterJudgmentPronounced.and f.beforeSentenceCompleted).and
       f.commitsNewCrime⟩

theorem art71_elements_iff (f : CombinedPunishmentNewCrimeFacts) :
    art71Elements.expected f = .established ↔
      (f.afterJudgmentPronounced = .established ∧
        f.beforeSentenceCompleted = .established ∧
        f.commitsNewCrime = .established) := by
  unfold art71Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art71_elements_negated_iff (f : CombinedPunishmentNewCrimeFacts) :
    art71Elements.expected f = .negated ↔
      (f.afterJudgmentPronounced = .negated ∨
        f.beforeSentenceCompleted = .negated ∨
        f.commitsNewCrime = .negated) := by
  unfold art71Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art71_elements_edges :
    art71Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art71Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art71Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art71Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art71Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art71Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第71条：前罪没有执行的刑罚计算 -/

@[legal_model] structure CombinedPunishmentRemainingTermFacts where
  /-- 前罪原判刑期（月，1 年 = 12 个月）。 -/
  priorSentenceMonths : Nat
  /-- 已经执行的刑期（月）。 -/
  alreadyExecutedMonths : Nat
  /-- 前罪没有执行的刑罚（月）。 -/
  priorRemainingMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art71RemainingTerm :
    LegalModel (CombinedPunishmentRemainingTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 71 "1"
       "把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。"
     methods := [.literal, .systematic]
     conclusion := "前罪没有执行的刑罚须满足：已执行刑期 ≤ 前罪原判刑期 ∧ 前罪没有执行的刑罚 + 已执行刑期 = 前罪原判刑期。"
     scopeNote := "只核第71条“前罪没有执行的刑罚”的计算关系；第69条数罪并罚的总和刑期上限与上升、下降规则不在本模型（台账关于第70/71条上限倒挂的线索未被本模型覆盖或抹除，留待第69条模型处理）。"
     assumptions := ["一年按12个月折算，刑期以整月表示。"]
     externalFacts := ["前罪原判刑期月数，已经执行的刑期月数，前罪没有执行的刑罚月数。"] },
   fun f =>
     FactStatus.ofBool (decide (f.alreadyExecutedMonths ≤ f.priorSentenceMonths ∧
       f.priorRemainingMonths + f.alreadyExecutedMonths = f.priorSentenceMonths))⟩

theorem art71_remaining_term_iff (f : CombinedPunishmentRemainingTermFacts) :
    art71RemainingTerm.expected f = .established ↔
      f.alreadyExecutedMonths ≤ f.priorSentenceMonths ∧
        f.priorRemainingMonths + f.alreadyExecutedMonths = f.priorSentenceMonths := by
  unfold art71RemainingTerm
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art71_remaining_term_negated_iff (f : CombinedPunishmentRemainingTermFacts) :
    art71RemainingTerm.expected f = .negated ↔
      f.priorSentenceMonths < f.alreadyExecutedMonths ∨
        f.priorRemainingMonths + f.alreadyExecutedMonths ≠ f.priorSentenceMonths := by
  unfold art71RemainingTerm
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art71_remaining_term_edges :
    art71RemainingTerm.expected ⟨240, 12, 228⟩ = .established ∧
    art71RemainingTerm.expected ⟨240, 12, 227⟩ = .negated ∧
    art71RemainingTerm.expected ⟨240, 12, 229⟩ = .negated ∧
    art71RemainingTerm.expected ⟨240, 240, 0⟩ = .established ∧
    art71RemainingTerm.expected ⟨240, 241, 0⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art71Elements.reading.source.provision.article.base,
        art71Elements.reading.source.provision.paragraph),
      (art71RemainingTerm.reading.source.provision.article.base,
        art71RemainingTerm.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(71, "1"), (71, "1")] := rfl

end CnLaw.Semantics.CriminalCombinedPunishmentNewCrime
