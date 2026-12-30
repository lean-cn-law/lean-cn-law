import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十条：发现漏罪的并罚（先并后减）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十条：

判决宣告以后，刑罚执行完毕以前，发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决的，应当对新发现的罪作出判决，把前后两个判决所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。已经执行的刑期，应当计算在新判决决定的刑期以内。

本模块按「构成要件 → 已执行刑期计算」核验第70条：
构成要件为“判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决”；
已经执行的刑期计入新判决决定的刑期以内，即“新判决决定刑期 − 已执行刑期 = 新判决决定刑期中尚未执行的月数”（以“已执行刑期 ≤ 新判决决定刑期 ∧ 尚未执行月数 + 已执行刑期 = 新判决决定刑期”表述，避免截断减法）。
第69条数罪并罚的总和刑期上限与上升、下降规则不在本模型（既有台账关于第70条与第71条上限倒挂的线索未被本模型的简单刑期计算所覆盖或抹除，留待第69条模型处理）。

本模块不认定立法缺陷。“判决宣告”“刑罚执行完毕以前”“发现漏罪”的认定、数罪并罚的具体裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCombinedPunishmentUndiscovered

open CnLaw CnLaw.Organization

/-! ## 一、第70条：发现漏罪并罚的构成要件 -/

@[legal_model] structure CombinedPunishmentUndiscoveredFacts where
  /-- 判决宣告以后。 -/
  afterJudgmentPronounced : FactStatus
  /-- 刑罚执行完毕以前。 -/
  beforeSentenceCompleted : FactStatus
  /-- 发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决。 -/
  discoversUndisclosedPriorCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70Elements :
    LegalModel (CombinedPunishmentUndiscoveredFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 70 "1"
       "判决宣告以后，刑罚执行完毕以前，发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决的，应当对新发现的罪作出判决，把前后两个判决所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。"
     methods := [.literal]
     conclusion := "判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 发现被判刑的犯罪分子在判决宣告以前还有其他罪没有判决的，第70条发现漏罪并罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第70条发现漏罪并罚的构成要件：“判决宣告以后”“刑罚执行完毕以前”“发现漏罪”的认定由外部事实或有权解释核定；第69条数罪并罚的上限规则不在本模型。"
     externalFacts := ["是否在判决宣告以后、刑罚执行完毕以前，是否发现判决宣告以前还有其他罪没有判决。"] },
   fun f =>
     (f.afterJudgmentPronounced.and f.beforeSentenceCompleted).and
       f.discoversUndisclosedPriorCrime⟩

theorem art70_elements_iff (f : CombinedPunishmentUndiscoveredFacts) :
    art70Elements.expected f = .established ↔
      (f.afterJudgmentPronounced = .established ∧
        f.beforeSentenceCompleted = .established ∧
        f.discoversUndisclosedPriorCrime = .established) := by
  unfold art70Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art70_elements_negated_iff (f : CombinedPunishmentUndiscoveredFacts) :
    art70Elements.expected f = .negated ↔
      (f.afterJudgmentPronounced = .negated ∨
        f.beforeSentenceCompleted = .negated ∨
        f.discoversUndisclosedPriorCrime = .negated) := by
  unfold art70Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art70_elements_edges :
    art70Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art70Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art70Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art70Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art70Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art70Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第70条后段：已经执行的刑期计算在新判决决定的刑期以内 -/

@[legal_model] structure CombinedPunishmentTermCreditFacts where
  /-- 新判决决定的刑期（月，1 年 = 12 个月）。 -/
  newDecisionMonths : Nat
  /-- 已经执行的刑期（月）。 -/
  alreadyExecutedMonths : Nat
  /-- 新判决决定刑期中尚未执行的月数。 -/
  remainingMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art70TermCredit :
    LegalModel (CombinedPunishmentTermCreditFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 70 "1"
       "已经执行的刑期，应当计算在新判决决定的刑期以内。"
     methods := [.literal, .systematic]
     conclusion := "已经执行的刑期须计算在新判决决定的刑期以内：已执行刑期 ≤ 新判决决定刑期 ∧ 尚未执行月数 + 已执行刑期 = 新判决决定刑期。"
     scopeNote := "只核第70条后段已执行刑期计入新判决决定刑期的计算关系；第69条数罪并罚的总和刑期上限与上升、下降规则不在本模型（台账关于第70/71条上限倒挂的线索未被本模型覆盖或抹除，留待第69条模型处理）。"
     assumptions := ["一年按12个月折算，刑期以整月表示。"]
     externalFacts := ["新判决决定的刑期月数，已经执行的刑期月数，新判决决定刑期中尚未执行的月数。"] },
   fun f =>
     FactStatus.ofBool (decide (f.alreadyExecutedMonths ≤ f.newDecisionMonths ∧
       f.remainingMonths + f.alreadyExecutedMonths = f.newDecisionMonths))⟩

theorem art70_term_credit_iff (f : CombinedPunishmentTermCreditFacts) :
    art70TermCredit.expected f = .established ↔
      f.alreadyExecutedMonths ≤ f.newDecisionMonths ∧
        f.remainingMonths + f.alreadyExecutedMonths = f.newDecisionMonths := by
  unfold art70TermCredit
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art70_term_credit_negated_iff (f : CombinedPunishmentTermCreditFacts) :
    art70TermCredit.expected f = .negated ↔
      f.newDecisionMonths < f.alreadyExecutedMonths ∨
        f.remainingMonths + f.alreadyExecutedMonths ≠ f.newDecisionMonths := by
  unfold art70TermCredit
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art70_term_credit_edges :
    art70TermCredit.expected ⟨60, 12, 48⟩ = .established ∧
    art70TermCredit.expected ⟨60, 12, 47⟩ = .negated ∧
    art70TermCredit.expected ⟨60, 12, 49⟩ = .negated ∧
    art70TermCredit.expected ⟨60, 60, 0⟩ = .established ∧
    art70TermCredit.expected ⟨60, 61, 0⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art70Elements.reading.source.provision.article.base,
        art70Elements.reading.source.provision.paragraph),
      (art70TermCredit.reading.source.provision.article.base,
        art70TermCredit.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(70, "1"), (70, "1")] := rfl

end CnLaw.Semantics.CriminalCombinedPunishmentUndiscovered
