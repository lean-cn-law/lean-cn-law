import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十一条：遗弃罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
对于年老、年幼、患病或者其他没有独立生活能力的人，负有扶养义务而拒绝扶养，情节恶劣的，
处五年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第261条：
构成要件为“（年老 ∨ 年幼 ∨ 患病 ∨ 其他没有独立生活能力） ∧ 负有扶养义务 ∧ 拒绝扶养 ∧ 情节恶劣”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月），拘役、管制不在本模型。

本模块不认定立法缺陷。“年老”“年幼”“患病”“其他没有独立生活能力”“扶养义务”
“拒绝扶养”“情节恶劣”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbandonment

open CnLaw CnLaw.Organization

/-! ## 一、第261条：遗弃罪的构成要件 -/

@[legal_model] structure AbandonmentFacts where
  /-- 对象是年老的人。 -/
  isElderly : FactStatus
  /-- 对象是年幼的人。 -/
  isYoung : FactStatus
  /-- 对象是患病的人。 -/
  isIll : FactStatus
  /-- 对象是其他没有独立生活能力的人。 -/
  hasNoIndependentLivingAbility : FactStatus
  /-- 行为人负有扶养义务。 -/
  hasSupportObligation : FactStatus
  /-- 行为人拒绝扶养。 -/
  refusesSupport : FactStatus
  /-- 情节恶劣。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art261AbandonmentElements :
    LegalModel (AbandonmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 261 "1"
       "对于年老、年幼、患病或者其他没有独立生活能力的人，负有扶养义务而拒绝扶养，情节恶劣的，处五年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "对于年老、年幼、患病或者其他没有独立生活能力的人，负有扶养义务而拒绝扶养，情节恶劣的，第261条遗弃罪的构成要件成立；对象条件、扶养义务、拒绝扶养、情节恶劣有一不成立的不成立。"
     scopeNote := "只核第261条的构成要件：（年老 ∨ 年幼 ∨ 患病 ∨ 其他没有独立生活能力） ∧ 负有扶养义务 ∧ 拒绝扶养 ∧ 情节恶劣；“年老”“年幼”“患病”“其他没有独立生活能力”“扶养义务”“拒绝扶养”“情节恶劣”的认定由外部事实或有权解释核定。"
     externalFacts := ["对象是否年老，是否年幼，是否患病，是否属于其他没有独立生活能力的人，行为人是否负有扶养义务，是否拒绝扶养，是否情节恶劣。"] },
   fun f =>
     (((((f.isElderly.or f.isYoung).or f.isIll).or f.hasNoIndependentLivingAbility).and
       f.hasSupportObligation).and f.refusesSupport).and f.seriousCircumstances⟩

theorem art261_abandonment_elements_iff (f : AbandonmentFacts) :
    art261AbandonmentElements.expected f = .established ↔
      (f.isElderly = .established ∨ f.isYoung = .established ∨
        f.isIll = .established ∨ f.hasNoIndependentLivingAbility = .established) ∧
      f.hasSupportObligation = .established ∧
      f.refusesSupport = .established ∧
      f.seriousCircumstances = .established := by
  unfold art261AbandonmentElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art261_abandonment_elements_negated_iff (f : AbandonmentFacts) :
    art261AbandonmentElements.expected f = .negated ↔
      (f.isElderly = .negated ∧ f.isYoung = .negated ∧
        f.isIll = .negated ∧ f.hasNoIndependentLivingAbility = .negated) ∨
      f.hasSupportObligation = .negated ∨
      f.refusesSupport = .negated ∨
      f.seriousCircumstances = .negated := by
  unfold art261AbandonmentElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art261_abandonment_elements_edges :
    art261AbandonmentElements.expected ⟨.established, .negated, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected ⟨.negated, .established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected ⟨.negated, .negated, .established, .negated, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected ⟨.negated, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected ⟨.negated, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected ⟨.established, .negated, .negated, .negated, .established, .negated, .established⟩ = .negated ∧
    art261AbandonmentElements.expected ⟨.established, .negated, .negated, .negated, .established, .established, .negated⟩ = .negated ∧
    art261AbandonmentElements.expected ⟨.established, .negated, .negated, .negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art261AbandonmentElements.expected ⟨.undetermined, .negated, .negated, .negated, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第261条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure AbandonmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art261FixedTermBounds :
    LegalModel (AbandonmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 261 "1"
       "处五年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第261条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第261条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第261条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art261_fixed_term_bounds_iff (f : AbandonmentFixedTermFacts) :
    art261FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art261FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art261_fixed_term_bounds_negated_iff (f : AbandonmentFixedTermFacts) :
    art261FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art261FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art261_fixed_term_bounds_edges :
    art261FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art261FixedTermBounds.expected ⟨6⟩ = .established ∧
    art261FixedTermBounds.expected ⟨60⟩ = .established ∧
    art261FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art261AbandonmentElements.reading.source.provision.article.base,
        art261AbandonmentElements.reading.source.provision.paragraph),
      (art261FixedTermBounds.reading.source.provision.article.base,
        art261FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(261, "1"), (261, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art261FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAbandonment
