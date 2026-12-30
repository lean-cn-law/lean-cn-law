import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十一条：遗弃罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
对于年老、年幼、患病或者其他没有独立生活能力的人，负有扶养义务而拒绝扶养，情节恶劣的，
处五年以下有期徒刑、拘役或者管制。

本模块将“没有独立生活能力”作为年老、年幼、患病及其他情形共同的对象条件。
这是依据“其他”所作的解释选择。仅查明年龄或病情不能代替对独立生活能力的判断。
模型只核条文明列的客观条件，不判断扶养能力、遗弃故意、刑事责任年龄和责任能力。
有期徒刑按第45条、第99条核对通常法定幅度，不推算具体宣告刑。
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
  /-- 列举之外的其他情形。作为兜底，不要求另行确定具体病因或诊断。 -/
  otherCircumstance : FactStatus
  /-- 无论属于哪种情形，均需单独判断对象是否没有独立生活能力。 -/
  lacksIndependentLivingAbility : FactStatus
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
     conclusion := "年老、年幼、患病或其他情形下，对象没有独立生活能力，行为人负有扶养义务而拒绝扶养且情节恶劣时，本模型所核的客观条件成立。"
     scopeNote := "只核第261条明列的客观条件。年龄、病情不能单独决定对象是否没有独立生活能力。扶养能力、遗弃故意、刑事责任年龄和责任能力另行判断。"
     assumptions := ["将条文中的“其他”理解为回指同类情形，四类均须没有独立生活能力。其他情形为兜底，不要求证明特定致因。"]
     externalFacts := ["对象是否年老、年幼、患病或属于其他情形，是否没有独立生活能力。",
                       "行为人是否负有扶养义务，是否拒绝扶养，情节是否恶劣。"] },
   fun f =>
     (((f.isElderly.or f.isYoung).or f.isIll).or f.otherCircumstance).and
       (f.lacksIndependentLivingAbility.and
         (f.hasSupportObligation.and (f.refusesSupport.and f.seriousCircumstances)))⟩

theorem art261_abandonment_elements_iff (f : AbandonmentFacts) :
    art261AbandonmentElements.expected f = .established ↔
      (f.isElderly = .established ∨ f.isYoung = .established ∨
        f.isIll = .established ∨ f.otherCircumstance = .established) ∧
      f.lacksIndependentLivingAbility = .established ∧
      f.hasSupportObligation = .established ∧
      f.refusesSupport = .established ∧
      f.seriousCircumstances = .established := by
  unfold art261AbandonmentElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art261_abandonment_elements_negated_iff (f : AbandonmentFacts) :
    art261AbandonmentElements.expected f = .negated ↔
      (f.isElderly = .negated ∧ f.isYoung = .negated ∧
        f.isIll = .negated ∧ f.otherCircumstance = .negated) ∨
      f.lacksIndependentLivingAbility = .negated ∨
      f.hasSupportObligation = .negated ∨
      f.refusesSupport = .negated ∨
      f.seriousCircumstances = .negated := by
  unfold art261AbandonmentElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

/-- 即便年龄或患病事实已查明，具备独立生活能力也足以排除本模型的对象条件。 -/
theorem art261_independent_living_negates (f : AbandonmentFacts)
    (h : f.lacksIndependentLivingAbility = .negated) :
    art261AbandonmentElements.expected f = .negated := by
  exact (art261_abandonment_elements_negated_iff f).2 (Or.inr (Or.inl h))

theorem art261_abandonment_elements_edges :
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected
        ⟨.negated, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .established, .negated, .established, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .negated, .established, .established, .established, .established, .established⟩ = .established ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .negated, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .established, .negated, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art261AbandonmentElements.expected
        ⟨.negated, .established, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.negated, .negated, .negated, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .negated, .established, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .established, .negated, .established⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .established, .established, .negated⟩ = .negated ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    art261AbandonmentElements.expected
        ⟨.undetermined, .negated, .negated, .negated, .established, .established, .established, .established⟩ = .undetermined ∧
    art261AbandonmentElements.expected
        ⟨.established, .negated, .negated, .negated, .undetermined, .established, .negated, .established⟩ = .negated := by
  decide

/-! ## 二、第261条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure AbandonmentFixedTermFacts where
  /-- 待核对的有期徒刑月数（1 年 = 12 个月）。 -/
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
     conclusion := "第261条有期徒刑通常法定幅度为 6 至 60 个月，含本数。"
     scopeNote := "只核第261条的通常法定幅度。不核拘役、管制、第45条但书、第63条减轻处罚、第69条数罪并罚等调整或具体宣告刑。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["待核对的有期徒刑月数。"] },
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
