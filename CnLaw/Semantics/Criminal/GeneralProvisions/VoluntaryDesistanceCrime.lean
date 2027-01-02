import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十四条：犯罪中止

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二编第二章第二十四条：

在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的，是犯罪中止。

对于中止犯，没有造成损害的，应当免除处罚；造成损害的，应当减轻处罚。

本模块按「构成要件 → 处罚档次」核验第24条：
构成要件为“在犯罪过程中 ∧ （自动放弃犯罪 ∨ 自动有效地防止犯罪结果发生）”；
处罚档次为“没有造成损害 → 应当免除处罚”与“造成损害 → 应当减轻处罚”（两档互斥）。
本条只涉及处罚原则（免除处罚、减轻处罚），不涉及有期徒刑月数。

本模块不认定立法缺陷。“在犯罪过程中”“自动放弃犯罪”“自动有效地防止犯罪结果发生”“造成损害”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalVoluntaryDesistance

open CnLaw CnLaw.Organization

/-! ## 一、第24条：犯罪中止的构成要件 -/

@[legal_model] structure VoluntaryDesistanceFacts where
  /-- 在犯罪过程中。 -/
  crimeInProgress : FactStatus
  /-- 自动放弃犯罪。 -/
  voluntarilyAbandonsCrime : FactStatus
  /-- 自动有效地防止犯罪结果发生。 -/
  voluntarilyPreventsResult : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24Elements :
    LegalModel (VoluntaryDesistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 24 "1"
       "在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的，是犯罪中止。"
     methods := [.literal]
     conclusion := "在犯罪过程中 ∧ （自动放弃犯罪 ∨ 自动有效地防止犯罪结果发生）的，构成第24条犯罪中止；不满足任一要件的不构成。"
     scopeNote := "只核第24条的构成要件：“在犯罪过程中”“自动放弃犯罪”“自动有效地防止犯罪结果发生”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在犯罪过程中，是否自动放弃犯罪或自动有效地防止犯罪结果发生。"] },
   fun f =>
     f.crimeInProgress.and
       (f.voluntarilyAbandonsCrime.or f.voluntarilyPreventsResult)⟩

theorem art24_elements_iff (f : VoluntaryDesistanceFacts) :
    art24Elements.expected f = .established ↔
      (f.crimeInProgress = .established ∧
        (f.voluntarilyAbandonsCrime = .established ∨
          f.voluntarilyPreventsResult = .established)) := by
  unfold art24Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art24_elements_negated_iff (f : VoluntaryDesistanceFacts) :
    art24Elements.expected f = .negated ↔
      (f.crimeInProgress = .negated ∨
        (f.voluntarilyAbandonsCrime = .negated ∧
          f.voluntarilyPreventsResult = .negated)) := by
  unfold art24Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art24_elements_edges :
    art24Elements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art24Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art24Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art24Elements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art24Elements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art24Elements.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第24条处罚档次：没有造成损害与造成损害 -/

@[legal_model] structure VoluntaryDesistanceDispositionFacts where
  /-- 犯罪中止成立。 -/
  elementsEstablished : FactStatus
  /-- 造成损害。 -/
  causesHarm : FactStatus
  deriving DecidableEq, Repr

/-- 第24条第二款两档处罚分量：第一分量为“没有造成损害的，应当免除处罚”，
第二分量为“造成损害的，应当减轻处罚”（两档互斥）。 -/
@[legal_model] def art24DispositionTiers :
    LegalModel (VoluntaryDesistanceDispositionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 24 "2"
       "对于中止犯，没有造成损害的，应当免除处罚；造成损害的，应当减轻处罚。"
     methods := [.literal, .systematic]
     conclusion := "犯罪中止成立且没有造成损害的，应当免除处罚；犯罪中止成立且造成损害的，应当减轻处罚。"
     scopeNote := "只核第24条第二款免除处罚与减轻处罚两档选择；“造成损害”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["犯罪中止是否成立，是否造成损害。"] },
   fun f =>
     (f.elementsEstablished.and f.causesHarm.not,
      f.elementsEstablished.and f.causesHarm)⟩

theorem art24_disposition_tiers_iff (f : VoluntaryDesistanceDispositionFacts) :
    ((art24DispositionTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesHarm = .negated) ∧
    ((art24DispositionTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesHarm = .established) := by
  unfold art24DispositionTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art24_disposition_tiers_negated_iff (f : VoluntaryDesistanceDispositionFacts) :
    ((art24DispositionTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesHarm = .established) ∧
    ((art24DispositionTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesHarm = .negated) := by
  unfold art24DispositionTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art24_disposition_tiers_exclusive (f : VoluntaryDesistanceDispositionFacts) :
    ¬ ((art24DispositionTiers.expected f).1 = .established ∧
        (art24DispositionTiers.expected f).2 = .established) := by
  cases f with
  | mk e h => cases e <;> cases h <;> decide

theorem art24_disposition_tiers_edges :
    (art24DispositionTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art24DispositionTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art24DispositionTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art24DispositionTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art24DispositionTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art24DispositionTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art24DispositionTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art24DispositionTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24Elements.reading.source.provision.article.base,
        art24Elements.reading.source.provision.paragraph),
      (art24DispositionTiers.reading.source.provision.article.base,
        art24DispositionTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1"), (24, "2")] := rfl

end CnLaw.Semantics.CriminalVoluntaryDesistance
