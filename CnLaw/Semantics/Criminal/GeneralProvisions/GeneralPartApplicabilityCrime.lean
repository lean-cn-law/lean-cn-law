import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百零一条：总则对其他有刑罚规定的法律的适用

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第一百零一条：

本法总则适用于其他有刑罚规定的法律，但是其他法律有特别规定的除外。

本模块核验第101条的两档适用：
其他有刑罚规定的法律，在“其他法律无特别规定”时适用本法总则；在“其他法律有特别规定”时适用其他法律特别规定（两档互斥）。
“特别规定”的具体认定、其他法律中刑罚规定的效力与冲突解决不在本模型。

本模块不认定立法缺陷。“其他有刑罚规定的法律”“特别规定”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalGeneralPartApplicability

open CnLaw CnLaw.Organization

/-! ## 第101条：总则适用与其他法律特别规定的两档 -/

@[legal_model] structure GeneralPartApplicabilityFacts where
  /-- 其他有刑罚规定的法律。 -/
  otherLawHasPenalProvisions : FactStatus
  /-- 其他法律有特别规定。 -/
  otherLawHasSpecialProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第101条两档适用分量：第一分量为“其他有刑罚规定的法律（其他法律无特别规定）适用本法总则”，
第二分量为“其他法律有特别规定的，适用其他法律特别规定”（两档互斥）。 -/
@[legal_model] def art101ApplicabilityTiers :
    LegalModel (GeneralPartApplicabilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 101 "1"
       "本法总则适用于其他有刑罚规定的法律，但是其他法律有特别规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "其他有刑罚规定的法律无特别规定的，适用本法总则；其他法律有特别规定的，适用其他法律的特别规定。"
     scopeNote := "只核第101条“适用本法总则”与“其他法律特别规定”两档的选择：“其他有刑罚规定的法律”“特别规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为其他有刑罚规定的法律，其他法律是否有特别规定。"] },
   fun f =>
     (f.otherLawHasPenalProvisions.and f.otherLawHasSpecialProvisions.not,
      f.otherLawHasPenalProvisions.and f.otherLawHasSpecialProvisions)⟩

theorem art101_applicability_tiers_iff (f : GeneralPartApplicabilityFacts) :
    ((art101ApplicabilityTiers.expected f).1 = .established ↔
      f.otherLawHasPenalProvisions = .established ∧
        f.otherLawHasSpecialProvisions = .negated) ∧
    ((art101ApplicabilityTiers.expected f).2 = .established ↔
      f.otherLawHasPenalProvisions = .established ∧
        f.otherLawHasSpecialProvisions = .established) := by
  unfold art101ApplicabilityTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art101_applicability_tiers_negated_iff (f : GeneralPartApplicabilityFacts) :
    ((art101ApplicabilityTiers.expected f).1 = .negated ↔
      f.otherLawHasPenalProvisions = .negated ∨
        f.otherLawHasSpecialProvisions = .established) ∧
    ((art101ApplicabilityTiers.expected f).2 = .negated ↔
      f.otherLawHasPenalProvisions = .negated ∨
        f.otherLawHasSpecialProvisions = .negated) := by
  unfold art101ApplicabilityTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art101_applicability_tiers_exclusive (f : GeneralPartApplicabilityFacts) :
    ¬ ((art101ApplicabilityTiers.expected f).1 = .established ∧
        (art101ApplicabilityTiers.expected f).2 = .established) := by
  cases f with
  | mk p s => cases p <;> cases s <;> decide

theorem art101_applicability_tiers_edges :
    (art101ApplicabilityTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art101ApplicabilityTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art101ApplicabilityTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art101ApplicabilityTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art101ApplicabilityTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art101ApplicabilityTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art101ApplicabilityTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art101ApplicabilityTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art101ApplicabilityTiers.reading.source.provision.article.base,
        art101ApplicabilityTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(101, "1")] := rfl

end CnLaw.Semantics.CriminalGeneralPartApplicability
