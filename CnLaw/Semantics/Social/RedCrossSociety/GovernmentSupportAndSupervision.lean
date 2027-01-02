import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第五条：各级人民政府的支持、保障与监督

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第五条：

各级人民政府对红十字会给予支持和资助，保障红十字会依法履行职责，并对其活动进行监督。

本模块核验第5条：各级人民政府给予支持和资助 ∧ 保障红十字会依法履行职责 ∧ 对其活动进行监督 → 第5条要求成立。
上述职责的具体履行，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure GovernmentSupportAndSupervisionFacts where
  /-- 各级人民政府对红十字会给予支持和资助。 -/
  governmentsSupportAndFundRedCross : FactStatus
  /-- 保障红十字会依法履行职责。 -/
  safeguardsRedCrossPerformingDutiesPerLaw : FactStatus
  /-- 对红十字会活动进行监督。 -/
  supervisesRedCrossActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5GovernmentSupportAndSupervision :
    LegalModel (GovernmentSupportAndSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 5 "1"
       "各级人民政府对红十字会给予支持和资助，保障红十字会依法履行职责，并对其活动进行监督。"
     methods := [.literal]
     conclusion := "各级人民政府给予支持和资助 ∧ 保障红十字会依法履行职责 ∧ 对其活动进行监督的，第5条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第5条三要件：支持资助、职责保障与活动监督的认定由外部事实或有权解释核定。"
     externalFacts := ["各级人民政府是否对红十字会给予支持和资助，是否保障红十字会依法履行职责，是否对其活动进行监督。"] },
   fun f =>
     (f.governmentsSupportAndFundRedCross.and
        f.safeguardsRedCrossPerformingDutiesPerLaw).and
        f.supervisesRedCrossActivities⟩

theorem art5_government_support_and_supervision_iff (f : GovernmentSupportAndSupervisionFacts) :
    art5GovernmentSupportAndSupervision.expected f = .established ↔
      (f.governmentsSupportAndFundRedCross = .established ∧
        f.safeguardsRedCrossPerformingDutiesPerLaw = .established ∧
        f.supervisesRedCrossActivities = .established) := by
  unfold art5GovernmentSupportAndSupervision
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_government_support_and_supervision_negated_iff (f : GovernmentSupportAndSupervisionFacts) :
    art5GovernmentSupportAndSupervision.expected f = .negated ↔
      (f.governmentsSupportAndFundRedCross = .negated ∨
        f.safeguardsRedCrossPerformingDutiesPerLaw = .negated ∨
        f.supervisesRedCrossActivities = .negated) := by
  unfold art5GovernmentSupportAndSupervision
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_government_support_and_supervision_edges :
    art5GovernmentSupportAndSupervision.expected ⟨.established, .established, .established⟩ = .established ∧
    art5GovernmentSupportAndSupervision.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5GovernmentSupportAndSupervision.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5GovernmentSupportAndSupervision.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5GovernmentSupportAndSupervision.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5GovernmentSupportAndSupervision.reading.source.provision.article.base,
        art5GovernmentSupportAndSupervision.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision
