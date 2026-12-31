import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公证法》第一条：立法目的

现行《中华人民共和国公证法》（`cn_04_047`，2017-09-01 修正，2018-01-01 施行）第一条：

为规范公证活动，保障公证机构和公证员依法履行职责，预防纠纷，保障自然人、法人或者其他组织的合法权益，制定本法。

本模块核验第1条：规范公证活动 ∧ 保障公证机构和公证员依法履行职责 ∧ 预防纠纷 ∧ 保障自然人、法人或者其他组织的合法权益 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose

open CnLaw CnLaw.Organization

@[legal_model] structure NotarizationPurposeFacts where
  /-- 规范公证活动。 -/
  regulatesNotarizationActivities : FactStatus
  /-- 保障公证机构和公证员依法履行职责。 -/
  safeguardsNotaryInstitutionsAndNotariesPerformingDuties : FactStatus
  /-- 预防纠纷。 -/
  preventsDisputes : FactStatus
  /-- 保障自然人、法人或者其他组织的合法权益。 -/
  protectsLawfulRightsOfNaturalLegalPersonsAndOtherOrganizations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1NotarizationPurpose :
    LegalModel (NotarizationPurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_047", "2018-01-01"⟩ 1 "1"
       "为规范公证活动，保障公证机构和公证员依法履行职责，预防纠纷，保障自然人、法人或者其他组织的合法权益，制定本法。"
     methods := [.literal]
     conclusion := "规范公证活动 ∧ 保障公证机构和公证员依法履行职责 ∧ 预防纠纷 ∧ 保障自然人、法人或者其他组织合法权益的，第1条立法目的成立；四项目的之一不成立的不成立。"
     scopeNote := "只核第1条四项目的；规范公证、履职保障、预防纠纷与权益保障的认定由外部事实或有权解释核定。"
     externalFacts := ["是否规范公证活动，是否保障公证机构和公证员依法履行职责，是否预防纠纷，是否保障自然人、法人或者其他组织的合法权益。"] },
   fun f =>
     ((f.regulatesNotarizationActivities.and
        f.safeguardsNotaryInstitutionsAndNotariesPerformingDuties).and
        f.preventsDisputes).and
        f.protectsLawfulRightsOfNaturalLegalPersonsAndOtherOrganizations⟩

theorem art1_notarization_purpose_iff (f : NotarizationPurposeFacts) :
    art1NotarizationPurpose.expected f = .established ↔
      (f.regulatesNotarizationActivities = .established ∧
        f.safeguardsNotaryInstitutionsAndNotariesPerformingDuties = .established ∧
        f.preventsDisputes = .established ∧
        f.protectsLawfulRightsOfNaturalLegalPersonsAndOtherOrganizations = .established) := by
  unfold art1NotarizationPurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_notarization_purpose_negated_iff (f : NotarizationPurposeFacts) :
    art1NotarizationPurpose.expected f = .negated ↔
      (f.regulatesNotarizationActivities = .negated ∨
        f.safeguardsNotaryInstitutionsAndNotariesPerformingDuties = .negated ∨
        f.preventsDisputes = .negated ∨
        f.protectsLawfulRightsOfNaturalLegalPersonsAndOtherOrganizations = .negated) := by
  unfold art1NotarizationPurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_notarization_purpose_edges :
    art1NotarizationPurpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1NotarizationPurpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1NotarizationPurpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1NotarizationPurpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1NotarizationPurpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1NotarizationPurpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1NotarizationPurpose.reading.source.provision.article.base,
        art1NotarizationPurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose
