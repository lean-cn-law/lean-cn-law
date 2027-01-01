import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二十八条：对复验结论或处罚决定不服的救济

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二十八条：

当事人对商检机构、国家商检部门作出的复验结论不服或者对商检机构作出的处罚决定不服的，可以依法申请行政复议，也可以依法向人民法院提起诉讼。

本模块核验第28条：当事人对复验结论或处罚决定不服 → 可以依法申请行政复议或依法向人民法院提起诉讼（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions

open CnLaw CnLaw.Organization

@[legal_model] structure RemediesAgainstDecisionsFacts where
  /-- 当事人对商检机构、国家商检部门作出的复验结论不服或者对商检机构作出的处罚决定不服。 -/
  dissatisfiedWithReinspectionConclusionOrPenaltyDecision : FactStatus
  /-- 可以依法申请行政复议，也可以依法向人民法院提起诉讼。 -/
  mayApplyForAdministrativeReconsiderationOrFileLawsuitAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28RemediesAgainstDecisions :
    LegalModel (RemediesAgainstDecisionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 28 "1"
       "当事人对商检机构、国家商检部门作出的复验结论不服或者对商检机构作出的处罚决定不服的，可以依法申请行政复议，也可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "当事人未对复验结论或处罚决定不服 ∨ 可以依法申请行政复议或向人民法院提起诉讼的，第28条要求成立；不服而复验复议或诉讼权不成立的不成立。"
     scopeNote := "只核第28条条件式：复验结论或处罚决定不服及依法申请行政复议或提起诉讼的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["当事人是否对商检机构、国家商检部门作出的复验结论不服或者对商检机构作出的处罚决定不服，是否可以根据法律申请行政复议或向人民法院提起诉讼。"] },
   fun f =>
     f.dissatisfiedWithReinspectionConclusionOrPenaltyDecision.not.or
       f.mayApplyForAdministrativeReconsiderationOrFileLawsuitAccordingToLaw⟩

theorem art28_remedies_against_decisions_iff (f : RemediesAgainstDecisionsFacts) :
    art28RemediesAgainstDecisions.expected f = .established ↔
      (f.dissatisfiedWithReinspectionConclusionOrPenaltyDecision = .negated ∨
        f.mayApplyForAdministrativeReconsiderationOrFileLawsuitAccordingToLaw = .established) := by
  unfold art28RemediesAgainstDecisions
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_remedies_against_decisions_negated_iff (f : RemediesAgainstDecisionsFacts) :
    art28RemediesAgainstDecisions.expected f = .negated ↔
      (f.dissatisfiedWithReinspectionConclusionOrPenaltyDecision = .established ∧
        f.mayApplyForAdministrativeReconsiderationOrFileLawsuitAccordingToLaw = .negated) := by
  unfold art28RemediesAgainstDecisions
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_remedies_against_decisions_edges :
    art28RemediesAgainstDecisions.expected ⟨.negated, .negated⟩ = .established ∧
    art28RemediesAgainstDecisions.expected ⟨.established, .established⟩ = .established ∧
    art28RemediesAgainstDecisions.expected ⟨.established, .negated⟩ = .negated ∧
    art28RemediesAgainstDecisions.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28RemediesAgainstDecisions.reading.source.provision.article.base,
        art28RemediesAgainstDecisions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions
