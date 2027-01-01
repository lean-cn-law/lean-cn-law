import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十八条：向本级人大或其常委会报告并接受监督

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十八条：

县级以上人民政府应当向本级人民代表大会或者其常务委员会报告黑土地保护情况，依法接受监督。

本模块核验第28条两项要求：向本级人大或其常委会报告黑土地保护情况；依法接受监督。
本模块不认定立法缺陷；报告内容、报告形式及监督程序，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.ReportingAndSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure Art28Facts where
  /-- 县级以上人民政府向本级人民代表大会或者其常务委员会报告黑土地保护情况。 -/
  reportsBlackSoilProtectionSituationToSameLevelPeoplesCongressOrItsStandingCommittee : FactStatus
  /-- 依法接受监督。 -/
  acceptsSupervisionAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28 :
    LegalModel (Art28Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 28 "1"
       "县级以上人民政府应当向本级人民代表大会或者其常务委员会报告黑土地保护情况，依法接受监督。"
     methods := [.literal]
     conclusion := "向本级人大或其常委会报告黑土地保护情况 ∧ 依法接受监督 两项均成立的，第28条要求成立。"
     scopeNote := "只核第28条两项要求：县级以上人民政府报告黑土地保护情况及依法接受监督的认定由外部事实或有权解释核定；“本级人民代表大会或者其常务委员会”由有权解释核定。"
     externalFacts := ["是否向本级人民代表大会或者其常务委员会报告黑土地保护情况", "是否依法接受监督"] },
   fun f =>
     f.reportsBlackSoilProtectionSituationToSameLevelPeoplesCongressOrItsStandingCommittee.and
       f.acceptsSupervisionAccordingToLaw⟩

theorem art28_iff (f : Art28Facts) :
    art28.expected f = .established ↔
      (f.reportsBlackSoilProtectionSituationToSameLevelPeoplesCongressOrItsStandingCommittee = .established ∧
        f.acceptsSupervisionAccordingToLaw = .established) := by
  unfold art28
  simp only [FactStatus.and_eq_established_iff]

theorem art28_negated_iff (f : Art28Facts) :
    art28.expected f = .negated ↔
      (f.reportsBlackSoilProtectionSituationToSameLevelPeoplesCongressOrItsStandingCommittee = .negated ∨
        f.acceptsSupervisionAccordingToLaw = .negated) := by
  unfold art28
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_edges :
    art28.expected ⟨.established, .established⟩ = .established ∧
    art28.expected ⟨.negated, .established⟩ = .negated ∧
    art28.expected ⟨.established, .negated⟩ = .negated ∧
    art28.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art28.reading.source.provision.article.base,
      art28.reading.source.provision.paragraph) = (28, "1") := rfl

end CnLaw.Semantics.BlackSoil.ReportingAndSupervision
