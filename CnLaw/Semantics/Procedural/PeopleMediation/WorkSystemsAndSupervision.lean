import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第十一条：调解工作制度、听取群众意见与接受群众监督

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第十一条：

人民调解委员会应当建立健全各项调解工作制度，听取群众意见，接受群众监督。

本模块核验第11条：建立健全各项调解工作制度 ∧ 听取群众意见 ∧ 接受群众监督 → 第11条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure WorkSystemsAndSupervisionFacts where
  /-- 建立健全各项调解工作制度。 -/
  establishesAndImprovesMediationWorkSystems : FactStatus
  /-- 听取群众意见。 -/
  listensToPublicOpinion : FactStatus
  /-- 接受群众监督。 -/
  acceptsPublicSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11WorkSystemsAndSupervision :
    LegalModel (WorkSystemsAndSupervisionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 11 "1"
       "人民调解委员会应当建立健全各项调解工作制度，听取群众意见，接受群众监督。"
     methods := [.literal]
     conclusion := "建立健全各项调解工作制度 ∧ 听取群众意见 ∧ 接受群众监督的，第11条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条三要件：工作制度、听取意见及接受监督的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解委员会是否建立健全各项调解工作制度，是否听取群众意见，是否接受群众监督。"] },
   fun f =>
     (f.establishesAndImprovesMediationWorkSystems.and
        f.listensToPublicOpinion).and
        f.acceptsPublicSupervision⟩

theorem art11_work_systems_and_supervision_iff (f : WorkSystemsAndSupervisionFacts) :
    art11WorkSystemsAndSupervision.expected f = .established ↔
      (f.establishesAndImprovesMediationWorkSystems = .established ∧
        f.listensToPublicOpinion = .established ∧
        f.acceptsPublicSupervision = .established) := by
  unfold art11WorkSystemsAndSupervision
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_work_systems_and_supervision_negated_iff (f : WorkSystemsAndSupervisionFacts) :
    art11WorkSystemsAndSupervision.expected f = .negated ↔
      (f.establishesAndImprovesMediationWorkSystems = .negated ∨
        f.listensToPublicOpinion = .negated ∨
        f.acceptsPublicSupervision = .negated) := by
  unfold art11WorkSystemsAndSupervision
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_work_systems_and_supervision_edges :
    art11WorkSystemsAndSupervision.expected ⟨.established, .established, .established⟩ = .established ∧
    art11WorkSystemsAndSupervision.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11WorkSystemsAndSupervision.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11WorkSystemsAndSupervision.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11WorkSystemsAndSupervision.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11WorkSystemsAndSupervision.reading.source.provision.article.base,
        art11WorkSystemsAndSupervision.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision
