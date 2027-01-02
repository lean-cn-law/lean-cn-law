import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十四条：乡镇街道、社会团体或其他组织参照设立人民调解委员会

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十四条：

乡镇、街道以及社会团体或者其他组织根据需要可以参照本法有关规定设立人民调解委员会，调解民间纠纷。

本模块核验第34条：乡镇、街道、社会团体或其他组织根据需要参照本法有关规定设立人民调解委员会 ∧ 调解民间纠纷 → 第34条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference

open CnLaw CnLaw.Organization

@[legal_model] structure EstablishmentByReferenceFacts where
  /-- 乡镇、街道、社会团体或其他组织根据需要可以参照本法有关规定设立人民调解委员会。 -/
  mayEstablishCommitteeByReferenceToThisLawAsNeeded : FactStatus
  /-- 设立的调解委员会调解民间纠纷。 -/
  establishedCommitteeMediatesCivilDisputes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34EstablishmentByReference :
    LegalModel (EstablishmentByReferenceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 34 "1"
       "乡镇、街道以及社会团体或者其他组织根据需要可以参照本法有关规定设立人民调解委员会，调解民间纠纷。"
     methods := [.literal]
     conclusion := "乡镇、街道、社会团体或其他组织根据需要参照本法有关规定设立人民调解委员会 ∧ 调解民间纠纷的，第34条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第34条两要件：设立主体、根据需要、参照本法设立及调解民间纠纷的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["乡镇、街道、社会团体或其他组织是否根据需要参照本法有关规定设立人民调解委员会，是否调解民间纠纷。"] },
   fun f =>
     f.mayEstablishCommitteeByReferenceToThisLawAsNeeded.and
       f.establishedCommitteeMediatesCivilDisputes⟩

theorem art34_establishment_by_reference_iff (f : EstablishmentByReferenceFacts) :
    art34EstablishmentByReference.expected f = .established ↔
      (f.mayEstablishCommitteeByReferenceToThisLawAsNeeded = .established ∧
        f.establishedCommitteeMediatesCivilDisputes = .established) := by
  unfold art34EstablishmentByReference
  simp only [FactStatus.and_eq_established_iff]

theorem art34_establishment_by_reference_negated_iff (f : EstablishmentByReferenceFacts) :
    art34EstablishmentByReference.expected f = .negated ↔
      (f.mayEstablishCommitteeByReferenceToThisLawAsNeeded = .negated ∨
        f.establishedCommitteeMediatesCivilDisputes = .negated) := by
  unfold art34EstablishmentByReference
  simp only [FactStatus.and_eq_negated_iff]

theorem art34_establishment_by_reference_edges :
    art34EstablishmentByReference.expected ⟨.established, .established⟩ = .established ∧
    art34EstablishmentByReference.expected ⟨.negated, .established⟩ = .negated ∧
    art34EstablishmentByReference.expected ⟨.established, .negated⟩ = .negated ∧
    art34EstablishmentByReference.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34EstablishmentByReference.reading.source.provision.article.base,
        art34EstablishmentByReference.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference
