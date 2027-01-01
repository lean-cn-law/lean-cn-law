import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第二条：人民调解的定义

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第二条：

本法所称人民调解，是指人民调解委员会通过说服、疏导等方法，促使当事人在平等协商基础上自愿达成调解协议，解决民间纠纷的活动。

本模块核验第2条：通过说服疏导等方法 ∧ 促使当事人在平等协商基础上自愿达成调解协议 ∧ 解决民间纠纷 → 人民调解定义要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.Definition

open CnLaw CnLaw.Organization

@[legal_model] structure DefinitionFacts where
  /-- 人民调解委员会通过说服、疏导等方法。 -/
  throughPersuasionGuidanceAndOtherMethods : FactStatus
  /-- 促使当事人在平等协商基础上自愿达成调解协议。 -/
  partiesVoluntarilyReachAgreementOnEqualConsultation : FactStatus
  /-- 解决民间纠纷的活动。 -/
  resolvesCivilDisputes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Definition :
    LegalModel (DefinitionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 2 "1"
       "本法所称人民调解，是指人民调解委员会通过说服、疏导等方法，促使当事人在平等协商基础上自愿达成调解协议，解决民间纠纷的活动。"
     methods := [.literal]
     conclusion := "通过说服疏导等方法 ∧ 促使当事人在平等协商基础上自愿达成调解协议 ∧ 解决民间纠纷的，第2条人民调解定义要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第2条三要件：人民调解委员会、说服疏导方法、平等协商自愿协议及民间纠纷的认定由外部事实或有权解释核定。"
     externalFacts := ["是否通过说服、疏导等方法，是否促使当事人在平等协商基础上自愿达成调解协议，是否解决民间纠纷。"] },
   fun f =>
     (f.throughPersuasionGuidanceAndOtherMethods.and
        f.partiesVoluntarilyReachAgreementOnEqualConsultation).and
        f.resolvesCivilDisputes⟩

theorem art2_definition_iff (f : DefinitionFacts) :
    art2Definition.expected f = .established ↔
      (f.throughPersuasionGuidanceAndOtherMethods = .established ∧
        f.partiesVoluntarilyReachAgreementOnEqualConsultation = .established ∧
        f.resolvesCivilDisputes = .established) := by
  unfold art2Definition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_definition_negated_iff (f : DefinitionFacts) :
    art2Definition.expected f = .negated ↔
      (f.throughPersuasionGuidanceAndOtherMethods = .negated ∨
        f.partiesVoluntarilyReachAgreementOnEqualConsultation = .negated ∨
        f.resolvesCivilDisputes = .negated) := by
  unfold art2Definition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_definition_edges :
    art2Definition.expected ⟨.established, .established, .established⟩ = .established ∧
    art2Definition.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2Definition.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2Definition.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2Definition.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2Definition.reading.source.provision.article.base,
        art2Definition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.Definition
