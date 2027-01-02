import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十五条：重伤的定义

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十五条：

本法所称重伤，是指有下列情形之一的伤害：

（一）使人肢体残废或者毁人容貌的；

（二）使人丧失听觉、视觉或者其他器官机能的；

（三）其他对于人身健康有重大伤害的。

本模块核验第95条重伤的三类情形：属于第（一）至（三）项情形之一的伤害，属于重伤。
具体伤情鉴定与《人体损伤程度鉴定标准》的适用不在本模型。

本模块不认定立法缺陷。“肢体残废或者毁人容貌”“丧失听觉、视觉或者其他器官机能”“其他对于人身健康有重大伤害”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSeriousInjuryDefinition

open CnLaw CnLaw.Organization

/-! ## 第95条：重伤的三类情形 -/

@[legal_model] structure SeriousInjuryFacts where
  /-- （一）使人肢体残废或者毁人容貌。 -/
  causesLimbDisabilityOrDisfigurement : FactStatus
  /-- （二）使人丧失听觉、视觉或者其他器官机能。 -/
  causesLossOfHearingSightOrOtherOrganFunction : FactStatus
  /-- （三）其他对于人身健康有重大伤害。 -/
  causesOtherMajorHarmToPersonalHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art95SeriousInjury :
    LegalModel (SeriousInjuryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 95 "1"
       "本法所称重伤，是指有下列情形之一的伤害：（一）使人肢体残废或者毁人容貌的；（二）使人丧失听觉、视觉或者其他器官机能的；（三）其他对于人身健康有重大伤害的。"
     methods := [.literal]
     conclusion := "属于使人肢体残废或者毁人容貌、使人丧失听觉、视觉或者其他器官机能、其他对于人身健康有重大伤害情形之一的，属于第95条重伤；三种情形均不成立的不属于。"
     scopeNote := "只核第95条重伤的三类情形：“肢体残废或者毁人容貌”“丧失听觉、视觉或者其他器官机能”“其他对于人身健康有重大伤害”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于使人肢体残废或者毁人容貌、使人丧失听觉、视觉或者其他器官机能、其他对于人身健康有重大伤害情形之一。"] },
   fun f =>
     (f.causesLimbDisabilityOrDisfigurement.or
       f.causesLossOfHearingSightOrOtherOrganFunction).or
       f.causesOtherMajorHarmToPersonalHealth⟩

theorem art95_serious_injury_iff (f : SeriousInjuryFacts) :
    art95SeriousInjury.expected f = .established ↔
      (f.causesLimbDisabilityOrDisfigurement = .established ∨
        f.causesLossOfHearingSightOrOtherOrganFunction = .established ∨
        f.causesOtherMajorHarmToPersonalHealth = .established) := by
  unfold art95SeriousInjury
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art95_serious_injury_negated_iff (f : SeriousInjuryFacts) :
    art95SeriousInjury.expected f = .negated ↔
      (f.causesLimbDisabilityOrDisfigurement = .negated ∧
        f.causesLossOfHearingSightOrOtherOrganFunction = .negated ∧
        f.causesOtherMajorHarmToPersonalHealth = .negated) := by
  unfold art95SeriousInjury
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art95_serious_injury_edges :
    art95SeriousInjury.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art95SeriousInjury.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art95SeriousInjury.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art95SeriousInjury.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art95SeriousInjury.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art95SeriousInjury.expected ⟨.undetermined, .negated, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art95SeriousInjury.reading.source.provision.article.base,
        art95SeriousInjury.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(95, "1")] := rfl

end CnLaw.Semantics.CriminalSeriousInjuryDefinition
