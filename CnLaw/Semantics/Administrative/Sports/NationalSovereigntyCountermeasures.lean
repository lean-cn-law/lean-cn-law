import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百二十条：损害国家主权等权益的应对措施

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百二十条：

任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。

本模块核验第120条：任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严 ∧ 中华人民共和国根据实际情况采取相应措施 → 第120条要求成立。
损害认定与措施选择的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures

open CnLaw CnLaw.Organization

@[legal_model] structure NationalSovereigntyCountermeasuresFacts where
  /-- 任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严。 -/
  foreignActorHarmsPRCSovereigntySecurityInterestsOrDignity : FactStatus
  /-- 中华人民共和国根据实际情况采取相应措施。 -/
  prcTakesCorrespondingMeasuresBasedOnActualSituation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120NationalSovereigntyCountermeasures :
    LegalModel (NationalSovereigntyCountermeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 120 "1"
       "任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。"
     methods := [.literal]
     conclusion := "任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严 ∧ 中华人民共和国根据实际情况采取相应措施的，第120条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第120条两要件：损害行为与措施选择的认定由外部事实或有权解释核定；“可以”作为裁量措施入参。"
     externalFacts := ["是否任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严，是否中华人民共和国根据实际情况采取相应措施。"] },
   fun f =>
     f.foreignActorHarmsPRCSovereigntySecurityInterestsOrDignity.and
       f.prcTakesCorrespondingMeasuresBasedOnActualSituation⟩

theorem art120_national_sovereignty_countermeasures_iff (f : NationalSovereigntyCountermeasuresFacts) :
    art120NationalSovereigntyCountermeasures.expected f = .established ↔
      (f.foreignActorHarmsPRCSovereigntySecurityInterestsOrDignity = .established ∧
        f.prcTakesCorrespondingMeasuresBasedOnActualSituation = .established) := by
  unfold art120NationalSovereigntyCountermeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art120_national_sovereignty_countermeasures_negated_iff (f : NationalSovereigntyCountermeasuresFacts) :
    art120NationalSovereigntyCountermeasures.expected f = .negated ↔
      (f.foreignActorHarmsPRCSovereigntySecurityInterestsOrDignity = .negated ∨
        f.prcTakesCorrespondingMeasuresBasedOnActualSituation = .negated) := by
  unfold art120NationalSovereigntyCountermeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art120_national_sovereignty_countermeasures_edges :
    art120NationalSovereigntyCountermeasures.expected ⟨.established, .established⟩ = .established ∧
    art120NationalSovereigntyCountermeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art120NationalSovereigntyCountermeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art120NationalSovereigntyCountermeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art120NationalSovereigntyCountermeasures.reading.source.provision.article.base,
        art120NationalSovereigntyCountermeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(120, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures
