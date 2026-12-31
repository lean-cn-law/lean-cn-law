import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海上交通安全法》第六十六条：海上遇险人员生命救助权利与优先

现行《中华人民共和国海上交通安全法》（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）第六十六条：

海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。

本模块核验第66条：海上遇险人员依法享有获得生命救助的权利 ∧ 生命救助优先于环境和财产救助 → 第66条要求成立。
权利与优先性的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties

open CnLaw CnLaw.Organization

@[legal_model] structure LifeRescuePriorityFacts where
  /-- 海上遇险人员依法享有获得生命救助的权利。 -/
  personsInDistressEnjoyRightToLifeRescuePerLaw : FactStatus
  /-- 生命救助优先于环境和财产救助。 -/
  lifeRescuePriorityOverEnvironmentAndPropertyRescue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66LifeRescuePriority :
    LegalModel (LifeRescuePriorityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_005", "2021-09-01"⟩ 66 "1"
       "海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。"
     methods := [.literal]
     conclusion := "海上遇险人员享有生命救助权利 ∧ 生命救助优先于环境和财产救助的，第66条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第66条两要件：遇险人员生命救助权利与救助优先顺位的认定由外部事实或有权解释核定。"
     externalFacts := ["是否海上遇险人员依法享有获得生命救助的权利，是否生命救助优先于环境和财产救助。"] },
   fun f =>
     f.personsInDistressEnjoyRightToLifeRescuePerLaw.and
       f.lifeRescuePriorityOverEnvironmentAndPropertyRescue⟩

theorem art66_life_rescue_priority_iff (f : LifeRescuePriorityFacts) :
    art66LifeRescuePriority.expected f = .established ↔
      (f.personsInDistressEnjoyRightToLifeRescuePerLaw = .established ∧
        f.lifeRescuePriorityOverEnvironmentAndPropertyRescue = .established) := by
  unfold art66LifeRescuePriority
  simp only [FactStatus.and_eq_established_iff]

theorem art66_life_rescue_priority_negated_iff (f : LifeRescuePriorityFacts) :
    art66LifeRescuePriority.expected f = .negated ↔
      (f.personsInDistressEnjoyRightToLifeRescuePerLaw = .negated ∨
        f.lifeRescuePriorityOverEnvironmentAndPropertyRescue = .negated) := by
  unfold art66LifeRescuePriority
  simp only [FactStatus.and_eq_negated_iff]

theorem art66_life_rescue_priority_edges :
    art66LifeRescuePriority.expected ⟨.established, .established⟩ = .established ∧
    art66LifeRescuePriority.expected ⟨.negated, .established⟩ = .negated ∧
    art66LifeRescuePriority.expected ⟨.established, .negated⟩ = .negated ∧
    art66LifeRescuePriority.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art66LifeRescuePriority.reading.source.provision.article.base,
        art66LifeRescuePriority.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(66, "1")] := rfl

end CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties
