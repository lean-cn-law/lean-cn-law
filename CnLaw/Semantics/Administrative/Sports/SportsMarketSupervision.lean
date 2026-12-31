import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零三条：体育市场监督管理

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零三条：

县级以上人民政府市场监管、体育行政等部门按照各自职责对体育市场进行监督管理。

本模块核验第103条：县级以上人民政府市场监管、体育行政等部门 ∧ 按照各自职责对体育市场进行监督管理 → 第103条要求成立。
部门范围与职责的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure SportsMarketSupervisionFacts where
  /-- 县级以上人民政府市场监管、体育行政等部门。 -/
  isCountyLevelMarketRegulationOrSportsDepartment : FactStatus
  /-- 按照各自职责对体育市场进行监督管理。 -/
  supervisesSportsMarketWithinOwnDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103SportsMarketSupervision :
    LegalModel (SportsMarketSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 103 "1"
       "县级以上人民政府市场监管、体育行政等部门按照各自职责对体育市场进行监督管理。"
     methods := [.literal]
     conclusion := "县级以上人民政府市场监管、体育行政等部门按照各自职责对体育市场进行监督管理的，第103条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第103条两要件：部门范围与各自职责的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上人民政府市场监管、体育行政等部门，是否按照各自职责对体育市场进行监督管理。"] },
   fun f =>
     f.isCountyLevelMarketRegulationOrSportsDepartment.and
       f.supervisesSportsMarketWithinOwnDuties⟩

theorem art103_sports_market_supervision_iff (f : SportsMarketSupervisionFacts) :
    art103SportsMarketSupervision.expected f = .established ↔
      (f.isCountyLevelMarketRegulationOrSportsDepartment = .established ∧
        f.supervisesSportsMarketWithinOwnDuties = .established) := by
  unfold art103SportsMarketSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art103_sports_market_supervision_negated_iff (f : SportsMarketSupervisionFacts) :
    art103SportsMarketSupervision.expected f = .negated ↔
      (f.isCountyLevelMarketRegulationOrSportsDepartment = .negated ∨
        f.supervisesSportsMarketWithinOwnDuties = .negated) := by
  unfold art103SportsMarketSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art103_sports_market_supervision_edges :
    art103SportsMarketSupervision.expected ⟨.established, .established⟩ = .established ∧
    art103SportsMarketSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art103SportsMarketSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art103SportsMarketSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art103SportsMarketSupervision.reading.source.provision.article.base,
        art103SportsMarketSupervision.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(103, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision
