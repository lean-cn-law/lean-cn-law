import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十五条：体育宣传周

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十五条：

每年8月8日全民健身日所在周为体育宣传周。

本模块核验第15条：每年8月8日全民健身日所在周即第15条所称体育宣传周。
该周是否包含8月8日全民健身日的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek

open CnLaw CnLaw.Organization

@[legal_model] structure SportsPublicityWeekFacts where
  /-- 该周为每年8月8日全民健身日所在周。 -/
  isWeekContainingAugust8NationalFitnessDay : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15SportsPublicityWeek :
    LegalModel (SportsPublicityWeekFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 15 "1"
       "每年8月8日全民健身日所在周为体育宣传周。"
     methods := [.literal]
     conclusion := "某周为每年8月8日全民健身日所在周的，该周为第15条所称体育宣传周；非该周的，不成立。"
     scopeNote := "只核第15条体育宣传周的指定：该周是否包含每年8月8日全民健身日的认定由外部事实或有权解释核定。"
     externalFacts := ["该周是否为每年8月8日全民健身日所在周。"] },
   fun f => f.isWeekContainingAugust8NationalFitnessDay⟩

theorem art15_sports_publicity_week_iff (f : SportsPublicityWeekFacts) :
    art15SportsPublicityWeek.expected f = .established ↔
      f.isWeekContainingAugust8NationalFitnessDay = .established := by
  rfl

theorem art15_sports_publicity_week_negated_iff (f : SportsPublicityWeekFacts) :
    art15SportsPublicityWeek.expected f = .negated ↔
      f.isWeekContainingAugust8NationalFitnessDay = .negated := by
  rfl

theorem art15_sports_publicity_week_edges :
    art15SportsPublicityWeek.expected ⟨.established⟩ = .established ∧
    art15SportsPublicityWeek.expected ⟨.negated⟩ = .negated ∧
    art15SportsPublicityWeek.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art15SportsPublicityWeek.reading.source.provision.article.base,
        art15SportsPublicityWeek.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(15, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek
