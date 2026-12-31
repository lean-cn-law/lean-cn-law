import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十八条：体育运动水平、教练员职称与裁判员技术等级制度

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十八条：

国家实行体育运动水平等级、教练员职称等级和裁判员技术等级制度。

本模块核验第48条：实行体育运动水平等级制度 ∧ 教练员职称等级制度 ∧ 裁判员技术等级制度 → 第48条要求成立。
各等级制度的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsRankSystems

open CnLaw CnLaw.Organization

@[legal_model] structure SportsRankSystemsFacts where
  /-- 国家实行体育运动水平等级制度。 -/
  implementsSportsLevelGradingSystem : FactStatus
  /-- 国家实行教练员职称等级制度。 -/
  implementsCoachTitleGradingSystem : FactStatus
  /-- 国家实行裁判员技术等级制度。 -/
  implementsRefereeTechnicalGradingSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48SportsRankSystems :
    LegalModel (SportsRankSystemsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 48 "1"
       "国家实行体育运动水平等级、教练员职称等级和裁判员技术等级制度。"
     methods := [.literal]
     conclusion := "实行体育运动水平等级制度 ∧ 教练员职称等级制度 ∧ 裁判员技术等级制度的，第48条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第48条三项等级制度：各等级制度的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行体育运动水平等级制度，是否实行教练员职称等级制度，是否实行裁判员技术等级制度。"] },
   fun f =>
     (f.implementsSportsLevelGradingSystem.and
        f.implementsCoachTitleGradingSystem).and
        f.implementsRefereeTechnicalGradingSystem⟩

theorem art48_sports_rank_systems_iff (f : SportsRankSystemsFacts) :
    art48SportsRankSystems.expected f = .established ↔
      (f.implementsSportsLevelGradingSystem = .established ∧
        f.implementsCoachTitleGradingSystem = .established ∧
        f.implementsRefereeTechnicalGradingSystem = .established) := by
  unfold art48SportsRankSystems
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art48_sports_rank_systems_negated_iff (f : SportsRankSystemsFacts) :
    art48SportsRankSystems.expected f = .negated ↔
      (f.implementsSportsLevelGradingSystem = .negated ∨
        f.implementsCoachTitleGradingSystem = .negated ∨
        f.implementsRefereeTechnicalGradingSystem = .negated) := by
  unfold art48SportsRankSystems
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art48_sports_rank_systems_edges :
    art48SportsRankSystems.expected ⟨.established, .established, .established⟩ = .established ∧
    art48SportsRankSystems.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art48SportsRankSystems.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art48SportsRankSystems.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art48SportsRankSystems.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art48SportsRankSystems.reading.source.provision.article.base,
        art48SportsRankSystems.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(48, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsRankSystems
