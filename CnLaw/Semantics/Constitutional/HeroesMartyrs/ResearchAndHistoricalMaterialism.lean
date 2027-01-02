import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十五条：鼓励支持英雄烈士事迹精神研究与唯物史观指导

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十五条：

国家鼓励和支持开展对英雄烈士事迹和精神的研究，以辩证唯物主义和历史唯物主义为指导认识和记述历史。

本模块核验第15条：国家鼓励支持开展研究 ∧ 以辩证唯物主义和历史唯物主义为指导认识和记述历史 → 第15条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism

open CnLaw CnLaw.Organization

@[legal_model] structure ResearchAndGuidanceFacts where
  /-- 国家鼓励和支持开展对英雄烈士事迹和精神的研究。 -/
  stateEncouragesAndSupportsResearchOnDeedsAndSpirit : FactStatus
  /-- 以辩证唯物主义和历史唯物主义为指导认识和记述历史。 -/
  understandsAndRecordsHistoryGuidedByDialecticalAndHistoricalMaterialism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15ResearchAndHistoricalMaterialism :
    LegalModel (ResearchAndGuidanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 15 "1"
       "国家鼓励和支持开展对英雄烈士事迹和精神的研究，以辩证唯物主义和历史唯物主义为指导认识和记述历史。"
     methods := [.literal]
     conclusion := "鼓励支持开展研究 ∧ 以辩证唯物主义和历史唯物主义为指导认识和记述历史的，第15条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第15条两要件：鼓励支持研究及唯物史观指导认识和记述历史的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持开展对英雄烈士事迹和精神的研究", "是否以辩证唯物主义和历史唯物主义为指导认识和记述历史"] },
   fun f =>
     f.stateEncouragesAndSupportsResearchOnDeedsAndSpirit.and
       f.understandsAndRecordsHistoryGuidedByDialecticalAndHistoricalMaterialism⟩

theorem art15_research_and_historical_materialism_iff (f : ResearchAndGuidanceFacts) :
    art15ResearchAndHistoricalMaterialism.expected f = .established ↔
      (f.stateEncouragesAndSupportsResearchOnDeedsAndSpirit = .established ∧
        f.understandsAndRecordsHistoryGuidedByDialecticalAndHistoricalMaterialism = .established) := by
  unfold art15ResearchAndHistoricalMaterialism
  simp only [FactStatus.and_eq_established_iff]

theorem art15_research_and_historical_materialism_negated_iff (f : ResearchAndGuidanceFacts) :
    art15ResearchAndHistoricalMaterialism.expected f = .negated ↔
      (f.stateEncouragesAndSupportsResearchOnDeedsAndSpirit = .negated ∨
        f.understandsAndRecordsHistoryGuidedByDialecticalAndHistoricalMaterialism = .negated) := by
  unfold art15ResearchAndHistoricalMaterialism
  simp only [FactStatus.and_eq_negated_iff]

theorem art15_research_and_historical_materialism_edges :
    art15ResearchAndHistoricalMaterialism.expected ⟨.established, .established⟩ = .established ∧
    art15ResearchAndHistoricalMaterialism.expected ⟨.negated, .established⟩ = .negated ∧
    art15ResearchAndHistoricalMaterialism.expected ⟨.established, .negated⟩ = .negated ∧
    art15ResearchAndHistoricalMaterialism.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art15ResearchAndHistoricalMaterialism.reading.source.provision.article.base,
        art15ResearchAndHistoricalMaterialism.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(15, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism
