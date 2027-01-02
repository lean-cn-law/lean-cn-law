import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第十六条：有关规定制定

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第十六条：

中华人民共和国政府依据本法制定有关规定。

本模块核验第16条：中华人民共和国政府依据本法制定有关规定 → 第16条要求成立。
制定机关与依据的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations

open CnLaw CnLaw.Organization

@[legal_model] structure ImplementingRegulationsFacts where
  /-- 中华人民共和国政府依据本法制定有关规定。 -/
  prcGovernmentFormulatesRelevantRegulationsPerThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ImplementingRegulations :
    LegalModel (ImplementingRegulationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 16 "1"
       "中华人民共和国政府依据本法制定有关规定。"
     methods := [.literal]
     conclusion := "中华人民共和国政府依据本法制定有关规定的，第16条要求成立；否则不成立。"
     scopeNote := "只核第16条制定机关与依据要件；有关规定的具体内容由外部事实或有权解释核定。"
     externalFacts := ["是否中华人民共和国政府依据本法制定有关规定。"] },
   fun f => f.prcGovernmentFormulatesRelevantRegulationsPerThisLaw⟩

theorem art16_implementing_regulations_iff (f : ImplementingRegulationsFacts) :
    art16ImplementingRegulations.expected f = .established ↔
      f.prcGovernmentFormulatesRelevantRegulationsPerThisLaw = .established := by
  unfold art16ImplementingRegulations
  rfl

theorem art16_implementing_regulations_negated_iff (f : ImplementingRegulationsFacts) :
    art16ImplementingRegulations.expected f = .negated ↔
      f.prcGovernmentFormulatesRelevantRegulationsPerThisLaw = .negated := by
  unfold art16ImplementingRegulations
  rfl

theorem art16_implementing_regulations_edges :
    art16ImplementingRegulations.expected ⟨.established⟩ = .established ∧
    art16ImplementingRegulations.expected ⟨.negated⟩ = .negated ∧
    art16ImplementingRegulations.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16ImplementingRegulations.reading.source.provision.article.base,
        art16ImplementingRegulations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations
