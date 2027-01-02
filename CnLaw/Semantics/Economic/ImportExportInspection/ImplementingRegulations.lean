import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十八条：国务院制定实施条例

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第三十八条：

国务院根据本法制定实施条例。

本模块核验第38条：国务院根据本法制定实施条例 → 第38条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations

open CnLaw CnLaw.Organization

@[legal_model] structure ImplementingRegulationsFacts where
  /-- 国务院根据本法制定实施条例。 -/
  stateCouncilFormulatesImplementingRegulationsPerThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38ImplementingRegulations :
    LegalModel (ImplementingRegulationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 38 "1"
       "国务院根据本法制定实施条例。"
     methods := [.literal]
     conclusion := "国务院根据本法制定实施条例的，第38条要求成立；否则不成立。"
     scopeNote := "只核第38条：国务院制定实施条例的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院是否根据本法制定实施条例。"] },
   fun f => f.stateCouncilFormulatesImplementingRegulationsPerThisLaw⟩

theorem art38_implementing_regulations_iff (f : ImplementingRegulationsFacts) :
    art38ImplementingRegulations.expected f = .established ↔
      f.stateCouncilFormulatesImplementingRegulationsPerThisLaw = .established := by
  unfold art38ImplementingRegulations
  rfl

theorem art38_implementing_regulations_negated_iff (f : ImplementingRegulationsFacts) :
    art38ImplementingRegulations.expected f = .negated ↔
      f.stateCouncilFormulatesImplementingRegulationsPerThisLaw = .negated := by
  unfold art38ImplementingRegulations
  rfl

theorem art38_implementing_regulations_edges :
    art38ImplementingRegulations.expected ⟨.established⟩ = .established ∧
    art38ImplementingRegulations.expected ⟨.negated⟩ = .negated ∧
    art38ImplementingRegulations.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art38ImplementingRegulations.reading.source.provision.article.base,
        art38ImplementingRegulations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(38, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations
