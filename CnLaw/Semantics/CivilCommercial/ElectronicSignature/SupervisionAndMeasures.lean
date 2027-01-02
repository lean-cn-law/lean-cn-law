import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二十五条：信息产业主管部门具体管理办法与监督管理

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二十五条：

国务院信息产业主管部门依照本法制定电子认证服务业的具体管理办法，对电子认证服务提供者依法实施监督管理。

本模块核验第25条：国务院信息产业主管部门依照本法制定具体管理办法 ∧ 对电子认证服务提供者依法实施监督管理 → 第25条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure SupervisionAndMeasuresFacts where
  /-- 国务院信息产业主管部门依照本法制定电子认证服务业的具体管理办法。 -/
  formulatesSpecificManagementMeasuresPerThisLaw : FactStatus
  /-- 对电子认证服务提供者依法实施监督管理。 -/
  implementsSupervisionOverProvidersAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25SupervisionAndMeasures :
    LegalModel (SupervisionAndMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 25 "1"
       "国务院信息产业主管部门依照本法制定电子认证服务业的具体管理办法，对电子认证服务提供者依法实施监督管理。"
     methods := [.literal]
     conclusion := "国务院信息产业主管部门依照本法制定具体管理办法 ∧ 对电子认证服务提供者依法实施监督管理的，第25条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第25条两要件：制定具体管理办法及依法实施监督管理的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院信息产业主管部门是否依照本法制定电子认证服务业的具体管理办法", "是否对电子认证服务提供者依法实施监督管理"] },
   fun f =>
     f.formulatesSpecificManagementMeasuresPerThisLaw.and
       f.implementsSupervisionOverProvidersAccordingToLaw⟩

theorem art25_supervision_and_measures_iff (f : SupervisionAndMeasuresFacts) :
    art25SupervisionAndMeasures.expected f = .established ↔
      (f.formulatesSpecificManagementMeasuresPerThisLaw = .established ∧
        f.implementsSupervisionOverProvidersAccordingToLaw = .established) := by
  unfold art25SupervisionAndMeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art25_supervision_and_measures_negated_iff (f : SupervisionAndMeasuresFacts) :
    art25SupervisionAndMeasures.expected f = .negated ↔
      (f.formulatesSpecificManagementMeasuresPerThisLaw = .negated ∨
        f.implementsSupervisionOverProvidersAccordingToLaw = .negated) := by
  unfold art25SupervisionAndMeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_supervision_and_measures_edges :
    art25SupervisionAndMeasures.expected ⟨.established, .established⟩ = .established ∧
    art25SupervisionAndMeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art25SupervisionAndMeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art25SupervisionAndMeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25SupervisionAndMeasures.reading.source.provision.article.base,
        art25SupervisionAndMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures
