import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十五条：政务活动和其他社会活动中使用电子签名数据电文的具体办法

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三十五条：

国务院或者国务院规定的部门可以依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。

本模块核验第35条：国务院或者国务院规定的部门依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法 → 第35条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure GovernmentMeasuresFacts where
  /-- 国务院或者国务院规定的部门依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。 -/
  stateCouncilOrDesignatedDepartmentsFormulateElectronicSignatureMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35GovernmentMeasures :
    LegalModel (GovernmentMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 35 "1"
       "国务院或者国务院规定的部门可以依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。"
     methods := [.literal]
     conclusion := "国务院或者国务院规定的部门依据本法制定政务活动和其他社会活动中使用电子签名、数据电文具体办法的，第35条要求成立；否则不成立。"
     scopeNote := "只核第35条：国务院或国务院规定部门制定政务活动和其他社会活动中使用电子签名数据电文具体办法的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["国务院或者国务院规定的部门是否可以依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法"] },
   fun f => f.stateCouncilOrDesignatedDepartmentsFormulateElectronicSignatureMeasures⟩

theorem art35_government_measures_iff (f : GovernmentMeasuresFacts) :
    art35GovernmentMeasures.expected f = .established ↔
      f.stateCouncilOrDesignatedDepartmentsFormulateElectronicSignatureMeasures = .established := by
  unfold art35GovernmentMeasures
  rfl

theorem art35_government_measures_negated_iff (f : GovernmentMeasuresFacts) :
    art35GovernmentMeasures.expected f = .negated ↔
      f.stateCouncilOrDesignatedDepartmentsFormulateElectronicSignatureMeasures = .negated := by
  unfold art35GovernmentMeasures
  rfl

theorem art35_government_measures_edges :
    art35GovernmentMeasures.expected ⟨.established⟩ = .established ∧
    art35GovernmentMeasures.expected ⟨.negated⟩ = .negated ∧
    art35GovernmentMeasures.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35GovernmentMeasures.reading.source.provision.article.base,
        art35GovernmentMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures
