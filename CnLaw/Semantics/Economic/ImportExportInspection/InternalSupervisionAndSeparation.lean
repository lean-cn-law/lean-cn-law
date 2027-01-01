import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十条：内部监督制度与主要岗位职责分离制约

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第三十条：

国家商检部门和商检机构应当建立健全内部监督制度，对其工作人员的执法活动进行监督检查。

商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限应当明确，并相互分离、相互制约。

本模块分款核验第30条：
- 第1款：建立健全内部监督制度 ∧ 对工作人员执法活动监督检查 → 第1款要求成立。
- 第2款：主要岗位职责权限明确 ∧ 相互分离相互制约 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation

open CnLaw CnLaw.Organization

@[legal_model] structure InternalSupervisionFacts where
  /-- 建立健全内部监督制度。 -/
  establishesAndImprovesInternalSupervisionSystem : FactStatus
  /-- 对其工作人员的执法活动进行监督检查。 -/
  supervisesAndInspectsStaffLawEnforcementActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30InternalSupervision :
    LegalModel (InternalSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 30 "1"
       "国家商检部门和商检机构应当建立健全内部监督制度，对其工作人员的执法活动进行监督检查。"
     methods := [.literal]
     conclusion := "建立健全内部监督制度 ∧ 对工作人员执法活动监督检查的，第30条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第30条第1款两要件：内部监督制度及执法活动监督检查的认定由外部事实或有权解释核定。"
     externalFacts := ["国家商检部门和商检机构是否建立健全内部监督制度，是否对其工作人员的执法活动进行监督检查。"] },
   fun f =>
     f.establishesAndImprovesInternalSupervisionSystem.and
       f.supervisesAndInspectsStaffLawEnforcementActivities⟩

theorem art30_internal_supervision_iff (f : InternalSupervisionFacts) :
    art30InternalSupervision.expected f = .established ↔
      (f.establishesAndImprovesInternalSupervisionSystem = .established ∧
        f.supervisesAndInspectsStaffLawEnforcementActivities = .established) := by
  unfold art30InternalSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art30_internal_supervision_negated_iff (f : InternalSupervisionFacts) :
    art30InternalSupervision.expected f = .negated ↔
      (f.establishesAndImprovesInternalSupervisionSystem = .negated ∨
        f.supervisesAndInspectsStaffLawEnforcementActivities = .negated) := by
  unfold art30InternalSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_internal_supervision_edges :
    art30InternalSupervision.expected ⟨.established, .established⟩ = .established ∧
    art30InternalSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art30InternalSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art30InternalSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure PostSeparationFacts where
  /-- 商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限明确。 -/
  mainPostDutiesAndAuthorityClearlyDefined : FactStatus
  /-- 主要岗位相互分离、相互制约。 -/
  mainPostsMutuallySeparatedAndRestrained : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30PostSeparation :
    LegalModel (PostSeparationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 30 "2"
       "商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限应当明确，并相互分离、相互制约。"
     methods := [.literal]
     conclusion := "主要岗位职责权限明确 ∧ 相互分离相互制约的，第30条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第30条第2款两要件：受理报检、检验、出证放行等主要岗位职责权限明确及相互分离制约的认定由外部事实或有权解释核定。"
     externalFacts := ["商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限是否明确，是否相互分离、相互制约。"] },
   fun f =>
     f.mainPostDutiesAndAuthorityClearlyDefined.and
       f.mainPostsMutuallySeparatedAndRestrained⟩

theorem art30_post_separation_iff (f : PostSeparationFacts) :
    art30PostSeparation.expected f = .established ↔
      (f.mainPostDutiesAndAuthorityClearlyDefined = .established ∧
        f.mainPostsMutuallySeparatedAndRestrained = .established) := by
  unfold art30PostSeparation
  simp only [FactStatus.and_eq_established_iff]

theorem art30_post_separation_negated_iff (f : PostSeparationFacts) :
    art30PostSeparation.expected f = .negated ↔
      (f.mainPostDutiesAndAuthorityClearlyDefined = .negated ∨
        f.mainPostsMutuallySeparatedAndRestrained = .negated) := by
  unfold art30PostSeparation
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_post_separation_edges :
    art30PostSeparation.expected ⟨.established, .established⟩ = .established ∧
    art30PostSeparation.expected ⟨.negated, .established⟩ = .negated ∧
    art30PostSeparation.expected ⟨.established, .negated⟩ = .negated ∧
    art30PostSeparation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30InternalSupervision.reading.source.provision.article.base,
        art30InternalSupervision.reading.source.provision.paragraph),
     (art30PostSeparation.reading.source.provision.article.base,
        art30PostSeparation.reading.source.provision.paragraph)] =
      [(30, "1"), (30, "2")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation
