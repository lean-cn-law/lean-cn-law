import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第十四条：重要进口商品和大型成套设备装运前预检验、监造监装

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第十四条：

对重要的进口商品和大型的成套设备，收货人应当依据对外贸易合同约定在出口国装运前进行预检验、监造或者监装，主管部门应当加强监督；商检机构根据需要可以派出检验人员参加。

本模块核验第14条：重要进口商品和大型成套设备 ∧ 收货人依合同约定在出口国装运前预检验、监造或监装 ∧ 主管部门加强监督 ∧ 商检机构根据需要可派检验人员参加 → 第14条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure PreShipmentInspectionSupervisionFacts where
  /-- 重要的进口商品和大型的成套设备。 -/
  importantImportCommoditiesOrLargeCompleteEquipment : FactStatus
  /-- 收货人依据对外贸易合同约定在出口国装运前进行预检验、监造或者监装。 -/
  consigneePreInspectionSupervisionOrSupervisionOfLoadingPerContract : FactStatus
  /-- 主管部门加强监督。 -/
  competentDepartmentStrengthensSupervision : FactStatus
  /-- 商检机构根据需要可以派出检验人员参加。 -/
  inspectionInstitutionMaySendInspectionPersonnelAsNeeded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14PreShipmentInspectionSupervision :
    LegalModel (PreShipmentInspectionSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 14 "1"
       "对重要的进口商品和大型的成套设备，收货人应当依据对外贸易合同约定在出口国装运前进行预检验、监造或者监装，主管部门应当加强监督；商检机构根据需要可以派出检验人员参加。"
     methods := [.literal]
     conclusion := "重要进口商品和大型成套设备 ∧ 收货人依合同约定在出口国装运前预检验、监造或监装 ∧ 主管部门加强监督 ∧ 商检机构根据需要可派检验人员参加的，第14条要求成立；四项之一不成立的不成立。"
     scopeNote := "只核第14条四项：重要商品成套设备范围、合同约定的出口国装运前检验监造监装、主管部门监督及商检机构派员的认定由外部事实或有权解释核定；“可以派出”为授权性规范。"
     externalFacts := ["是否属于重要的进口商品和大型成套设备，收货人是否依据对外贸易合同约定在出口国装运前进行预检验、监造或者监装，主管部门是否加强监督，商检机构是否需要派出检验人员参加。"] },
   fun f =>
     (((f.importantImportCommoditiesOrLargeCompleteEquipment.and
        f.consigneePreInspectionSupervisionOrSupervisionOfLoadingPerContract).and
        f.competentDepartmentStrengthensSupervision).and
        f.inspectionInstitutionMaySendInspectionPersonnelAsNeeded)⟩

theorem art14_preshipment_inspection_supervision_iff
    (f : PreShipmentInspectionSupervisionFacts) :
    art14PreShipmentInspectionSupervision.expected f = .established ↔
      (f.importantImportCommoditiesOrLargeCompleteEquipment = .established ∧
        f.consigneePreInspectionSupervisionOrSupervisionOfLoadingPerContract = .established ∧
        f.competentDepartmentStrengthensSupervision = .established ∧
        f.inspectionInstitutionMaySendInspectionPersonnelAsNeeded = .established) := by
  unfold art14PreShipmentInspectionSupervision
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_preshipment_inspection_supervision_negated_iff
    (f : PreShipmentInspectionSupervisionFacts) :
    art14PreShipmentInspectionSupervision.expected f = .negated ↔
      (f.importantImportCommoditiesOrLargeCompleteEquipment = .negated ∨
        f.consigneePreInspectionSupervisionOrSupervisionOfLoadingPerContract = .negated ∨
        f.competentDepartmentStrengthensSupervision = .negated ∨
        f.inspectionInstitutionMaySendInspectionPersonnelAsNeeded = .negated) := by
  unfold art14PreShipmentInspectionSupervision
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_preshipment_inspection_supervision_edges :
    art14PreShipmentInspectionSupervision.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art14PreShipmentInspectionSupervision.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art14PreShipmentInspectionSupervision.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art14PreShipmentInspectionSupervision.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art14PreShipmentInspectionSupervision.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art14PreShipmentInspectionSupervision.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14PreShipmentInspectionSupervision.reading.source.provision.article.base,
        art14PreShipmentInspectionSupervision.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision
