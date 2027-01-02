import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第八条：主管部门、有关部门与社区矫正委员会

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第八条：

国务院司法行政部门主管全国的社区矫正工作。县级以上地方人民政府司法行政部门主管本行政区域内的社区矫正工作。

人民法院、人民检察院、公安机关和其他有关部门依照各自职责，依法做好社区矫正工作。人民检察院依法对社区矫正工作实行法律监督。

地方人民政府根据需要设立社区矫正委员会，负责统筹协调和指导本行政区域内的社区矫正工作。

本模块核验第8条的三款：
第一款：国务院司法行政部门 ∨ 县级以上地方人民政府司法行政部门 → 属于第8条第一款司法行政部门主管范围；
第二款第一句：人民法院、人民检察院、公安机关和其他有关部门 ∧ 依照各自职责依法做好社区矫正工作 → 有关部门职责要求成立；
第二款第二句：人民检察院 ∧ 依法对社区矫正工作实行法律监督 → 第8条第二款法律监督要求成立；
第三款：地方人民政府根据需要 ∧ 设立社区矫正委员会 ∧ 负责统筹协调和指导本行政区域内的社区矫正工作 → 第8条第三款要求成立。
“国务院司法行政部门”“县级以上地方人民政府司法行政部门”“各自职责”“法律监督”“根据需要”“统筹协调和指导”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.Administration

open CnLaw CnLaw.Organization

/-! ## 一、第8条第一款：司法行政部门主管 -/

@[legal_model] structure JusticeAdministrationFacts where
  /-- 国务院司法行政部门。 -/
  isStateCouncilJusticeAdministration : FactStatus
  /-- 县级以上地方人民政府司法行政部门。 -/
  isLocalJusticeAdministrationAtOrAboveCountyLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8JusticeAdministration :
    LegalModel (JusticeAdministrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 8 "1"
       "国务院司法行政部门主管全国的社区矫正工作。县级以上地方人民政府司法行政部门主管本行政区域内的社区矫正工作。"
     methods := [.literal]
     conclusion := "国务院司法行政部门 ∨ 县级以上地方人民政府司法行政部门的，属于第8条第一款司法行政部门主管范围；两类均不成立的不属于。"
     scopeNote := "只核第8条第一款两类司法行政部门的主管范围：“国务院司法行政部门”“县级以上地方人民政府司法行政部门”的认定由外部事实或有权解释核定；全国与行政区域内的层级区分见条文本身。"
     externalFacts := ["是否国务院司法行政部门，是否县级以上地方人民政府司法行政部门。"] },
   fun f =>
     f.isStateCouncilJusticeAdministration.or
       f.isLocalJusticeAdministrationAtOrAboveCountyLevel⟩

theorem art8_justice_administration_iff (f : JusticeAdministrationFacts) :
    art8JusticeAdministration.expected f = .established ↔
      (f.isStateCouncilJusticeAdministration = .established ∨
        f.isLocalJusticeAdministrationAtOrAboveCountyLevel = .established) := by
  unfold art8JusticeAdministration
  simp only [FactStatus.or_eq_established_iff]

theorem art8_justice_administration_negated_iff (f : JusticeAdministrationFacts) :
    art8JusticeAdministration.expected f = .negated ↔
      (f.isStateCouncilJusticeAdministration = .negated ∧
        f.isLocalJusticeAdministrationAtOrAboveCountyLevel = .negated) := by
  unfold art8JusticeAdministration
  simp only [FactStatus.or_eq_negated_iff]

theorem art8_justice_administration_edges :
    art8JusticeAdministration.expected ⟨.established, .negated⟩ = .established ∧
    art8JusticeAdministration.expected ⟨.negated, .established⟩ = .established ∧
    art8JusticeAdministration.expected ⟨.negated, .negated⟩ = .negated ∧
    art8JusticeAdministration.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第8条第二款第一句：人民法院、人民检察院、公安机关和其他有关部门的职责 -/

@[legal_model] structure RelatedDepartmentsFacts where
  /-- 人民法院、人民检察院、公安机关和其他有关部门。 -/
  isCourtProcuratoratePoliceOrOtherDepartment : FactStatus
  /-- 依照各自职责，依法做好社区矫正工作。 -/
  performsDutiesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8RelatedDepartmentDuties :
    LegalModel (RelatedDepartmentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 8 "2"
       "人民法院、人民检察院、公安机关和其他有关部门依照各自职责，依法做好社区矫正工作。"
     methods := [.literal]
     conclusion := "人民法院、人民检察院、公安机关和其他有关部门 ∧ 依照各自职责依法做好社区矫正工作的，第8条第二款第一句职责要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第8条第二款第一句“依照各自职责，依法做好社区矫正工作”的二要件：“各自职责”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否人民法院、人民检察院、公安机关和其他有关部门，是否依照各自职责依法做好社区矫正工作。"] },
   fun f =>
     f.isCourtProcuratoratePoliceOrOtherDepartment.and f.performsDutiesAccordingToLaw⟩

theorem art8_related_department_duties_iff (f : RelatedDepartmentsFacts) :
    art8RelatedDepartmentDuties.expected f = .established ↔
      (f.isCourtProcuratoratePoliceOrOtherDepartment = .established ∧
        f.performsDutiesAccordingToLaw = .established) := by
  unfold art8RelatedDepartmentDuties
  simp only [FactStatus.and_eq_established_iff]

theorem art8_related_department_duties_negated_iff (f : RelatedDepartmentsFacts) :
    art8RelatedDepartmentDuties.expected f = .negated ↔
      (f.isCourtProcuratoratePoliceOrOtherDepartment = .negated ∨
        f.performsDutiesAccordingToLaw = .negated) := by
  unfold art8RelatedDepartmentDuties
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_related_department_duties_edges :
    art8RelatedDepartmentDuties.expected ⟨.established, .established⟩ = .established ∧
    art8RelatedDepartmentDuties.expected ⟨.negated, .established⟩ = .negated ∧
    art8RelatedDepartmentDuties.expected ⟨.established, .negated⟩ = .negated ∧
    art8RelatedDepartmentDuties.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第8条第二款第二句：人民检察院法律监督 -/

@[legal_model] structure ProcuratorateSupervisionFacts where
  /-- 人民检察院。 -/
  isPeopleProcuratorate : FactStatus
  /-- 依法对社区矫正工作实行法律监督。 -/
  conductsLegalSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8ProcuratorateSupervision :
    LegalModel (ProcuratorateSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 8 "2"
       "人民检察院依法对社区矫正工作实行法律监督。"
     methods := [.literal]
     conclusion := "人民检察院 ∧ 依法对社区矫正工作实行法律监督的，第8条第二款第二句法律监督要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第8条第二款第二句“人民检察院依法对社区矫正工作实行法律监督”的二要件：“法律监督”的具体内容由外部事实或有权解释核定。"
     externalFacts := ["是否人民检察院，是否依法对社区矫正工作实行法律监督。"] },
   fun f => f.isPeopleProcuratorate.and f.conductsLegalSupervision⟩

theorem art8_procuratorate_supervision_iff (f : ProcuratorateSupervisionFacts) :
    art8ProcuratorateSupervision.expected f = .established ↔
      (f.isPeopleProcuratorate = .established ∧
        f.conductsLegalSupervision = .established) := by
  unfold art8ProcuratorateSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art8_procuratorate_supervision_negated_iff (f : ProcuratorateSupervisionFacts) :
    art8ProcuratorateSupervision.expected f = .negated ↔
      (f.isPeopleProcuratorate = .negated ∨
        f.conductsLegalSupervision = .negated) := by
  unfold art8ProcuratorateSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_procuratorate_supervision_edges :
    art8ProcuratorateSupervision.expected ⟨.established, .established⟩ = .established ∧
    art8ProcuratorateSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art8ProcuratorateSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art8ProcuratorateSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第8条第三款：社区矫正委员会 -/

@[legal_model] structure CommunityCorrectionCommitteeFacts where
  /-- 地方人民政府根据需要。 -/
  localGovernmentAsNeeded : FactStatus
  /-- 设立社区矫正委员会。 -/
  establishesCommittee : FactStatus
  /-- 负责统筹协调和指导本行政区域内的社区矫正工作。 -/
  coordinatesAndGuides : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8CommunityCorrectionCommittee :
    LegalModel (CommunityCorrectionCommitteeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 8 "3"
       "地方人民政府根据需要设立社区矫正委员会，负责统筹协调和指导本行政区域内的社区矫正工作。"
     methods := [.literal]
     conclusion := "地方人民政府根据需要 ∧ 设立社区矫正委员会 ∧ 负责统筹协调和指导本行政区域内的社区矫正工作的，第8条第三款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第8条第三款社区矫正委员会设立与职责的三要件：“根据需要”“统筹协调和指导”的认定由外部事实或有权解释核定。"
     externalFacts := ["地方人民政府是否根据需要，是否设立社区矫正委员会，是否负责统筹协调和指导本行政区域内的社区矫正工作。"] },
   fun f =>
     (f.localGovernmentAsNeeded.and f.establishesCommittee).and
       f.coordinatesAndGuides⟩

theorem art8_community_correction_committee_iff (f : CommunityCorrectionCommitteeFacts) :
    art8CommunityCorrectionCommittee.expected f = .established ↔
      (f.localGovernmentAsNeeded = .established ∧
        f.establishesCommittee = .established ∧
        f.coordinatesAndGuides = .established) := by
  unfold art8CommunityCorrectionCommittee
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_community_correction_committee_negated_iff
    (f : CommunityCorrectionCommitteeFacts) :
    art8CommunityCorrectionCommittee.expected f = .negated ↔
      (f.localGovernmentAsNeeded = .negated ∨
        f.establishesCommittee = .negated ∨
        f.coordinatesAndGuides = .negated) := by
  unfold art8CommunityCorrectionCommittee
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_community_correction_committee_edges :
    art8CommunityCorrectionCommittee.expected ⟨.established, .established, .established⟩ = .established ∧
    art8CommunityCorrectionCommittee.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8CommunityCorrectionCommittee.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8CommunityCorrectionCommittee.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8CommunityCorrectionCommittee.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8JusticeAdministration.reading.source.provision.article.base,
        art8JusticeAdministration.reading.source.provision.paragraph),
      (art8RelatedDepartmentDuties.reading.source.provision.article.base,
        art8RelatedDepartmentDuties.reading.source.provision.paragraph),
      (art8ProcuratorateSupervision.reading.source.provision.article.base,
        art8ProcuratorateSupervision.reading.source.provision.paragraph),
      (art8CommunityCorrectionCommittee.reading.source.provision.article.base,
        art8CommunityCorrectionCommittee.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1"), (8, "2"), (8, "2"), (8, "3")] := rfl

end CnLaw.Semantics.CommunityCorrections.Administration
