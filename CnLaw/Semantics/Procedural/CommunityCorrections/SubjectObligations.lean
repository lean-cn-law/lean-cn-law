import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十三条：社区矫正对象的义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十三条：

社区矫正对象在社区矫正期间应当遵守法律、行政法规，履行判决、裁定、暂予监外执行决定等法律文书确定的义务，遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定，服从社区矫正机构的管理。

本模块核验第23条：遵守法律、行政法规 ∧ 履行判决、裁定、暂予监外执行决定等法律文书确定的义务 ∧ 遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定 ∧ 服从社区矫正机构的管理 → 第23条义务要求成立。
“法律、行政法规”“判决、裁定、暂予监外执行决定等法律文书确定的义务”“报告、会客、外出、迁居、保外就医等监督管理规定”“社区矫正机构的管理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.SubjectObligations

open CnLaw CnLaw.Organization

@[legal_model] structure SubjectObligationsFacts where
  /-- 遵守法律、行政法规。 -/
  abidesByLawsAndAdministrativeRegulations : FactStatus
  /-- 履行判决、裁定、暂予监外执行决定等法律文书确定的义务。 -/
  performsLegalDocumentObligations : FactStatus
  /-- 遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定。 -/
  observesSupervisionManagementRules : FactStatus
  /-- 服从社区矫正机构的管理。 -/
  obeysCommunityCorrectionInstitutionManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23SubjectObligations :
    LegalModel (SubjectObligationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 23 "1"
       "社区矫正对象在社区矫正期间应当遵守法律、行政法规，履行判决、裁定、暂予监外执行决定等法律文书确定的义务，遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定，服从社区矫正机构的管理。"
     methods := [.literal]
     conclusion := "遵守法律、行政法规 ∧ 履行判决、裁定、暂予监外执行决定等法律文书确定的义务 ∧ 遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定 ∧ 服从社区矫正机构的管理 → 第23条义务要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第23条四类义务的组合：“法律、行政法规”“法律文书确定的义务”“监督管理规定”“社区矫正机构的管理”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否遵守法律、行政法规，是否履行判决、裁定、暂予监外执行决定等法律文书确定的义务，是否遵守国务院司法行政部门关于报告、会客、外出、迁居、保外就医等监督管理规定，是否服从社区矫正机构的管理。"] },
   fun f =>
     ((f.abidesByLawsAndAdministrativeRegulations.and
        f.performsLegalDocumentObligations).and
       f.observesSupervisionManagementRules).and
     f.obeysCommunityCorrectionInstitutionManagement⟩

theorem art23_subject_obligations_iff (f : SubjectObligationsFacts) :
    art23SubjectObligations.expected f = .established ↔
      (f.abidesByLawsAndAdministrativeRegulations = .established ∧
        f.performsLegalDocumentObligations = .established ∧
        f.observesSupervisionManagementRules = .established ∧
        f.obeysCommunityCorrectionInstitutionManagement = .established) := by
  unfold art23SubjectObligations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_subject_obligations_negated_iff (f : SubjectObligationsFacts) :
    art23SubjectObligations.expected f = .negated ↔
      (f.abidesByLawsAndAdministrativeRegulations = .negated ∨
        f.performsLegalDocumentObligations = .negated ∨
        f.observesSupervisionManagementRules = .negated ∨
        f.obeysCommunityCorrectionInstitutionManagement = .negated) := by
  unfold art23SubjectObligations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_subject_obligations_edges :
    art23SubjectObligations.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art23SubjectObligations.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art23SubjectObligations.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art23SubjectObligations.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art23SubjectObligations.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art23SubjectObligations.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23SubjectObligations.reading.source.provision.article.base,
        art23SubjectObligations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.SubjectObligations
