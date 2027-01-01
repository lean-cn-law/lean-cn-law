import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国学位法》第三十六条、第三十八条、第四十二条至第四十五条：信息化、证书无效、军队学位、名誉博士、境外学位与施行

现行《中华人民共和国学位法》（`cn_04_079`，2024-04-26 通过，2025-01-01 施行）本批次覆盖：
- 第三十六条：国务院教育行政部门加强信息化建设、完善学位信息管理系统、依法向社会提供信息服务；
- 第三十八条：违法授予学位、颁发证书的，教育行政部门宣布证书无效并依教育法处理；
- 第四十二条：军队设立学位委员会并依本法管理军队院校和科研机构学位工作；
- 第四十三条：名誉博士授予条件、经学位评定委员会审议并报国务院学位委员会批准、授予撤销具体办法（三款）；
- 第四十四条：境外个人申请学位、境外授予学位、境外教育机构境内授予学位及境外学位证书承认（四款）；
- 第四十五条：本法自2025年1月1日起施行，《中华人民共和国学位条例》同时废止（两款模型：精确 Ymd 施行与同时废止条件规范）。

本模块不认定立法缺陷；信息化、证书无效、军队学位管理、名誉博士及境外学位承认的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Degree.TailProvisions

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art36Facts where
  strengthensInformationizationConstruction : FactStatus
  improvesDegreeInformationManagementSystem : FactStatus
  providesInformationServicesToSocietyAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36 :
    LegalModel (Art36Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 36 "1"
       "国务院教育行政部门应当加强信息化建设，完善学位信息管理系统，依法向社会提供信息服务。"
     methods := [.literal]
     conclusion := "第36条三项任务全部成立的，第36条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第36条国务院教育行政部门信息化、学位信息管理系统及信息服务：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强信息化建设", "是否完善学位信息管理系统", "是否依法向社会提供信息服务"] },
   fun f =>
     (f.strengthensInformationizationConstruction.and
        f.improvesDegreeInformationManagementSystem).and
        f.providesInformationServicesToSocietyAccordingToLaw⟩

theorem art36_iff (f : Art36Facts) :
    art36.expected f = .established ↔
      (f.strengthensInformationizationConstruction = .established ∧
        f.improvesDegreeInformationManagementSystem = .established ∧
        f.providesInformationServicesToSocietyAccordingToLaw = .established) := by
  unfold art36
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art36_negated_iff (f : Art36Facts) :
    art36.expected f = .negated ↔
      (f.strengthensInformationizationConstruction = .negated ∨
        f.improvesDegreeInformationManagementSystem = .negated ∨
        f.providesInformationServicesToSocietyAccordingToLaw = .negated) := by
  unfold art36
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art36_edges :
    art36.expected ⟨.established, .established, .established⟩ = .established ∧
    art36.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art36.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art36.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art36.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art38Facts where
  violatesThisLawInGrantingDegreeOrIssuingDegreeCertificate : FactStatus
  announcesCertificateInvalid : FactStatus
  handlesAccordingToEducationLawRelevantProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38 :
    LegalModel (Art38Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 38 "1"
       "违反本法规定授予学位、颁发学位证书的，由教育行政部门宣布证书无效，并依照《中华人民共和国教育法》的有关规定处理。"
     methods := [.literal]
     conclusion := "违反本法授予学位或颁发证书的，须宣布证书无效 ∧ 依教育法有关规定处理；违法行为不成立视为未触发。"
     scopeNote := "只核第38条违法授予学位/颁发证书的后果：教育行政部门宣布无效并依教育法处理，具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反本法规定授予学位或颁发学位证书", "是否宣布证书无效", "是否依照《中华人民共和国教育法》有关规定处理"] },
   fun f =>
     f.violatesThisLawInGrantingDegreeOrIssuingDegreeCertificate.not.or
       (f.announcesCertificateInvalid.and
         f.handlesAccordingToEducationLawRelevantProvisions)⟩

theorem art38_iff (f : Art38Facts) :
    art38.expected f = .established ↔
      (f.violatesThisLawInGrantingDegreeOrIssuingDegreeCertificate = .negated ∨
        (f.announcesCertificateInvalid = .established ∧
          f.handlesAccordingToEducationLawRelevantProvisions = .established)) := by
  unfold art38
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art38_negated_iff (f : Art38Facts) :
    art38.expected f = .negated ↔
      (f.violatesThisLawInGrantingDegreeOrIssuingDegreeCertificate = .established ∧
        (f.announcesCertificateInvalid = .negated ∨
          f.handlesAccordingToEducationLawRelevantProvisions = .negated)) := by
  unfold art38
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art38_edges :
    art38.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art38.expected ⟨.established, .established, .established⟩ = .established ∧
    art38.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art38.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art38.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art38.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art42Facts where
  militaryEstablishesDegreeCommittee : FactStatus
  militaryDegreeCommitteeManagesDegreeWorkOfMilitaryInstitutionsAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42 :
    LegalModel (Art42Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 42 "1"
       "军队设立学位委员会。军队学位委员会依据本法负责管理军队院校和科学研究机构的学位工作。"
     methods := [.literal]
     conclusion := "军队设立学位委员会 ∧ 军队学位委员会依据本法管理军队院校和科研机构学位工作 → 第42条要求成立。"
     scopeNote := "只核第42条军队学位委员会设立与管理职责：军队院校及科研机构范围由外部事实或有权解释核定。"
     externalFacts := ["军队是否设立学位委员会", "军队学位委员会是否依据本法负责管理军队院校和科学研究机构的学位工作"] },
   fun f =>
     f.militaryEstablishesDegreeCommittee.and
       f.militaryDegreeCommitteeManagesDegreeWorkOfMilitaryInstitutionsAccordingToThisLaw⟩

theorem art42_iff (f : Art42Facts) :
    art42.expected f = .established ↔
      (f.militaryEstablishesDegreeCommittee = .established ∧
        f.militaryDegreeCommitteeManagesDegreeWorkOfMilitaryInstitutionsAccordingToThisLaw = .established) := by
  unfold art42
  simp only [FactStatus.and_eq_established_iff]

theorem art42_negated_iff (f : Art42Facts) :
    art42.expected f = .negated ↔
      (f.militaryEstablishesDegreeCommittee = .negated ∨
        f.militaryDegreeCommitteeManagesDegreeWorkOfMilitaryInstitutionsAccordingToThisLaw = .negated) := by
  unfold art42
  simp only [FactStatus.and_eq_negated_iff]

theorem art42_edges :
    art42.expected ⟨.established, .established⟩ = .established ∧
    art42.expected ⟨.negated, .established⟩ = .negated ∧
    art42.expected ⟨.established, .negated⟩ = .negated ∧
    art42.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art43Paragraph1Facts where
  outstandingContributionsInAcademicOrProfessionalFieldOrScientificEducationAndCulturalExchange : FactStatus
  majorContributionsToWorldPeaceAndHumanDevelopment : FactStatus
  mayAwardHonoraryDoctoralDegree : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43Paragraph1 :
    LegalModel (Art43Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 43 "1"
       "对在学术或者专门领域、在推进科学教育和文化交流合作方面做出突出贡献，或者对世界和平与人类发展有重大贡献的个人，可以授予名誉博士学位。"
     methods := [.literal]
     conclusion := "在学术/专门领域或科学教育文化交流做出突出贡献，或者对世界和平与人类发展有重大贡献的个人，可以授予名誉博士学位；任一情形均不成立视为未触发。"
     scopeNote := "只核第43条第1款名誉博士授予对象与条件：“可以”为授权性规范；突出贡献、重大贡献及个人认定由外部事实或有权解释核定。"
     externalFacts := ["是否在学术或专门领域、推进科学教育和文化交流合作方面做出突出贡献", "是否对世界和平与人类发展有重大贡献", "是否可以授予名誉博士学位"] },
   fun f =>
     (f.outstandingContributionsInAcademicOrProfessionalFieldOrScientificEducationAndCulturalExchange.or
        f.majorContributionsToWorldPeaceAndHumanDevelopment).not.or
        f.mayAwardHonoraryDoctoralDegree⟩

theorem art43_paragraph1_iff (f : Art43Paragraph1Facts) :
    art43Paragraph1.expected f = .established ↔
      ((f.outstandingContributionsInAcademicOrProfessionalFieldOrScientificEducationAndCulturalExchange = .negated ∧
          f.majorContributionsToWorldPeaceAndHumanDevelopment = .negated) ∨
        f.mayAwardHonoraryDoctoralDegree = .established) := by
  unfold art43Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art43_paragraph1_negated_iff (f : Art43Paragraph1Facts) :
    art43Paragraph1.expected f = .negated ↔
      ((f.outstandingContributionsInAcademicOrProfessionalFieldOrScientificEducationAndCulturalExchange = .established ∨
          f.majorContributionsToWorldPeaceAndHumanDevelopment = .established) ∧
        f.mayAwardHonoraryDoctoralDegree = .negated) := by
  unfold art43Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art43_paragraph1_edges :
    art43Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art43Paragraph1.expected ⟨.established, .negated, .established⟩ = .established ∧
    art43Paragraph1.expected ⟨.negated, .established, .established⟩ = .established ∧
    art43Paragraph1.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art43Paragraph1.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art43Paragraph1.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art43Paragraph2Facts where
  degreeGrantingUnitHasDoctoralDegreeConferralQualification : FactStatus
  degreeEvaluationCommitteeApproves : FactStatus
  stateCouncilDegreeCommitteeApprovesAfterReporting : FactStatus
  mayAwardHonoraryDoctorateToQualifiedIndividuals : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43Paragraph2 :
    LegalModel (Art43Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 43 "2"
       "取得博士学位授予资格的学位授予单位，经学位评定委员会审议通过，报国务院学位委员会批准后，可以向符合前款规定条件的个人授予名誉博士学位。"
     methods := [.literal]
     conclusion := "具有博士学位授予资格的单位，经学位评定委员会审议通过并报国务院学位委员会批准后，可向符合条件个人授予名誉博士学位；任一前提不成立视为未触发。"
     scopeNote := "只核第43条第2款名誉博士授予程序与主体资格：博士学位授予资格、学位评定委员会审议、报国务院学位委员会批准及前款条件由外部事实或有权解释核定。"
     externalFacts := ["是否取得博士学位授予资格", "是否经学位评定委员会审议通过", "是否报国务院学位委员会批准", "是否向符合条件个人授予名誉博士学位"] },
   fun f =>
     ((f.degreeGrantingUnitHasDoctoralDegreeConferralQualification.and
        f.degreeEvaluationCommitteeApproves).and
        f.stateCouncilDegreeCommitteeApprovesAfterReporting).not.or
        f.mayAwardHonoraryDoctorateToQualifiedIndividuals⟩

theorem art43_paragraph2_iff (f : Art43Paragraph2Facts) :
    art43Paragraph2.expected f = .established ↔
      (f.degreeGrantingUnitHasDoctoralDegreeConferralQualification = .negated ∨
        f.degreeEvaluationCommitteeApproves = .negated ∨
        f.stateCouncilDegreeCommitteeApprovesAfterReporting = .negated ∨
        f.mayAwardHonoraryDoctorateToQualifiedIndividuals = .established) := by
  unfold art43Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art43_paragraph2_negated_iff (f : Art43Paragraph2Facts) :
    art43Paragraph2.expected f = .negated ↔
      (f.degreeGrantingUnitHasDoctoralDegreeConferralQualification = .established ∧
        f.degreeEvaluationCommitteeApproves = .established ∧
        f.stateCouncilDegreeCommitteeApprovesAfterReporting = .established ∧
        f.mayAwardHonoraryDoctorateToQualifiedIndividuals = .negated) := by
  unfold art43Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art43_paragraph2_edges :
    art43Paragraph2.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art43Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art43Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art43Paragraph2.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art43Paragraph2.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art43Paragraph2.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art43Paragraph2.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art43Paragraph3Facts where
  stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForAwardingHonoraryDoctorates : FactStatus
  stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForRevokingHonoraryDoctorates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43Paragraph3 :
    LegalModel (Art43Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 43 "3"
       "名誉博士学位授予、撤销的具体办法由国务院学位委员会制定。"
     methods := [.literal]
     conclusion := "国务院学位委员会制定名誉博士授予具体办法 ∧ 制定撤销具体办法 → 第43条第3款要求成立。"
     scopeNote := "只核第43条第3款名誉博士授予、撤销具体办法由国务院学位委员会制定：具体办法内容由外部事实或有权解释核定。"
     externalFacts := ["名誉博士授予具体办法是否由国务院学位委员会制定", "名誉博士撤销具体办法是否由国务院学位委员会制定"] },
   fun f =>
     f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForAwardingHonoraryDoctorates.and
       f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForRevokingHonoraryDoctorates⟩

theorem art43_paragraph3_iff (f : Art43Paragraph3Facts) :
    art43Paragraph3.expected f = .established ↔
      (f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForAwardingHonoraryDoctorates = .established ∧
        f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForRevokingHonoraryDoctorates = .established) := by
  unfold art43Paragraph3
  simp only [FactStatus.and_eq_established_iff]

theorem art43_paragraph3_negated_iff (f : Art43Paragraph3Facts) :
    art43Paragraph3.expected f = .negated ↔
      (f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForAwardingHonoraryDoctorates = .negated ∨
        f.stateCouncilDegreeCommitteeFormulatesSpecificMeasuresForRevokingHonoraryDoctorates = .negated) := by
  unfold art43Paragraph3
  simp only [FactStatus.and_eq_negated_iff]

theorem art43_paragraph3_edges :
    art43Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art43Paragraph3.expected ⟨.negated, .established⟩ = .negated ∧
    art43Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art43Paragraph3.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art44Paragraph1Facts where
  overseasIndividualAppliesForDegree : FactStatus
  meetsAcademicRequirementsAcademicLevelOrProfessionalLevelAndProcedures : FactStatus
  degreeGrantingUnitGrantsCorrespondingDegreeAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44Paragraph1 :
    LegalModel (Art44Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 44 "1"
       "学位授予单位对申请学位的境外个人，依照本法规定的学业要求、学术水平或者专业水平等条件和相关程序授予相应学位。"
     methods := [.literal]
     conclusion := "境外个人申请学位且满足本法学业/学术/专业水平等条件及相关程序的，学位授予单位应授予相应学位；任一前提不成立视为未触发。"
     scopeNote := "只核第44条第1款境外个人申请学位：境外个人、学业学术专业水平条件及相关程序认定由外部事实或有权解释核定。"
     externalFacts := ["境外个人是否申请学位", "是否满足本法规定的学业要求、学术水平或者专业水平等条件和相关程序", "学位授予单位是否授予相应学位"] },
   fun f =>
     (f.overseasIndividualAppliesForDegree.and
        f.meetsAcademicRequirementsAcademicLevelOrProfessionalLevelAndProcedures).not.or
        f.degreeGrantingUnitGrantsCorrespondingDegreeAccordingToThisLaw⟩

theorem art44_paragraph1_iff (f : Art44Paragraph1Facts) :
    art44Paragraph1.expected f = .established ↔
      (f.overseasIndividualAppliesForDegree = .negated ∨
        f.meetsAcademicRequirementsAcademicLevelOrProfessionalLevelAndProcedures = .negated ∨
        f.degreeGrantingUnitGrantsCorrespondingDegreeAccordingToThisLaw = .established) := by
  unfold art44Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art44_paragraph1_negated_iff (f : Art44Paragraph1Facts) :
    art44Paragraph1.expected f = .negated ↔
      (f.overseasIndividualAppliesForDegree = .established ∧
        f.meetsAcademicRequirementsAcademicLevelOrProfessionalLevelAndProcedures = .established ∧
        f.degreeGrantingUnitGrantsCorrespondingDegreeAccordingToThisLaw = .negated) := by
  unfold art44Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art44_paragraph1_edges :
    art44Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art44Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art44Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art44Paragraph1.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art44Paragraph1.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art44Paragraph1.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art44Paragraph2Facts where
  degreeGrantingUnitGrantsDegreeOutsideChina : FactStatus
  thisLawApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44Paragraph2 :
    LegalModel (Art44Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 44 "2"
       "学位授予单位在境外授予学位的，适用本法有关规定。"
     methods := [.literal]
     conclusion := "学位授予单位在境外授予学位的，适用本法有关规定；不在境外授予视为未触发。"
     scopeNote := "只核第44条第2款境外授予学位适用本法：具体认定由外部事实或有权解释核定。"
     externalFacts := ["学位授予单位是否在境外授予学位", "是否适用本法有关规定"] },
   fun f =>
     f.degreeGrantingUnitGrantsDegreeOutsideChina.not.or
       f.thisLawApplies⟩

theorem art44_paragraph2_iff (f : Art44Paragraph2Facts) :
    art44Paragraph2.expected f = .established ↔
      (f.degreeGrantingUnitGrantsDegreeOutsideChina = .negated ∨ f.thisLawApplies = .established) := by
  unfold art44Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art44_paragraph2_negated_iff (f : Art44Paragraph2Facts) :
    art44Paragraph2.expected f = .negated ↔
      (f.degreeGrantingUnitGrantsDegreeOutsideChina = .established ∧ f.thisLawApplies = .negated) := by
  unfold art44Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art44_paragraph2_edges :
    art44Paragraph2.expected ⟨.negated, .negated⟩ = .established ∧
    art44Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art44Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art44Paragraph2.expected ⟨.undetermined, .established⟩ = .established ∧
    art44Paragraph2.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art44Paragraph3Facts where
  overseasEducationInstitutionGrantsDegreeWithinChina : FactStatus
  compliesWithChineseLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44Paragraph3 :
    LegalModel (Art44Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 44 "3"
       "境外教育机构在境内授予学位的，应当遵守中国有关法律法规的规定。"
     methods := [.literal]
     conclusion := "境外教育机构在境内授予学位的，应当遵守中国有关法律法规；不在境内授予视为未触发。"
     scopeNote := "只核第44条第3款境外教育机构境内授予学位遵守中国法律法规：具体认定由外部事实或有权解释核定。"
     externalFacts := ["境外教育机构是否在境内授予学位", "是否遵守中国有关法律法规的规定"] },
   fun f =>
     f.overseasEducationInstitutionGrantsDegreeWithinChina.not.or
       f.compliesWithChineseLawsAndRegulations⟩

theorem art44_paragraph3_iff (f : Art44Paragraph3Facts) :
    art44Paragraph3.expected f = .established ↔
      (f.overseasEducationInstitutionGrantsDegreeWithinChina = .negated ∨
        f.compliesWithChineseLawsAndRegulations = .established) := by
  unfold art44Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art44_paragraph3_negated_iff (f : Art44Paragraph3Facts) :
    art44Paragraph3.expected f = .negated ↔
      (f.overseasEducationInstitutionGrantsDegreeWithinChina = .established ∧
        f.compliesWithChineseLawsAndRegulations = .negated) := by
  unfold art44Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art44_paragraph3_edges :
    art44Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art44Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art44Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art44Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art44Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art44Paragraph4Facts where
  recognitionAppliesToDegreeCertificatesIssuedByOverseasEducationInstitutions : FactStatus
  handledStrictlyAccordingToRelevantStateProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44Paragraph4 :
    LegalModel (Art44Paragraph4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 44 "4"
       "对境外教育机构颁发的学位证书的承认，应当严格按照国家有关规定办理。"
     methods := [.literal]
     conclusion := "境外教育机构颁发的学位证书承认 ∧ 严格按照国家有关规定办理 → 第44条第4款要求成立。"
     scopeNote := "只核第44条第4款境外学位证书承认：境外教育机构范围、承认程序及国家有关规定由外部事实或有权解释核定。"
     externalFacts := ["是否承认境外教育机构颁发的学位证书", "是否严格按照国家有关规定办理"] },
   fun f =>
     f.recognitionAppliesToDegreeCertificatesIssuedByOverseasEducationInstitutions.and
       f.handledStrictlyAccordingToRelevantStateProvisions⟩

theorem art44_paragraph4_iff (f : Art44Paragraph4Facts) :
    art44Paragraph4.expected f = .established ↔
      (f.recognitionAppliesToDegreeCertificatesIssuedByOverseasEducationInstitutions = .established ∧
        f.handledStrictlyAccordingToRelevantStateProvisions = .established) := by
  unfold art44Paragraph4
  simp only [FactStatus.and_eq_established_iff]

theorem art44_paragraph4_negated_iff (f : Art44Paragraph4Facts) :
    art44Paragraph4.expected f = .negated ↔
      (f.recognitionAppliesToDegreeCertificatesIssuedByOverseasEducationInstitutions = .negated ∨
        f.handledStrictlyAccordingToRelevantStateProvisions = .negated) := by
  unfold art44Paragraph4
  simp only [FactStatus.and_eq_negated_iff]

theorem art44_paragraph4_edges :
    art44Paragraph4.expected ⟨.established, .established⟩ = .established ∧
    art44Paragraph4.expected ⟨.negated, .established⟩ = .negated ∧
    art44Paragraph4.expected ⟨.established, .negated⟩ = .negated ∧
    art44Paragraph4.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art45CommencementFacts where
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art45Commencement :
    LegalModel (Art45CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 45 "1"
       "本法自2025年1月1日起施行。《中华人民共和国学位条例》同时废止。"
     methods := [.literal]
     conclusion := "合法公历日期达到2025-01-01（含当日）的，第45条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第45条施行日期界限：公历日期合法性、施行起点及个案适用由外部事实或有权解释核定；《学位条例》同时废止另由独立模型核验。"
     externalFacts := ["待核验公历日期是否合法且是否达到2025-01-01"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 2025, month := 1, day := 1 } : Ymd).le f.effectiveDate)⟩

theorem art45_commencement_iff (f : Art45CommencementFacts) :
    art45Commencement.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2025, month := 1, day := 1 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art45Commencement
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art45_commencement_negated_iff (f : Art45CommencementFacts) :
    art45Commencement.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2025, month := 1, day := 1 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art45Commencement
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art45_commencement_edges :
    art45Commencement.expected ⟨{ year := 2024, month := 12, day := 31 }⟩ = .negated ∧
    art45Commencement.expected ⟨{ year := 2025, month := 1, day := 1 }⟩ = .established ∧
    art45Commencement.expected ⟨{ year := 2025, month := 1, day := 2 }⟩ = .established ∧
    art45Commencement.expected ⟨{ year := 2024, month := 4, day := 26 }⟩ = .negated ∧
    art45Commencement.expected ⟨{ year := 2026, month := 1, day := 1 }⟩ = .established ∧
    art45Commencement.expected ⟨{ year := 2025, month := 13, day := 1 }⟩ = .undetermined ∧
    art45Commencement.expected ⟨{ year := 2025, month := 2, day := 29 }⟩ = .undetermined := by
  decide

@[legal_model] structure Art45RepealFacts where
  thisLawTakesEffect : FactStatus
  degreeRegulationsRepealedSimultaneously : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45Repeal :
    LegalModel (Art45RepealFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ 45 "1"
       "本法自2025年1月1日起施行。《中华人民共和国学位条例》同时废止。"
     methods := [.literal]
     conclusion := "本法施行时，《中华人民共和国学位条例》同时废止；本法尚未施行视为未触发。"
     scopeNote := "只核第45条本法施行时《学位条例》同时废止：施行事实及废止时点的认定由外部事实或有权解释核定。"
     externalFacts := ["本法是否施行", "《中华人民共和国学位条例》是否同时废止"] },
   fun f =>
     f.thisLawTakesEffect.not.or
       f.degreeRegulationsRepealedSimultaneously⟩

theorem art45_repeal_iff (f : Art45RepealFacts) :
    art45Repeal.expected f = .established ↔
      (f.thisLawTakesEffect = .negated ∨ f.degreeRegulationsRepealedSimultaneously = .established) := by
  unfold art45Repeal
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art45_repeal_negated_iff (f : Art45RepealFacts) :
    art45Repeal.expected f = .negated ↔
      (f.thisLawTakesEffect = .established ∧ f.degreeRegulationsRepealedSimultaneously = .negated) := by
  unfold art45Repeal
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art45_repeal_edges :
    art45Repeal.expected ⟨.negated, .negated⟩ = .established ∧
    art45Repeal.expected ⟨.established, .established⟩ = .established ∧
    art45Repeal.expected ⟨.established, .negated⟩ = .negated ∧
    art45Repeal.expected ⟨.undetermined, .established⟩ = .established ∧
    art45Repeal.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36.reading.source.provision.article.base, art36.reading.source.provision.paragraph),
     (art38.reading.source.provision.article.base, art38.reading.source.provision.paragraph),
     (art42.reading.source.provision.article.base, art42.reading.source.provision.paragraph),
     (art43Paragraph1.reading.source.provision.article.base, art43Paragraph1.reading.source.provision.paragraph),
     (art43Paragraph2.reading.source.provision.article.base, art43Paragraph2.reading.source.provision.paragraph),
     (art43Paragraph3.reading.source.provision.article.base, art43Paragraph3.reading.source.provision.paragraph),
     (art44Paragraph1.reading.source.provision.article.base, art44Paragraph1.reading.source.provision.paragraph),
     (art44Paragraph2.reading.source.provision.article.base, art44Paragraph2.reading.source.provision.paragraph),
     (art44Paragraph3.reading.source.provision.article.base, art44Paragraph3.reading.source.provision.paragraph),
     (art44Paragraph4.reading.source.provision.article.base, art44Paragraph4.reading.source.provision.paragraph),
     (art45Commencement.reading.source.provision.article.base, art45Commencement.reading.source.provision.paragraph),
     (art45Repeal.reading.source.provision.article.base, art45Repeal.reading.source.provision.paragraph)] =
      [(36, "1"), (38, "1"), (42, "1"), (43, "1"), (43, "2"), (43, "3"),
       (44, "1"), (44, "2"), (44, "3"), (44, "4"), (45, "1"), (45, "1")] := rfl

end CnLaw.Semantics.Administrative.Degree.TailProvisions
