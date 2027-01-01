import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第二十一条：专利行政部门服务标准与保密责任

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第二十一条分三款：

第一款：国务院专利行政部门应当按照客观、公正、准确、及时的要求，依法处理有关专利的申请和请求。

第二款：国务院专利行政部门应当加强专利信息公共服务体系建设，完整、准确、及时发布专利信息，提供专利基础数据，定期出版专利公报，促进专利信息传播与利用。

第三款：在专利申请公布或者公告前，国务院专利行政部门的工作人员及有关人员对其内容负有保密责任。

本模块按三款分别建模：第1款四项要求与依法处理五项合取；第2款五项任务合取；第3款公开前保密责任条件规范。
本模块不认定立法缺陷；各项要求履行及保密责任范围，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 客观要求。 -/
  objectiveRequirementMet : FactStatus
  /-- 公正要求。 -/
  fairRequirementMet : FactStatus
  /-- 准确要求。 -/
  accurateRequirementMet : FactStatus
  /-- 及时要求。 -/
  timelyRequirementMet : FactStatus
  /-- 依法处理有关专利的申请和请求。 -/
  handlesPatentApplicationsAndRequestsAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 21 "1"
       "国务院专利行政部门应当按照客观、公正、准确、及时的要求，依法处理有关专利的申请和请求。"
     methods := [.literal]
     conclusion := "客观 ∧ 公正 ∧ 准确 ∧ 及时 ∧ 依法处理 五项全部成立 → 第21条第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第21条第1款四项要求及依法处理：客观、公正、准确、及时的判断及处理行为由外部事实或有权解释核定；国务院专利行政部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否符合客观要求", "是否符合公正要求", "是否符合准确要求", "是否符合及时要求", "是否依法处理有关专利的申请和请求"] },
   fun f =>
     (((f.objectiveRequirementMet.and
        f.fairRequirementMet).and
        (f.accurateRequirementMet.and
          f.timelyRequirementMet)).and
        f.handlesPatentApplicationsAndRequestsAccordingToLaw)⟩

theorem art21_paragraph1_iff (f : Paragraph1Facts) :
    art21Paragraph1.expected f = .established ↔
      (f.objectiveRequirementMet = .established ∧
        f.fairRequirementMet = .established ∧
        f.accurateRequirementMet = .established ∧
        f.timelyRequirementMet = .established ∧
        f.handlesPatentApplicationsAndRequestsAccordingToLaw = .established) := by
  unfold art21Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_paragraph1_negated_iff (f : Paragraph1Facts) :
    art21Paragraph1.expected f = .negated ↔
      (f.objectiveRequirementMet = .negated ∨
        f.fairRequirementMet = .negated ∨
        f.accurateRequirementMet = .negated ∨
        f.timelyRequirementMet = .negated ∨
        f.handlesPatentApplicationsAndRequestsAccordingToLaw = .negated) := by
  unfold art21Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_paragraph1_edges :
    art21Paragraph1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art21Paragraph1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art21Paragraph1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art21Paragraph1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art21Paragraph1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art21Paragraph1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art21Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 加强专利信息公共服务体系建设。 -/
  strengthensPatentInformationPublicServiceSystem : FactStatus
  /-- 完整、准确、及时发布专利信息。 -/
  publishesPatentInformationCompletelyAccuratelyAndTimely : FactStatus
  /-- 提供专利基础数据。 -/
  providesPatentBasicData : FactStatus
  /-- 定期出版专利公报。 -/
  regularlyPublishesPatentGazette : FactStatus
  /-- 促进专利信息传播与利用。 -/
  promotesDisseminationAndUtilizationOfPatentInformation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 21 "2"
       "国务院专利行政部门应当加强专利信息公共服务体系建设，完整、准确、及时发布专利信息，提供专利基础数据，定期出版专利公报，促进专利信息传播与利用。"
     methods := [.literal]
     conclusion := "第21条第2款五项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第21条第2款五项任务：公共服务体系、信息发布、基础数据、专利公报及传播利用的认定由外部事实或有权解释核定；国务院专利行政部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否加强专利信息公共服务体系建设", "是否完整、准确、及时发布专利信息", "是否提供专利基础数据", "是否定期出版专利公报", "是否促进专利信息传播与利用"] },
   fun f =>
     ((f.strengthensPatentInformationPublicServiceSystem.and
        f.publishesPatentInformationCompletelyAccuratelyAndTimely).and
        (f.providesPatentBasicData.and
          f.regularlyPublishesPatentGazette)).and
        f.promotesDisseminationAndUtilizationOfPatentInformation⟩

theorem art21_paragraph2_iff (f : Paragraph2Facts) :
    art21Paragraph2.expected f = .established ↔
      (f.strengthensPatentInformationPublicServiceSystem = .established ∧
        f.publishesPatentInformationCompletelyAccuratelyAndTimely = .established ∧
        f.providesPatentBasicData = .established ∧
        f.regularlyPublishesPatentGazette = .established ∧
        f.promotesDisseminationAndUtilizationOfPatentInformation = .established) := by
  unfold art21Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_paragraph2_negated_iff (f : Paragraph2Facts) :
    art21Paragraph2.expected f = .negated ↔
      (f.strengthensPatentInformationPublicServiceSystem = .negated ∨
        f.publishesPatentInformationCompletelyAccuratelyAndTimely = .negated ∨
        f.providesPatentBasicData = .negated ∨
        f.regularlyPublishesPatentGazette = .negated ∨
        f.promotesDisseminationAndUtilizationOfPatentInformation = .negated) := by
  unfold art21Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_paragraph2_edges :
    art21Paragraph2.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art21Paragraph2.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art21Paragraph2.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art21Paragraph2.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art21Paragraph2.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art21Paragraph2.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art21Paragraph2.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 在专利申请公布或者公告前。 -/
  beforePatentApplicationPublicationOrAnnouncement : FactStatus
  /-- 国务院专利行政部门工作人员及有关人员对申请内容负有保密责任。 -/
  staffAndRelevantPersonsHaveConfidentialityResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 21 "3"
       "在专利申请公布或者公告前，国务院专利行政部门的工作人员及有关人员对其内容负有保密责任。"
     methods := [.literal]
     conclusion := "在申请公布或者公告前，工作人员及有关人员须对内容负保密责任；公布或公告后视为未触发。"
     scopeNote := "只核第21条第3款公布或公告前保密责任：公布、公告、工作人员及有关人员范围及保密内容认定由外部事实或有权解释核定；公布或公告后不触发本款责任。"
     externalFacts := ["是否在专利申请公布或者公告前", "国务院专利行政部门的工作人员及有关人员是否对内容负有保密责任"] },
   fun f =>
     f.beforePatentApplicationPublicationOrAnnouncement.not.or
       f.staffAndRelevantPersonsHaveConfidentialityResponsibility⟩

theorem art21_paragraph3_iff (f : Paragraph3Facts) :
    art21Paragraph3.expected f = .established ↔
      (f.beforePatentApplicationPublicationOrAnnouncement = .negated ∨
        f.staffAndRelevantPersonsHaveConfidentialityResponsibility = .established) := by
  unfold art21Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art21_paragraph3_negated_iff (f : Paragraph3Facts) :
    art21Paragraph3.expected f = .negated ↔
      (f.beforePatentApplicationPublicationOrAnnouncement = .established ∧
        f.staffAndRelevantPersonsHaveConfidentialityResponsibility = .negated) := by
  unfold art21Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art21_paragraph3_edges :
    art21Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art21Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art21Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art21Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art21Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art21Paragraph3.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21Paragraph1.reading.source.provision.article.base,
        art21Paragraph1.reading.source.provision.paragraph),
     (art21Paragraph2.reading.source.provision.article.base,
        art21Paragraph2.reading.source.provision.paragraph),
     (art21Paragraph3.reading.source.provision.article.base,
        art21Paragraph3.reading.source.provision.paragraph)] =
      [(21, "1"), (21, "2"), (21, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards
