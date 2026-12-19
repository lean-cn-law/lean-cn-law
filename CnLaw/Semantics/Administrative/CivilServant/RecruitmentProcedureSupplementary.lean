import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第27至33、111、112条 · 录用程序与附则参照管理

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第1至26、34至84、91、92、94、97至110条不
触碰；本专题接续其未覆盖的第27至33、111、112条。
第113条施行条款按仓库统一效力事件机制处理，本
专题不另写本地日期比较，待共享效力事件登记覆盖
cn_04_045 后绑定，故不在本专题范围内。第29、31条
第2款与第32条第1款引文为镜像分句拼接、各句均为
镜像子串。

本专题只核上述九条：第27条编制限额与职位空缺；
第28条招考公告与便利报考；第29条资格审查与材料
真实准确；第30条考试方式与内容设置；第31条考察
人选、复审考察体检与体检标准办法；第32条拟录用
公示、公示期不少于五个工作日与期满备案审批分流；
第33条特殊职位简化程序或者其他测评办法；第111条
领导成员定义与排除；第112条事业单位工作人员参照
管理。并列主体、对象与处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。公示期以工作日数
Nat 入参，恰五个工作日在内、四个工作日在外，
工作日历法认定为外部事实。结论字段依次为第一至
第四项义务、许可、禁止或者触发状态，未设该项者
记为否定；否定只表示本条该项未触发，不表示其他
条文无相应义务或者许可，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.RecruitmentProcedureSupplementary
open CnLaw CnLaw.Organization

/-- 录用程序与附则参照管理结论：第一至第四项义务、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure RecruitmentProcedureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article27 :
    LegalModel (FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 27, "1"⟩, "录用公务员，应当在规定的编制限额内，并有相应的职位空缺。"⟩
     methods := [.literal]
     conclusion := "录用公务员，应当在规定的编制限额内，并有相应的职位空缺。"
     scopeNote := "只核第27条录用编制与空缺前提：第一项为在规定的编制限额内与有相应的职位空缺的合取，第二项、第三项分别为两前提本身；任一前提否定则合取否定，未定只在可能影响合取时传播。"
     externalFacts := ["录用是否在规定的编制限额内", "是否有相应的职位空缺"] },
   fun withinEstablishmentLimit hasCorrespondingVacancy => ⟨(withinEstablishmentLimit.and hasCorrespondingVacancy), withinEstablishmentLimit, hasCorrespondingVacancy, .negated⟩⟩

theorem article27_established :
    article27.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article27.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article27.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article27_gates :
    (article27.expected .undetermined .undetermined).first = .undetermined ∧
    (article27.expected .negated .negated).first = .negated := by
  decide

theorem article27_characterization (withinEstablishmentLimit : FactStatus) (hasCorrespondingVacancy : FactStatus) :
    (article27.expected withinEstablishmentLimit hasCorrespondingVacancy).first = (withinEstablishmentLimit.and hasCorrespondingVacancy) :=
  rfl

@[legal_model] def article28Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 28, "1"⟩, "录用公务员，应当发布招考公告。招考公告应当载明招考的职位、名额、报考资格条件、报考需要提交的申请材料以及其他报考须知事项。"⟩
     methods := [.literal]
     conclusion := "录用公务员，应当发布招考公告。招考公告应当载明招考的职位、名额、报考资格条件、报考需要提交的申请材料以及其他报考须知事项。"
     scopeNote := "只核第28条第1款招考公告发布与载明事项：第一项为发布招考公告与五项载明事项的合取，第二项为五项载明事项的合取，第三项为发布招考公告本身；五项载明事项并列独立入参。"
     externalFacts := ["是否发布招考公告", "招考公告是否载明招考的职位", "招考公告是否载明招考的名额", "招考公告是否载明报考资格条件", "招考公告是否载明报考需要提交的申请材料", "招考公告是否载明其他报考须知事项"] },
   fun announcementPublished statesPosition statesQuota statesQualifications statesApplicationMaterials statesOtherNotices => ⟨(((((announcementPublished.and statesPosition).and statesQuota).and statesQualifications).and statesApplicationMaterials).and statesOtherNotices), ((((statesPosition.and statesQuota).and statesQualifications).and statesApplicationMaterials).and statesOtherNotices), announcementPublished, .negated⟩⟩

theorem article28Paragraph1_established :
    article28Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article28Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article28Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph1_gates :
    (article28Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article28Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article28Paragraph1_characterization (announcementPublished : FactStatus) (statesPosition : FactStatus) (statesQuota : FactStatus) (statesQualifications : FactStatus) (statesApplicationMaterials : FactStatus) (statesOtherNotices : FactStatus) :
    (article28Paragraph1.expected announcementPublished statesPosition statesQuota statesQualifications statesApplicationMaterials statesOtherNotices).first = (((((announcementPublished.and statesPosition).and statesQuota).and statesQualifications).and statesApplicationMaterials).and statesOtherNotices) :=
  rfl

@[legal_model] def article28Paragraph2 :
    LegalModel (FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 28, "2"⟩, "招录机关应当采取措施，便利公民报考。"⟩
     methods := [.literal]
     conclusion := "招录机关应当采取措施，便利公民报考。"
     scopeNote := "只核第28条第2款便利报考：第一项为招录机关采取措施与便利公民报考的合取，第二项、第三项分别为两项本身。"
     externalFacts := ["招录机关是否采取措施", "是否便利公民报考"] },
   fun measuresTaken facilitatesApplication => ⟨(measuresTaken.and facilitatesApplication), measuresTaken, facilitatesApplication, .negated⟩⟩

theorem article28Paragraph2_established :
    article28Paragraph2.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article28Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article28Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article28Paragraph2_gates :
    (article28Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article28Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article28Paragraph2_characterization (measuresTaken : FactStatus) (facilitatesApplication : FactStatus) :
    (article28Paragraph2.expected measuresTaken facilitatesApplication).first = (measuresTaken.and facilitatesApplication) :=
  rfl

@[legal_model] def article29 :
    LegalModel (FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 29, "1"⟩, "招录机关根据报考资格条件对报考申请进行审查。报考者提交的申请材料应当真实、准确。"⟩
     methods := [.literal]
     conclusion := "招录机关根据报考资格条件对报考申请进行审查。报考者提交的申请材料应当真实、准确。"
     scopeNote := "只核第29条资格审查与材料真实准确：第一项为根据报考资格条件审查申请、申请材料真实与准确的合取，第二项为根据报考资格条件进行审查，第三项为材料真实与准确的合取；引文为镜像两句拼接、各句均为镜像子串。"
     externalFacts := ["招录机关是否根据报考资格条件对报考申请进行审查", "报考者提交的申请材料是否真实", "报考者提交的申请材料是否准确"] },
   fun reviewByQualifications materialsTruthful materialsAccurate => ⟨((reviewByQualifications.and materialsTruthful).and materialsAccurate), reviewByQualifications, (materialsTruthful.and materialsAccurate), .negated⟩⟩

theorem article29_established :
    article29.expected .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article29.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article29.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article29_gates :
    (article29.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article29.expected .negated .negated .negated).first = .negated := by
  decide

theorem article29_characterization (reviewByQualifications : FactStatus) (materialsTruthful : FactStatus) (materialsAccurate : FactStatus) :
    (article29.expected reviewByQualifications materialsTruthful materialsAccurate).first = ((reviewByQualifications.and materialsTruthful).and materialsAccurate) :=
  rfl

@[legal_model] def article30 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 30, "1"⟩, "公务员录用考试采取笔试和面试等方式进行，考试内容根据公务员应当具备的基本能力和不同职位类别、不同层级机关分别设置。"⟩
     methods := [.literal]
     conclusion := "公务员录用考试采取笔试和面试等方式进行，考试内容根据公务员应当具备的基本能力和不同职位类别、不同层级机关分别设置。"
     scopeNote := "只核第30条录用考试方式与内容设置：第一项为笔试、面试与三项内容设置依据的合取，第二项为笔试与面试的合取，第三项为根据基本能力、不同职位类别、不同层级机关分别设置的合取；等方式为开放列举，不在本条结论内穷尽其他方式。"
     externalFacts := ["录用考试是否采取笔试", "录用考试是否采取面试", "考试内容是否根据公务员应当具备的基本能力设置", "考试内容是否根据不同职位类别分别设置", "考试内容是否根据不同层级机关分别设置"] },
   fun writtenExam interview contentByBasicAbility contentByPositionCategory contentByOrganLevel => ⟨((((writtenExam.and interview).and contentByBasicAbility).and contentByPositionCategory).and contentByOrganLevel), (writtenExam.and interview), ((contentByBasicAbility.and contentByPositionCategory).and contentByOrganLevel), .negated⟩⟩

theorem article30_established :
    article30.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article30.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article30.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article30_gates :
    (article30.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article30.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article30_characterization (writtenExam : FactStatus) (interview : FactStatus) (contentByBasicAbility : FactStatus) (contentByPositionCategory : FactStatus) (contentByOrganLevel : FactStatus) :
    (article30.expected writtenExam interview contentByBasicAbility contentByPositionCategory contentByOrganLevel).first = ((((writtenExam.and interview).and contentByBasicAbility).and contentByPositionCategory).and contentByOrganLevel) :=
  rfl

@[legal_model] def article31Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 31, "1"⟩, "招录机关根据考试成绩确定考察人选，并进行报考资格复审、考察和体检。"⟩
     methods := [.literal]
     conclusion := "招录机关根据考试成绩确定考察人选，并进行报考资格复审、考察和体检。"
     scopeNote := "只核第31条第1款考察人选确定与复审考察体检：第一项为根据考试成绩确定考察人选与报考资格复审、考察、体检的合取，第二项为根据考试成绩确定考察人选，第三项为复审、考察与体检的合取。"
     externalFacts := ["招录机关是否根据考试成绩确定考察人选", "是否进行报考资格复审", "是否进行考察", "是否进行体检"] },
   fun candidatesByExamScore qualificationRecheck investigationConducted physicalExaminationConducted => ⟨(((candidatesByExamScore.and qualificationRecheck).and investigationConducted).and physicalExaminationConducted), candidatesByExamScore, ((qualificationRecheck.and investigationConducted).and physicalExaminationConducted), .negated⟩⟩

theorem article31Paragraph1_established :
    article31Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article31Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article31Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article31Paragraph1_gates :
    (article31Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article31Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article31Paragraph1_characterization (candidatesByExamScore : FactStatus) (qualificationRecheck : FactStatus) (investigationConducted : FactStatus) (physicalExaminationConducted : FactStatus) :
    (article31Paragraph1.expected candidatesByExamScore qualificationRecheck investigationConducted physicalExaminationConducted).first = (((candidatesByExamScore.and qualificationRecheck).and investigationConducted).and physicalExaminationConducted) :=
  rfl

@[legal_model] def article31Paragraph2 :
    LegalModel (FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 31, "2"⟩, "体检的项目和标准根据职位要求确定。具体办法由中央公务员主管部门会同国务院卫生健康行政部门规定。"⟩
     methods := [.literal]
     conclusion := "体检的项目和标准根据职位要求确定。具体办法由中央公务员主管部门会同国务院卫生健康行政部门规定。"
     scopeNote := "只核第31条第2款体检项目标准与具体办法制定主体：第一项为体检项目和标准根据职位要求确定与具体办法由中央公务员主管部门会同国务院卫生健康行政部门规定的合取，第二项、第三项分别为两项本身；引文为镜像两句拼接、各句均为镜像子串。"
     externalFacts := ["体检的项目和标准是否根据职位要求确定", "具体办法是否由中央公务员主管部门会同国务院卫生健康行政部门规定"] },
   fun examByPositionRequirements measuresByCentralAndHealthAuthorities => ⟨(examByPositionRequirements.and measuresByCentralAndHealthAuthorities), examByPositionRequirements, measuresByCentralAndHealthAuthorities, .negated⟩⟩

theorem article31Paragraph2_established :
    article31Paragraph2.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article31Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article31Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article31Paragraph2_gates :
    (article31Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article31Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article31Paragraph2_characterization (examByPositionRequirements : FactStatus) (measuresByCentralAndHealthAuthorities : FactStatus) :
    (article31Paragraph2.expected examByPositionRequirements measuresByCentralAndHealthAuthorities).first = (examByPositionRequirements.and measuresByCentralAndHealthAuthorities) :=
  rfl

@[legal_model] def article32Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 32, "2"⟩, "公示期满，中央一级招录机关应当将拟录用人员名单报中央公务员主管部门备案；地方各级招录机关应当将拟录用人员名单报省级或者设区的市级公务员主管部门审批。"⟩
     methods := [.literal]
     conclusion := "公示期满，中央一级招录机关应当将拟录用人员名单报中央公务员主管部门备案；地方各级招录机关应当将拟录用人员名单报省级或者设区的市级公务员主管部门审批。"
     scopeNote := "只核第32条第2款公示期满后备案与审批分流：第一项为公示期满与中央一级报中央公务员主管部门备案、地方各级报省级或者设区的市级公务员主管部门审批两分支析取的合取，第二项为中央一级分支，第三项为地方各级分支；两类招录机关并列独立入参，不建模为同时必然发生。"
     externalFacts := ["公示期是否已满", "是否为中央一级招录机关", "是否为地方各级招录机关", "是否将拟录用人员名单报中央公务员主管部门备案", "是否将拟录用人员名单报省级或者设区的市级公务员主管部门审批"] },
   fun publicityPeriodExpired centralLevelRecruitingOrgan localRecruitingOrgan reportedToCentralForFiling reportedForProvincialOrCityApproval => ⟨(publicityPeriodExpired.and ((centralLevelRecruitingOrgan.and reportedToCentralForFiling).or (localRecruitingOrgan.and reportedForProvincialOrCityApproval))), (centralLevelRecruitingOrgan.and reportedToCentralForFiling), (localRecruitingOrgan.and reportedForProvincialOrCityApproval), .negated⟩⟩

theorem article32Paragraph2_established :
    article32Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article32Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article32Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article32Paragraph2_gates :
    (article32Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article32Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article32Paragraph2_characterization (publicityPeriodExpired : FactStatus) (centralLevelRecruitingOrgan : FactStatus) (localRecruitingOrgan : FactStatus) (reportedToCentralForFiling : FactStatus) (reportedForProvincialOrCityApproval : FactStatus) :
    (article32Paragraph2.expected publicityPeriodExpired centralLevelRecruitingOrgan localRecruitingOrgan reportedToCentralForFiling reportedForProvincialOrCityApproval).first = (publicityPeriodExpired.and ((centralLevelRecruitingOrgan.and reportedToCentralForFiling).or (localRecruitingOrgan.and reportedForProvincialOrCityApproval))) :=
  rfl

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 33, "1"⟩, "录用特殊职位的公务员，经省级以上公务员主管部门批准，可以简化程序或者采用其他测评办法。"⟩
     methods := [.literal]
     conclusion := "录用特殊职位的公务员，经省级以上公务员主管部门批准，可以简化程序或者采用其他测评办法。"
     scopeNote := "只核第33条特殊职位简化程序或者其他测评办法的许可门控：第一项为特殊职位、经省级以上公务员主管部门批准与简化程序或者其他测评办法析取的合取，第二项为特殊职位与批准的合取，第三项为简化程序与其他测评办法的析取；可以系裁量许可，不建模为必然简化或者必然采用其他测评办法。"
     externalFacts := ["是否录用特殊职位的公务员", "是否经省级以上公务员主管部门批准", "是否简化程序", "是否采用其他测评办法"] },
   fun specialPosition approvedByProvincialOrAboveAuthority simplifiedProcedure otherAssessmentMethod => ⟨((specialPosition.and approvedByProvincialOrAboveAuthority).and (simplifiedProcedure.or otherAssessmentMethod)), (specialPosition.and approvedByProvincialOrAboveAuthority), (simplifiedProcedure.or otherAssessmentMethod), .negated⟩⟩

theorem article33_established :
    article33.expected .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article33.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article33.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article33_gates :
    (article33.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article33.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article33_characterization (specialPosition : FactStatus) (approvedByProvincialOrAboveAuthority : FactStatus) (simplifiedProcedure : FactStatus) (otherAssessmentMethod : FactStatus) :
    (article33.expected specialPosition approvedByProvincialOrAboveAuthority simplifiedProcedure otherAssessmentMethod).first = ((specialPosition.and approvedByProvincialOrAboveAuthority).and (simplifiedProcedure.or otherAssessmentMethod)) :=
  rfl

@[legal_model] def article111 :
    LegalModel (FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 111, "1"⟩, "本法所称领导成员，是指机关的领导人员，不包括机关内设机构担任领导职务的人员。"⟩
     methods := [.literal]
     conclusion := "本法所称领导成员，是指机关的领导人员，不包括机关内设机构担任领导职务的人员。"
     scopeNote := "只核第111条领导成员定义与排除：第一项为机关的领导人员与非机关内设机构担任领导职务人员的合取，第二项为机关的领导人员，第三项为非机关内设机构担任领导职务人员；内设机构领导职务确立时第一项否定，未定时保留未定、不塌陷为否定。"
     externalFacts := ["是否为机关的领导人员", "是否为机关内设机构担任领导职务的人员"] },
   fun agencyLeader internalInstitutionLeader => ⟨(agencyLeader.and internalInstitutionLeader.not), agencyLeader, internalInstitutionLeader.not, .negated⟩⟩

theorem article111_established :
    article111.expected .established .established = ⟨.negated, .established, .negated, .negated⟩ ∧
    article111.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article111.expected .negated .negated = ⟨.negated, .negated, .established, .negated⟩ := by
  decide

theorem article111_gates :
    (article111.expected .undetermined .undetermined).first = .undetermined ∧
    (article111.expected .negated .negated).first = .negated := by
  decide

theorem article111_characterization (agencyLeader : FactStatus) (internalInstitutionLeader : FactStatus) :
    (article111.expected agencyLeader internalInstitutionLeader).first = (agencyLeader.and internalInstitutionLeader.not) :=
  rfl

@[legal_model] def article112 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 112, "1"⟩, "法律、法规授权的具有公共事务管理职能的事业单位中除工勤人员以外的工作人员，经批准参照本法进行管理。"⟩
     methods := [.literal]
     conclusion := "法律、法规授权的具有公共事务管理职能的事业单位中除工勤人员以外的工作人员，经批准参照本法进行管理。"
     scopeNote := "只核第112条参照管理适用：第一项为法律或者法规授权、具有公共事务管理职能、事业单位工作人员、除工勤人员以外与经批准的合取，第二项为法律授权与法规授权的析取，第三项为经批准参照本法进行管理的前提合取；参照管理不建模为直接适用本法。"
     externalFacts := ["是否经法律授权", "是否经法规授权", "是否具有公共事务管理职能", "是否为事业单位工作人员", "是否为除工勤人员以外的工作人员", "是否经批准参照本法进行管理"] },
   fun authorisedByLaw authorisedByRegulation publicAffairsManagementFunction publicInstitutionStaff notManualWorker approvedForReferenceManagement => ⟨(((((authorisedByLaw.or authorisedByRegulation).and publicAffairsManagementFunction).and publicInstitutionStaff).and notManualWorker).and approvedForReferenceManagement), (authorisedByLaw.or authorisedByRegulation), ((((authorisedByLaw.or authorisedByRegulation).and publicAffairsManagementFunction).and publicInstitutionStaff).and notManualWorker), .negated⟩⟩

theorem article112_established :
    article112.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article112.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article112.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article112_gates :
    (article112.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article112.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article112_characterization (authorisedByLaw : FactStatus) (authorisedByRegulation : FactStatus) (publicAffairsManagementFunction : FactStatus) (publicInstitutionStaff : FactStatus) (notManualWorker : FactStatus) (approvedForReferenceManagement : FactStatus) :
    (article112.expected authorisedByLaw authorisedByRegulation publicAffairsManagementFunction publicInstitutionStaff notManualWorker approvedForReferenceManagement).first = (((((authorisedByLaw.or authorisedByRegulation).and publicAffairsManagementFunction).and publicInstitutionStaff).and notManualWorker).and approvedForReferenceManagement) :=
  rfl

@[legal_model] def article32Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Nat → RecruitmentProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 32, "1"⟩, "招录机关根据考试成绩、考察情况和体检结果，提出拟录用人员名单，并予以公示。公示期不少于五个工作日。"⟩
     methods := [.literal]
     conclusion := "招录机关根据考试成绩、考察情况和体检结果，提出拟录用人员名单，并予以公示。公示期不少于五个工作日。"
     scopeNote := "只核第32条第1款拟录用名单提出、公示与公示期下限：第一项为根据考试成绩、考察情况和体检结果提出拟录用人员名单并予以公示与公示期不少于五个工作日的合取，第二项为三项依据的合取，第三项为提出名单、予以公示与公示期下限的合取；公示期以工作日数 Nat 入参，恰五个工作日在内、四个工作日在外，工作日历法认定为外部事实，引文为镜像两句拼接、各句均为镜像子串。"
     externalFacts := ["招录机关是否根据考试成绩提出拟录用人员名单", "招录机关是否根据考察情况提出拟录用人员名单", "招录机关是否根据体检结果提出拟录用人员名单", "招录机关是否提出拟录用人员名单", "招录机关是否予以公示", "公示期工作日数"] },
   fun byExamScore byInvestigation byPhysicalExamination proposedList publicised publicityWorkdays => ⟨(((((byExamScore.and byInvestigation).and byPhysicalExamination).and proposedList).and publicised).and (if 5 ≤ publicityWorkdays then .established else .negated)), ((byExamScore.and byInvestigation).and byPhysicalExamination), ((proposedList.and publicised).and (if 5 ≤ publicityWorkdays then .established else .negated)), .negated⟩⟩

theorem article32Paragraph1_established :
    article32Paragraph1.expected .established .established .established .established .established 5 = ⟨.established, .established, .established, .negated⟩ ∧
    article32Paragraph1.expected .established .established .established .established .established 4 = ⟨.negated, .established, .negated, .negated⟩ := by
  decide

theorem article32Paragraph1_gates :
    (article32Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined 5).first = .undetermined ∧
    (article32Paragraph1.expected .negated .negated .negated .negated .negated 5).first = .negated ∧
    (article32Paragraph1.expected .established .established .established .established .established 6).first = .established := by
  decide

theorem article32Paragraph1_characterization (byExamScore : FactStatus) (byInvestigation : FactStatus) (byPhysicalExamination : FactStatus) (proposedList : FactStatus) (publicised : FactStatus) (publicityWorkdays : Nat) :
    (article32Paragraph1.expected byExamScore byInvestigation byPhysicalExamination proposedList publicised publicityWorkdays).third =
      ((proposedList.and publicised).and (if 5 ≤ publicityWorkdays then .established else .negated)) := by
  simp [article32Paragraph1]

theorem article32Paragraph1_period_iff (publicityWorkdays : Nat) :
    (article32Paragraph1.expected .established .established .established .established .established publicityWorkdays).first = .established ↔ 5 ≤ publicityWorkdays := by
  by_cases h : 5 ≤ publicityWorkdays <;> simp [article32Paragraph1, h, FactStatus.and]

end CnLaw.Semantics.Administrative.CivilServant.RecruitmentProcedureSupplementary
