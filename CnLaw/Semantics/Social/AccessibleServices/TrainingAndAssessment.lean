import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 无障碍环境建设法第55、56条 相关专业教学、考试内容与工作人员培训
2023-06-28 通过，2023-09-01 施行。2026-12-30 核对法律全文及主席令第六号。
https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html
https://legalinfo.moj.gov.cn/pub/sfbzhfx/ttzdxw/202306/t20230629_481641.html

区分国家鼓励、专业教学和考试内容。第43、69条关于考试便利和相应责任不在本模块推导。
-/

namespace CnLaw.Semantics.Social.AccessibleServices.TrainingAndAssessment
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive TrainingRule where
  | talent
  | education
  | teaching
  | assessment
  | workforce
  deriving Repr, DecidableEq

@[legal_model] def talentClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 55) "1"
       "国家建立无障碍环境建设相关领域人才培养机制。"
     methods := [.literal]
     conclusion := "国家建立无障碍环境建设相关领域人才培养机制。"
     scopeNote := "机制建立需独立证据，不能从单项活动推出。" },
    [.talent]⟩

@[legal_model] def talentMapping : LegalModel.EnumerationMapping talentClause :=
  talentClause.mapSingleExplicit
    "国家建立无障碍环境建设相关领域人才培养机制" [.talent]

@[norm_projection] def talentProjection :
    LegalModel.EnumerationProjection talentClause :=
  talentMapping.statement .purpose "国家"
    (decode := talentMapping.decodeExact
      "建立无障碍环境建设相关领域人才培养机制"
      "国家建立无障碍环境建设相关领域人才培养机制")
    (wrongActors := ["学校"])

@[legal_model] def educationClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 55) "2"
       "国家鼓励高等学校、中等职业学校等开设无障碍环境建设相关专业和课程，开展无障碍环境建设理论研究、国际交流和实践活动。"
     methods := [.literal]
     conclusion := "国家鼓励高校、中职学校等开设相关专业、课程及开展理论研究、国际交流和实践活动。"
     scopeNote := "核查国家鼓励的内容，不将相关活动一律加给每所学校。" },
    [.education]⟩

@[legal_model] def educationMapping : LegalModel.EnumerationMapping educationClause :=
  educationClause.mapSingleExplicit
    "国家鼓励高等学校、中等职业学校等开设无障碍环境建设相关专业和课程，开展无障碍环境建设理论研究、国际交流和实践活动" [.education]

@[norm_projection] def educationProjection :
    LegalModel.EnumerationProjection educationClause :=
  educationMapping.statement .purpose "国家"
    (decode := educationMapping.decodeExact
      "鼓励高等学校、中等职业学校等开设无障碍环境建设相关专业和课程，开展无障碍环境建设理论研究、国际交流和实践活动"
      "国家鼓励高等学校、中等职业学校等开设无障碍环境建设相关专业和课程，开展无障碍环境建设理论研究、国际交流和实践活动")
    (wrongActors := ["高等学校"])

@[legal_model] def teachingClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 55) "3"
       "建筑、交通运输、计算机科学与技术等相关学科专业应当增加无障碍环境建设的教学和实践内容"
     methods := [.literal]
     conclusion := "相关学科专业应当增加无障碍环境建设教学和实践内容。"
     scopeNote := "建筑、交通运输和计算机科学与技术是例示，其他学科专业须另核相关性。" },
    [.teaching]⟩

@[legal_model] def teachingMapping : LegalModel.EnumerationMapping teachingClause :=
  teachingClause.mapSingleExplicit
    "建筑、交通运输、计算机科学与技术等相关学科专业应当增加无障碍环境建设的教学和实践内容" [.teaching]

@[norm_projection] def teachingProjection :
    LegalModel.EnumerationProjection teachingClause :=
  teachingMapping.statement .duty "建筑、交通运输、计算机科学与技术等相关学科专业"
    (decode := teachingMapping.decodeExact
      "应当增加无障碍环境建设的教学和实践内容"
      "建筑、交通运输、计算机科学与技术等相关学科专业应当增加无障碍环境建设的教学和实践内容")
    (wrongActors := ["所有学科专业"])

@[legal_model] def assessmentClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 55) "3"
       "相关领域职业资格、继续教育以及其他培训的考试内容应当包括无障碍环境建设知识。"
     methods := [.literal]
     conclusion := "相关领域职业资格、继续教育以及其他培训的考试内容应当包括无障碍环境建设知识。"
     scopeNote := "只问考试内容，不判断是否已向考生提供便利。" },
    [.assessment]⟩

@[legal_model] def assessmentMapping : LegalModel.EnumerationMapping assessmentClause :=
  assessmentClause.mapSingleExplicit
    "相关领域职业资格、继续教育以及其他培训的考试内容应当包括无障碍环境建设知识" [.assessment]

@[norm_projection] def assessmentProjection :
    LegalModel.EnumerationProjection assessmentClause :=
  assessmentMapping.statement .duty "相关领域职业资格、继续教育以及其他培训的考试"
    (decode := assessmentMapping.decodeExact
      "考试内容应当包括无障碍环境建设知识"
      "相关领域职业资格、继续教育以及其他培训的考试内容应当包括无障碍环境建设知识")
    (wrongActors := ["所有考试"])

@[legal_model] def workforceClause : LegalModel (List TrainingRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 56) "1"
       "国家鼓励机关、企业事业单位、社会团体以及其他社会组织，对工作人员进行无障碍服务知识与技能培训。"
     methods := [.literal]
     conclusion := "国家鼓励机关、企业事业单位、社会团体及其他社会组织培训工作人员的无障碍服务知识与技能。"
     scopeNote := "判断所核培训是否属于鼓励范围，不推出未培训的处罚责任。" },
    [.workforce]⟩

@[legal_model] def workforceMapping : LegalModel.EnumerationMapping workforceClause :=
  workforceClause.mapSingleExplicit
    "国家鼓励机关、企业事业单位、社会团体以及其他社会组织，对工作人员进行无障碍服务知识与技能培训" [.workforce]

@[norm_projection] def workforceProjection :
    LegalModel.EnumerationProjection workforceClause :=
  workforceMapping.statement .purpose "国家"
    (decode := workforceMapping.decodeExact
      "鼓励机关、企业事业单位、社会团体以及其他社会组织，对工作人员进行无障碍服务知识与技能培训"
      "国家鼓励机关、企业事业单位、社会团体以及其他社会组织，对工作人员进行无障碍服务知识与技能培训")
    (wrongActors := ["工作人员本人"])

example :
    [talentClause.expected, educationClause.expected, teachingClause.expected,
     assessmentClause.expected, workforceClause.expected].flatten =
     [.talent, .education, .teaching, .assessment, .workforce] := rfl

/-! ## 第55条第1、2款 人才培养机制与办学鼓励 -/

@[legal_model] def mechanism : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := talentClause.reading.source
     methods := [.literal]
     conclusion := "国家已建立无障碍环境建设相关领域人才培养机制。"
     scopeNote := "核查机制建设事实，单个课程或短期培训的存在不能替代此项。"
     externalFacts := ["是否国家层面的安排，是否建立无障碍环境建设相关领域人才培养机制。"] },
    fun state created => state.and created⟩

theorem mechanism_iff (s c : FactStatus) :
    (mechanism.expected s c = .established ↔ s = .established ∧ c = .established) ∧
    (mechanism.expected s c = .negated ↔ s = .negated ∨ c = .negated) := by
  simp only [mechanism, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure SchoolPolicy where
  higherSchool : FactStatus
  secondaryVocational : FactStatus
  otherCovered : FactStatus
  programs : FactStatus
  courses : FactStatus
  research : FactStatus
  exchange : FactStatus
  practice : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def educationSupport : LegalModel (FactStatus → SchoolPolicy → FactStatus) :=
  ⟨{ source := educationClause.reading.source
     methods := [.literal]
     conclusion := "就所核办学主体，国家对无障碍环境建设相关专业、课程、理论研究、国际交流和实践活动的鼓励内容齐备。"
     scopeNote := "合并核查鼓励内容的完整性。没有列名的主体保留另行查证的空间，不要求每所学校实际完成全部项目。"
     externalFacts := ["是否国家鼓励，所涉主体是否高等学校、中等职业学校或其他有依据的对象。",
       "对相关专业、课程、理论研究、国际交流和实践活动是否分别有鼓励措施。"] },
    fun state p => (state.and
      (p.higherSchool.or (p.secondaryVocational.or p.otherCovered))).and
      ((p.programs.and p.courses).and (p.research.and (p.exchange.and p.practice)))⟩

theorem education_support_iff (s : FactStatus) (p : SchoolPolicy) :
    educationSupport.expected s p = .established ↔
      (s = .established ∧ (p.higherSchool = .established ∨
        p.secondaryVocational = .established ∨ p.otherCovered = .established)) ∧
      ((p.programs = .established ∧ p.courses = .established) ∧
        (p.research = .established ∧ p.exchange = .established ∧ p.practice = .established)) := by
  simp only [educationSupport, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem education_support_excluded (s : FactStatus) (p : SchoolPolicy) :
    educationSupport.expected s p = .negated ↔
      (s = .negated ∨ (p.higherSchool = .negated ∧
        p.secondaryVocational = .negated ∧ p.otherCovered = .negated)) ∨
      ((p.programs = .negated ∨ p.courses = .negated) ∨
        (p.research = .negated ∨ p.exchange = .negated ∨ p.practice = .negated)) := by
  simp only [educationSupport, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem mechanism_and_encouragement :
    let policy : SchoolPolicy :=
      ⟨.negated, .established, .negated, .established, .established,
       .established, .established, .established⟩
    educationSupport.expected .established policy = .established ∧
    mechanism.expected .established .undetermined = .undetermined ∧
    mechanism.expected .established .established = .established ∧
    educationSupport.expected .established { policy with exchange := .negated } =
      .negated := by decide

/-! ## 第55条第3款 学科专业增加教学和实践内容，相关领域考试纳入知识 -/

@[legal_model] structure Discipline where
  architecture : FactStatus
  transport : FactStatus
  computerScienceAndTechnology : FactStatus
  otherRelevant : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def curriculumGap :
    LegalModel (Discipline → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := teachingClause.reading.source
     methods := [.literal]
     conclusion := "相关学科专业未增加无障碍环境建设的教学内容或未增加实践内容。"
     scopeNote := "同一课程可以兼有两类内容。核查是否增加，不规定课程名称、学分或最低学时。"
     externalFacts := ["是否建筑、交通运输、计算机科学与技术或其他相关学科专业。",
       "所核学科专业是否增加无障碍环境建设的教学内容、实践内容。"] },
    fun d teaching practice => ((d.architecture.or d.transport).or
      (d.computerScienceAndTechnology.or d.otherRelevant)).and (teaching.and practice).not⟩

theorem curriculum_gap_iff (d : Discipline) (t p : FactStatus) :
    curriculumGap.expected d t p = .established ↔
      ((d.architecture = .established ∨ d.transport = .established) ∨
       (d.computerScienceAndTechnology = .established ∨ d.otherRelevant = .established)) ∧
      (t = .negated ∨ p = .negated) := by
  simp only [curriculumGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem curriculum_gap_excluded (d : Discipline) (t p : FactStatus) :
    curriculumGap.expected d t p = .negated ↔
      ((d.architecture = .negated ∧ d.transport = .negated) ∧
       (d.computerScienceAndTechnology = .negated ∧ d.otherRelevant = .negated)) ∨
      (t = .established ∧ p = .established) := by
  simp only [curriculumGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem discipline_list_is_open :
    let d : Discipline := ⟨.negated, .negated, .negated, .undetermined⟩
    curriculumGap.expected d .established .negated = .undetermined ∧
    curriculumGap.expected { d with otherRelevant := .established } .established .negated =
      .established ∧
    curriculumGap.expected { d with otherRelevant := .negated } .established .negated =
      .negated := by decide

@[legal_model] structure Exam where
  relevantField : FactStatus
  qualification : FactStatus
  continuingEducation : FactStatus
  otherTraining : FactStatus
  includesKnowledge : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def examGap : LegalModel (Exam → FactStatus) :=
  ⟨{ source := assessmentClause.reading.source
     methods := [.literal]
     conclusion := "相关领域职业资格、继续教育或其他培训的考试内容没有包括无障碍环境建设知识。"
     scopeNote := "按考试内容整体判断，不要求独立设科或每一道题都涉及无障碍知识。与考生是否有残疾无关。"
     externalFacts := ["考试是否属相关领域，是否为职业资格、继续教育或其他培训的考试。",
       "考试内容是否包括无障碍环境建设知识。"] },
    fun e => (e.relevantField.and
      (e.qualification.or (e.continuingEducation.or e.otherTraining))).and
      e.includesKnowledge.not⟩

theorem exam_gap_iff (e : Exam) :
    examGap.expected e = .established ↔
      (e.relevantField = .established ∧ (e.qualification = .established ∨
        e.continuingEducation = .established ∨ e.otherTraining = .established)) ∧
      e.includesKnowledge = .negated := by
  simp only [examGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem exam_gap_excluded (e : Exam) :
    examGap.expected e = .negated ↔
      (e.relevantField = .negated ∨ (e.qualification = .negated ∧
        e.continuingEducation = .negated ∧ e.otherTraining = .negated)) ∨
      e.includesKnowledge = .established := by
  simp only [examGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem curriculum_and_exam_can_diverge :
    let d : Discipline := ⟨.negated, .negated, .established, .negated⟩
    let e : Exam := ⟨.established, .negated, .established, .negated, .negated⟩
    curriculumGap.expected d .established .established = .negated ∧
    examGap.expected e = .established ∧
    curriculumGap.expected d .established .negated = .established ∧
    examGap.expected { e with includesKnowledge := .established } = .negated ∧
    examGap.expected { e with includesKnowledge := .undetermined } = .undetermined ∧
    examGap.expected { e with relevantField := .negated } = .negated := by decide

/-! ## 第56条 工作人员培训的鼓励范围 -/

@[legal_model] structure Organizer where
  organ : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  socialGroup : FactStatus
  otherSocialOrganization : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def encouragedTraining :
    LegalModel (Organizer → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := workforceClause.reading.source
     methods := [.literal]
     conclusion := "所列单位面向工作人员开展的无障碍服务知识与技能培训属于国家鼓励的范围。"
     scopeNote := "核查对象和培训内容与鼓励范围的对应。未能确认符合不等于单位违法。"
     externalFacts := ["是否机关、企业、事业单位、社会团体或其他社会组织。",
       "培训是否面向工作人员，是否包括无障碍服务知识和无障碍服务技能。"] },
    fun o staff knowledge skills => ((o.organ.or o.enterprise).or
      (o.publicInstitution.or (o.socialGroup.or o.otherSocialOrganization))).and
      (staff.and (knowledge.and skills))⟩

theorem encouraged_training_iff (o : Organizer) (s k t : FactStatus) :
    encouragedTraining.expected o s k t = .established ↔
      ((o.organ = .established ∨ o.enterprise = .established) ∨
       (o.publicInstitution = .established ∨ o.socialGroup = .established ∨
        o.otherSocialOrganization = .established)) ∧
      (s = .established ∧ k = .established ∧ t = .established) := by
  simp only [encouragedTraining, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem encouraged_training_excluded (o : Organizer) (s k t : FactStatus) :
    encouragedTraining.expected o s k t = .negated ↔
      ((o.organ = .negated ∧ o.enterprise = .negated) ∧
       (o.publicInstitution = .negated ∧ o.socialGroup = .negated ∧
        o.otherSocialOrganization = .negated)) ∨
      (s = .negated ∨ k = .negated ∨ t = .negated) := by
  simp only [encouragedTraining, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem training_does_not_settle_exam :
    let o : Organizer := ⟨.negated, .negated, .established, .negated, .negated⟩
    encouragedTraining.expected o .established .established .established = .established ∧
    examGap.expected ⟨.established, .negated, .negated, .established, .negated⟩ =
      .established ∧
    encouragedTraining.expected o .established .established .negated = .negated ∧
    encouragedTraining.expected o .established .established .undetermined = .undetermined ∧
    encouragedTraining.expected o .negated .established .established = .negated := by decide

theorem training_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_029", "2023-06-28", ArticleId.ordinary n, p⟩
    [talentClause.reading, educationClause.reading, teachingClause.reading,
     assessmentClause.reading, workforceClause.reading].map (·.source.provision) =
      [ref 55 "1", ref 55 "2", ref 55 "3", ref 55 "3", ref 56 "1"] := rfl

end CnLaw.Semantics.Social.AccessibleServices.TrainingAndAssessment
