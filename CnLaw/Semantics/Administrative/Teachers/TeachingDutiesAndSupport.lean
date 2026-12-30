import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Builders

/-!
# 教师法第8、9条 教师义务与履职保障
2009-08-27 修正并施行，2026-12-30 对照国家信访局和教育部公布文本。
https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/tnull_1314.html

教师身份依第2条等另核。履行事实按适用的职责、任务和期间取证，不因没有材料推定未履行。
除 responsible 判断主体范围外，输出均为所查缺口。未发现某一缺口不等于已履行全部义务。
-/

namespace CnLaw.Semantics.Administrative.Teachers.TeachingDutiesAndSupport
open CnLaw CnLaw.Organization

/-! ## 两条引领句和各项的原文对照 -/

@[legal_model, legal_non_action] inductive DutyClause where
  | teacherDuties
  | professionalExample
  | teachingWork
  | studentEducation
  | studentCare
  | studentProtection
  | continuedDevelopment
  | institutionalDuties
  | safeEquipment
  | necessaryMaterials
  | creativeWork
  | supportForIntervention
  deriving DecidableEq, Repr

@[legal_model] def teacherDutiesClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1"
       "教师应当履行下列义务："
     methods := [.literal]
     conclusion := "第8条以教师为义务主体。"
     scopeNote := "仅对照第8条引领句，履行情况在下文分别判断。" },
    [.teacherDuties]⟩

@[legal_model] def teacherDutiesMapping : LegalModel.EnumerationMapping teacherDutiesClause :=
  teacherDutiesClause.mapSingleExplicit "教师应当履行下列义务：" [.teacherDuties]

@[norm_projection] def teacherDutiesProjection :
    LegalModel.EnumerationProjection teacherDutiesClause :=
  teacherDutiesMapping.intro .duty "教师" "应当履行下列义务："

@[legal_model] def professionalExampleClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.1"
       "（一）遵守宪法、法律和职业道德，为人师表；"
     methods := [.literal]
     conclusion := "教师应当遵守宪法、法律和职业道德，为人师表。"
     scopeNote := "仅对照第8条第1项，履行情况在下文分别判断。" },
    [.professionalExample]⟩

@[legal_model] def professionalExampleMapping : LegalModel.EnumerationMapping professionalExampleClause :=
  professionalExampleClause.mapSingleExplicit "遵守宪法、法律和职业道德，为人师表" [.professionalExample]

@[norm_projection] def professionalExampleProjection :
    LegalModel.EnumerationProjection professionalExampleClause :=
  professionalExampleMapping.statement .duty "教师"

@[legal_model] def teachingWorkClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.2"
       "（二）贯彻国家的教育方针，遵守规章制度，执行学校的教学计划，履行教师聘约，完成教育教学工作任务；"
     methods := [.literal]
     conclusion := "教师应当贯彻国家的教育方针，遵守规章制度，执行学校的教学计划，履行教师聘约，完成教育教学工作任务。"
     scopeNote := "仅对照第8条第2项，履行情况在下文分别判断。" },
    [.teachingWork]⟩

@[legal_model] def teachingWorkMapping : LegalModel.EnumerationMapping teachingWorkClause :=
  teachingWorkClause.mapSingleExplicit "贯彻国家的教育方针，遵守规章制度，执行学校的教学计划，履行教师聘约，完成教育教学工作任务" [.teachingWork]

@[norm_projection] def teachingWorkProjection :
    LegalModel.EnumerationProjection teachingWorkClause :=
  teachingWorkMapping.statement .duty "教师"

@[legal_model] def studentEducationClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.3"
       "（三）对学生进行宪法所确定的基本原则的教育和爱国主义、民族团结的教育，法制教育以及思想品德、文化、科学技术教育，组织、带领学生开展有益的社会活动；"
     methods := [.literal]
     conclusion := "教师应当对学生进行宪法所确定的基本原则的教育和爱国主义、民族团结的教育，法制教育以及思想品德、文化、科学技术教育，组织、带领学生开展有益的社会活动。"
     scopeNote := "仅对照第8条第3项，履行情况在下文分别判断。" },
    [.studentEducation]⟩

@[legal_model] def studentEducationMapping : LegalModel.EnumerationMapping studentEducationClause :=
  studentEducationClause.mapSingleExplicit "对学生进行宪法所确定的基本原则的教育和爱国主义、民族团结的教育，法制教育以及思想品德、文化、科学技术教育，组织、带领学生开展有益的社会活动" [.studentEducation]

@[norm_projection] def studentEducationProjection :
    LegalModel.EnumerationProjection studentEducationClause :=
  studentEducationMapping.statement .duty "教师"

@[legal_model] def studentCareClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.4"
       "（四）关心、爱护全体学生，尊重学生人格，促进学生在品德、智力、体质等方面全面发展；"
     methods := [.literal]
     conclusion := "教师应当关心、爱护全体学生，尊重学生人格，促进学生在品德、智力、体质等方面全面发展。"
     scopeNote := "仅对照第8条第4项，履行情况在下文分别判断。" },
    [.studentCare]⟩

@[legal_model] def studentCareMapping : LegalModel.EnumerationMapping studentCareClause :=
  studentCareClause.mapSingleExplicit "关心、爱护全体学生，尊重学生人格，促进学生在品德、智力、体质等方面全面发展" [.studentCare]

@[norm_projection] def studentCareProjection :
    LegalModel.EnumerationProjection studentCareClause :=
  studentCareMapping.statement .duty "教师"

@[legal_model] def studentProtectionClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.5"
       "（五）制止有害于学生的行为或者其他侵犯学生合法权益的行为，批评和抵制有害于学生健康成长的现象；"
     methods := [.literal]
     conclusion := "教师应当制止有害于学生的行为或者其他侵犯学生合法权益的行为，批评和抵制有害于学生健康成长的现象。"
     scopeNote := "仅对照第8条第5项，履行情况在下文分别判断。" },
    [.studentProtection]⟩

@[legal_model] def studentProtectionMapping : LegalModel.EnumerationMapping studentProtectionClause :=
  studentProtectionClause.mapSingleExplicit "制止有害于学生的行为或者其他侵犯学生合法权益的行为，批评和抵制有害于学生健康成长的现象" [.studentProtection]

@[norm_projection] def studentProtectionProjection :
    LegalModel.EnumerationProjection studentProtectionClause :=
  studentProtectionMapping.statement .duty "教师"

@[legal_model] def continuedDevelopmentClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 8) "1.6"
       "（六）不断提高思想政治觉悟和教育教学业务水平。"
     methods := [.literal]
     conclusion := "教师应当不断提高思想政治觉悟和教育教学业务水平。"
     scopeNote := "仅对照第8条第6项，履行情况在下文分别判断。" },
    [.continuedDevelopment]⟩

@[legal_model] def continuedDevelopmentMapping : LegalModel.EnumerationMapping continuedDevelopmentClause :=
  continuedDevelopmentClause.mapSingleExplicit "不断提高思想政治觉悟和教育教学业务水平" [.continuedDevelopment]

@[norm_projection] def continuedDevelopmentProjection :
    LegalModel.EnumerationProjection continuedDevelopmentClause :=
  continuedDevelopmentMapping.statement .duty "教师"

@[legal_model] def institutionalDutiesClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1"
       "为保障教师完成教育教学任务，各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当履行下列职责："
     methods := [.literal]
     conclusion := "第9条列明保障教师完成教育教学任务的职责主体。"
     scopeNote := "仅对照第9条引领句，履行情况在下文分别判断。" },
    [.institutionalDuties]⟩

@[legal_model] def institutionalDutiesMapping : LegalModel.EnumerationMapping institutionalDutiesClause :=
  institutionalDutiesClause.mapSingleExplicit "为保障教师完成教育教学任务，各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当履行下列职责：" [.institutionalDuties]

/-- 第9条以目的语开头。上方保留完整引领句，此处单独对照各项共有的主体和职责关系。 -/
@[legal_model] def institutionalActorClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1"
       "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当履行下列职责："
     methods := [.literal]
     conclusion := "以各分项共有的五类主体核对职责关系。"
     scopeNote := "节引不含目的语。完整引领句及目的语见 institutionalDutiesClause。" },
    [.institutionalDuties]⟩

@[legal_model] def institutionalActorMapping : LegalModel.EnumerationMapping institutionalActorClause :=
  institutionalActorClause.mapSingleExplicit "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当履行下列职责：" [.institutionalDuties]

@[norm_projection] def institutionalActorProjection :
    LegalModel.EnumerationProjection institutionalActorClause :=
  institutionalActorMapping.intro .duty "各级人民政府、教育行政部门、有关部门、学校和其他教育机构" "应当履行下列职责："

@[legal_model] def safeEquipmentClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1.1"
       "（一）提供符合国家安全标准的教育教学设施和设备；"
     methods := [.literal]
     conclusion := "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当提供符合国家安全标准的教育教学设施和设备。"
     scopeNote := "仅对照第9条第1项，履行情况在下文分别判断。" },
    [.safeEquipment]⟩

@[legal_model] def safeEquipmentMapping : LegalModel.EnumerationMapping safeEquipmentClause :=
  safeEquipmentClause.mapSingleExplicit "提供符合国家安全标准的教育教学设施和设备" [.safeEquipment]

@[norm_projection] def safeEquipmentProjection :
    LegalModel.EnumerationProjection safeEquipmentClause :=
  safeEquipmentMapping.statement .duty "各级人民政府、教育行政部门、有关部门、学校和其他教育机构"

@[legal_model] def necessaryMaterialsClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1.2"
       "（二）提供必需的图书、资料及其他教育教学用品；"
     methods := [.literal]
     conclusion := "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当提供必需的图书、资料及其他教育教学用品。"
     scopeNote := "仅对照第9条第2项，履行情况在下文分别判断。" },
    [.necessaryMaterials]⟩

@[legal_model] def necessaryMaterialsMapping : LegalModel.EnumerationMapping necessaryMaterialsClause :=
  necessaryMaterialsClause.mapSingleExplicit "提供必需的图书、资料及其他教育教学用品" [.necessaryMaterials]

@[norm_projection] def necessaryMaterialsProjection :
    LegalModel.EnumerationProjection necessaryMaterialsClause :=
  necessaryMaterialsMapping.statement .duty "各级人民政府、教育行政部门、有关部门、学校和其他教育机构"

@[legal_model] def creativeWorkClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1.3"
       "（三）对教师在教育教学、科学研究中的创造性工作给以鼓励和帮助；"
     methods := [.literal]
     conclusion := "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当对教师在教育教学、科学研究中的创造性工作给以鼓励和帮助。"
     scopeNote := "仅对照第9条第3项，履行情况在下文分别判断。" },
    [.creativeWork]⟩

@[legal_model] def creativeWorkMapping : LegalModel.EnumerationMapping creativeWorkClause :=
  creativeWorkClause.mapSingleExplicit "对教师在教育教学、科学研究中的创造性工作给以鼓励和帮助" [.creativeWork]

@[norm_projection] def creativeWorkProjection :
    LegalModel.EnumerationProjection creativeWorkClause :=
  creativeWorkMapping.statement .duty "各级人民政府、教育行政部门、有关部门、学校和其他教育机构"

@[legal_model] def supportForInterventionClause : LegalModel (List DutyClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 9) "1.4"
       "（四）支持教师制止有害于学生的行为或者其他侵犯学生合法权益的行为。"
     methods := [.literal]
     conclusion := "各级人民政府、教育行政部门、有关部门、学校和其他教育机构应当支持教师制止有害于学生的行为或者其他侵犯学生合法权益的行为。"
     scopeNote := "仅对照第9条第4项，履行情况在下文分别判断。" },
    [.supportForIntervention]⟩

@[legal_model] def supportForInterventionMapping : LegalModel.EnumerationMapping supportForInterventionClause :=
  supportForInterventionClause.mapSingleExplicit "支持教师制止有害于学生的行为或者其他侵犯学生合法权益的行为" [.supportForIntervention]

@[norm_projection] def supportForInterventionProjection :
    LegalModel.EnumerationProjection supportForInterventionClause :=
  supportForInterventionMapping.statement .duty "各级人民政府、教育行政部门、有关部门、学校和其他教育机构"

example :
    [teacherDutiesClause.expected, professionalExampleClause.expected, teachingWorkClause.expected,
     studentEducationClause.expected, studentCareClause.expected, studentProtectionClause.expected,
     continuedDevelopmentClause.expected, institutionalDutiesClause.expected, safeEquipmentClause.expected,
     necessaryMaterialsClause.expected, creativeWorkClause.expected, supportForInterventionClause.expected].flatten =
    [.teacherDuties, .professionalExample, .teachingWork, .studentEducation,
     .studentCare, .studentProtection, .continuedDevelopment, .institutionalDuties,
     .safeEquipment, .necessaryMaterials, .creativeWork, .supportForIntervention] := rfl

/-! ## 教师的履职情况 -/

@[legal_model] structure ProfessionalConduct where
  constitution : FactStatus
  laws : FactStatus
  ethics : FactStatus
  exemplary : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def professionalGap :
    LegalModel (FactStatus → ProfessionalConduct → FactStatus) :=
  ⟨{ source := professionalExampleClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "教师应遵守宪法、法律和职业道德并为人师表。"
     scopeNote := "遵守法律不替代职业道德和为人师表。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份及遵守宪法、法律、职业道德和为人师表的证据。"] },
    fun teacher x =>
      teacher.and (x.constitution.and (x.laws.and (x.ethics.and x.exemplary))).not⟩

theorem professional_gap (teacher : FactStatus) (x : ProfessionalConduct) :
    (professionalGap.expected teacher x = .established ↔
      teacher = .established ∧ (x.constitution = .negated ∨ x.laws = .negated ∨
      x.ethics = .negated ∨ x.exemplary = .negated)) ∧
    (professionalGap.expected teacher x = .negated ↔
      teacher = .negated ∨ x.constitution = .established ∧ x.laws = .established ∧
      x.ethics = .established ∧ x.exemplary = .established) := by
  simp only [professionalGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure TeachingWork where
  nationalPolicy : FactStatus
  applicableRules : FactStatus
  teachingPlan : FactStatus
  appointmentContract : FactStatus
  teachingTasks : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def workGap :
    LegalModel (FactStatus → TeachingWork → FactStatus) :=
  ⟨{ source := teachingWorkClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "教育方针、规章制度、教学计划、教师聘约和教育教学任务逐一核对。"
     scopeNote := "完成工作任务不替代履行聘约。规章制度按实际适用范围核查。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份及各项适用要求的履行事实。"] },
    fun teacher x =>
      teacher.and (x.nationalPolicy.and (x.applicableRules.and (x.teachingPlan.and
        (x.appointmentContract.and x.teachingTasks)))).not⟩

theorem work_gap (teacher : FactStatus) (x : TeachingWork) :
    (workGap.expected teacher x = .established ↔
      teacher = .established ∧ (x.nationalPolicy = .negated ∨ x.applicableRules = .negated ∨
      x.teachingPlan = .negated ∨ x.appointmentContract = .negated ∨ x.teachingTasks = .negated)) ∧
    (workGap.expected teacher x = .negated ↔
      teacher = .negated ∨ x.nationalPolicy = .established ∧ x.applicableRules = .established ∧
      x.teachingPlan = .established ∧ x.appointmentContract = .established ∧
      x.teachingTasks = .established) := by
  simp only [workGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Education where
  constitutionalPrinciples : FactStatus
  patriotism : FactStatus
  ethnicUnity : FactStatus
  legalEducation : FactStatus
  morals : FactStatus
  culture : FactStatus
  scienceAndTechnology : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def educationGap :
    LegalModel (FactStatus → Education → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := studentEducationClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "所列教育内容和组织、带领学生开展有益社会活动均须核查。"
     scopeNote := "按适用期间整体核实各项内容，不要求在一门课程中同时完成。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份、各类教育内容的落实情况、组织和带领学生开展有益社会活动的事实。"] },
    fun teacher x organized led =>
      let subjects := x.constitutionalPrinciples.and (x.patriotism.and
        (x.ethnicUnity.and (x.legalEducation.and
          (x.morals.and (x.culture.and x.scienceAndTechnology)))))
      teacher.and (subjects.and (organized.and led)).not⟩

theorem education_gap (teacher : FactStatus) (x : Education) (org lead : FactStatus) :
    (educationGap.expected teacher x org lead = .established ↔
      teacher = .established ∧ ((x.constitutionalPrinciples = .negated ∨
      x.patriotism = .negated ∨ x.ethnicUnity = .negated ∨ x.legalEducation = .negated ∨
      x.morals = .negated ∨ x.culture = .negated ∨ x.scienceAndTechnology = .negated) ∨
      org = .negated ∨ lead = .negated)) ∧
    (educationGap.expected teacher x org lead = .negated ↔
      teacher = .negated ∨ ((x.constitutionalPrinciples = .established ∧
      x.patriotism = .established ∧ x.ethnicUnity = .established ∧ x.legalEducation = .established ∧
      x.morals = .established ∧ x.culture = .established ∧ x.scienceAndTechnology = .established) ∧
      org = .established ∧ lead = .established)) := by
  simp only [educationGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def careGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := studentCareClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "教师须关心爱护全体学生、尊重学生人格并促进全面发展。"
     scopeNote := "全面发展包括品德、智力、体质等方面，不能以成绩替代。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份、是否关心爱护全体学生、是否尊重学生人格及促进全面发展。"] },
    fun teacher caresForAll respectsPersonality promotesDevelopment =>
      teacher.and (caresForAll.and (respectsPersonality.and promotesDevelopment)).not⟩

theorem care_gap (teacher allStudents respect develop : FactStatus) :
    (careGap.expected teacher allStudents respect develop = .established ↔
      teacher = .established ∧ (allStudents = .negated ∨ respect = .negated ∨
      develop = .negated)) ∧
    (careGap.expected teacher allStudents respect develop = .negated ↔
      teacher = .negated ∨ allStudents = .established ∧ respect = .established ∧
      develop = .established) := by
  simp only [careGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Conduct where
  harmfulToStudents : FactStatus
  otherRightsInfringement : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def interventionGap :
    LegalModel (FactStatus → Conduct → FactStatus → FactStatus) :=
  ⟨{ source := studentProtectionClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "有害于学生的行为或其他侵犯学生合法权益的行为，任一类均须制止。"
     scopeNote := "核对是否履行制止义务。事后损害结果不直接回答教师是否履职。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份、同一行为的危害或其他侵权性质及教师制止履职事实。"] },
    fun teacher act intervened =>
      teacher.and ((act.harmfulToStudents.or act.otherRightsInfringement).and intervened.not)⟩

theorem intervention_test (t : FactStatus) (x : Conduct) (did : FactStatus) :
    (interventionGap.expected t x did = .established ↔
      t = .established ∧ (x.harmfulToStudents = .established ∨
      x.otherRightsInfringement = .established) ∧ did = .negated) ∧
    (interventionGap.expected t x did = .negated ↔
      t = .negated ∨ (x.harmfulToStudents = .negated ∧
      x.otherRightsInfringement = .negated) ∨ did = .established) := by
  simp only [interventionGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def phenomenonGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := studentProtectionClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "教师对有害于学生健康成长的现象负批评和抵制义务。"
     scopeNote := "现象与具体行为分别核对，不能用制止一项行为代替批评和抵制。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份、有害现象、批评情况和抵制情况。"] },
    fun teacher harmfulPhenomenon criticized resisted =>
      teacher.and (harmfulPhenomenon.and (criticized.and resisted).not)⟩

theorem phenomenon_test (t harmful criticism resistance : FactStatus) :
    (phenomenonGap.expected t harmful criticism resistance = .established ↔
      t = .established ∧ harmful = .established ∧
      (criticism = .negated ∨ resistance = .negated)) ∧
    (phenomenonGap.expected t harmful criticism resistance = .negated ↔
      t = .negated ∨ harmful = .negated ∨
      (criticism = .established ∧ resistance = .established)) := by
  simp only [phenomenonGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def developmentGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := continuedDevelopmentClause.reading.source
     methods := [.literal]
     supporting := [⟨teacherDutiesClause.reading.source, .relatedProvision, "教师为本项义务主体。"⟩]
     conclusion := "不断提高思想政治觉悟和教育教学业务水平须分别核对。"
     scopeNote := "按适用期间认定持续提高，不以某一证书或一次培训直接推定。"
     assumptions := ["分别核查教师在所涉期间应履行的具体义务，所需事实由外部认定。"]
     externalFacts := ["教师身份、思想政治觉悟及教育教学业务水平的持续提高情况。"] },
    fun teacher awareness teachingAbility =>
      teacher.and (awareness.and teachingAbility).not⟩

theorem development_gap (t awareness ability : FactStatus) :
    (developmentGap.expected t awareness ability = .established ↔
      t = .established ∧ (awareness = .negated ∨ ability = .negated)) ∧
    (developmentGap.expected t awareness ability = .negated ↔
      t = .negated ∨ awareness = .established ∧ ability = .established) := by
  simp only [developmentGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 保障教师履职的主体及其具体职责 -/

@[legal_model] structure Provider where
  government : FactStatus
  educationAuthority : FactStatus
  relevantDepartment : FactStatus
  school : FactStatus
  otherInstitution : FactStatus
  withinResponsibilities : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def responsible :
    LegalModel (Provider → FactStatus) :=
  ⟨{ source := institutionalDutiesClause.reading.source
     methods := [.literal]
     conclusion := "核对所列职责主体是否就该项保障负有相应职责。"
     scopeNote := "逐主体核实职能范围，不要求五类主体同时在场，也不要求存在单独授权文件。"
     assumptions := ["按同一主体所涉的具体职责事项核对，分工不明时保留待核。"]
     externalFacts := ["各级人民政府、教育行政部门、有关部门、学校或其他教育机构身份及所涉职责范围。"] },
    fun p =>
      let listed := p.government.or (p.educationAuthority.or (p.relevantDepartment.or
        (p.school.or p.otherInstitution)))
      listed.and p.withinResponsibilities⟩

theorem provider_test (p : Provider) :
    (responsible.expected p = .established ↔
      (p.government = .established ∨ p.educationAuthority = .established ∨
      p.relevantDepartment = .established ∨ p.school = .established ∨
      p.otherInstitution = .established) ∧ p.withinResponsibilities = .established) ∧
    (responsible.expected p = .negated ↔
      (p.government = .negated ∧ p.educationAuthority = .negated ∧
      p.relevantDepartment = .negated ∧ p.school = .negated ∧
      p.otherInstitution = .negated) ∨ p.withinResponsibilities = .negated) := by
  simp only [responsible, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def safetyGap :
    LegalModel (Provider → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := safeEquipmentClause.reading.source
     methods := [.literal]
     supporting := [⟨responsible.reading.source, .relatedProvision, "保障教师完成教育教学任务的职责主体。"⟩]
     conclusion := "提供教育教学设施和设备，两类均须符合国家安全标准。"
     scopeNote := "分别核对提供与达标。已知未提供时无需推断实物是否达标。"
     assumptions := ["按同一主体所涉的具体职责事项核对，分工不明时保留待核。"]
     externalFacts := ["职责主体和分工、设施与设备的提供情况及各自是否符合国家安全标准。"] },
    fun p facilities safeFacilities equipment safeEquipment =>
      (responsible.expected p).and
        ((facilities.and safeFacilities).and (equipment.and safeEquipment)).not⟩

theorem safety_gap (p : Provider) (f sf e se : FactStatus) :
    (safetyGap.expected p f sf e se = .established ↔
      responsible.expected p = .established ∧
      ((f = .negated ∨ sf = .negated) ∨ e = .negated ∨ se = .negated)) ∧
    (safetyGap.expected p f sf e se = .negated ↔
      responsible.expected p = .negated ∨
      ((f = .established ∧ sf = .established) ∧ e = .established ∧ se = .established)) := by
  simp only [safetyGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def materialsGap :
    LegalModel (Provider → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := necessaryMaterialsClause.reading.source
     methods := [.literal]
     supporting := [⟨responsible.reading.source, .relatedProvision, "保障教师完成教育教学任务的职责主体。"⟩]
     conclusion := "必须提供必需的图书、资料及其他教育教学用品。"
     scopeNote := "各类仅查必需的范围，不把教师提出的全部需求视为必需。"
     assumptions := ["按同一主体所涉的具体职责事项核对，分工不明时保留待核。"]
     externalFacts := ["职责主体和分工、各类必需物品的范围和提供情况。"] },
    fun p books materials otherSupplies =>
      (responsible.expected p).and (books.and (materials.and otherSupplies)).not⟩

theorem materials_gap (p : Provider) (b m o : FactStatus) :
    (materialsGap.expected p b m o = .established ↔
      responsible.expected p = .established ∧ (b = .negated ∨ m = .negated ∨ o = .negated)) ∧
    (materialsGap.expected p b m o = .negated ↔
      responsible.expected p = .negated ∨ b = .established ∧ m = .established ∧
      o = .established) := by
  simp only [materialsGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def creativeGap :
    LegalModel (Provider → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := creativeWorkClause.reading.source
     methods := [.literal]
     supporting := [⟨responsible.reading.source, .relatedProvision, "保障教师完成教育教学任务的职责主体。"⟩]
     conclusion := "对教师在教育教学或科学研究中的创造性工作须给予鼓励和帮助。"
     scopeNote := "对同一教师的同一项工作判断，不把一般工作自动归入创造性工作。"
     assumptions := ["按同一主体所涉的具体职责事项核对，分工不明时保留待核。"]
     externalFacts := ["职责主体和分工、教师工作的领域、创造性、鼓励及帮助事实。"] },
    fun p teaching research creative encouraged helped =>
      (responsible.expected p).and (((teaching.or research).and creative).and
        (encouraged.and helped).not)⟩

theorem creative_gap (p : Provider) (t r c e h : FactStatus) :
    (creativeGap.expected p t r c e h = .established ↔
      responsible.expected p = .established ∧
      ((t = .established ∨ r = .established) ∧ c = .established) ∧
      (e = .negated ∨ h = .negated)) ∧
    (creativeGap.expected p t r c e h = .negated ↔
      responsible.expected p = .negated ∨
      ((t = .negated ∧ r = .negated) ∨ c = .negated) ∨ (e = .established ∧ h = .established)) := by
  simp only [creativeGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 同一事件的两项缺口，先看教师，再看提供支持的主体。 -/
@[legal_model] def incident :
    LegalModel (Provider → FactStatus → Conduct → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supportForInterventionClause.reading.source
     methods := [.systematic]
     supporting := [⟨responsible.reading.source, .relatedProvision, "保障教师完成教育教学任务的职责主体。"⟩,
                    ⟨studentProtectionClause.reading.source, .relatedProvision, "对照教师就同一行为的制止义务。"⟩]
     conclusion := "同一行为分别判断教师未履行制止义务、有关主体未履行支持职责。"
     scopeNote := "支持与制止分别取证，无须以另一方先失职或先履职作为前提。"
     assumptions := ["按同一主体所涉的具体职责事项核对，分工不明时保留待核。"]
     externalFacts := ["职责主体和分工、教师身份、行为性质、制止与支持各自的履行情况。"] },
    fun p teacher act intervened supported =>
      let trigger := teacher.and (act.harmfulToStudents.or act.otherRightsInfringement)
      (interventionGap.expected teacher act intervened,
       (responsible.expected p).and (trigger.and supported.not))⟩

theorem distinct_performance (p : Provider) (t : FactStatus) (x : Conduct) (did aid : FactStatus) :
    (incident.expected p t x did aid).1 = interventionGap.expected t x did ∧
    ((incident.expected p t x did aid).2 = .established ↔
      responsible.expected p = .established ∧
      (t = .established ∧ (x.harmfulToStudents = .established ∨
      x.otherRightsInfringement = .established)) ∧ aid = .negated) ∧
    ((incident.expected p t x did aid).2 = .negated ↔
      responsible.expected p = .negated ∨
      (t = .negated ∨ (x.harmfulToStudents = .negated ∧
      x.otherRightsInfringement = .negated)) ∨ aid = .established) := by
  simp only [incident, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem independent_evidence (p q : Provider) (t : FactStatus) (x : Conduct)
    (did otherDid aid otherAid : FactStatus) :
    (incident.expected p t x did aid).1 = (incident.expected q t x did otherAid).1 ∧
    (incident.expected p t x did aid).2 = (incident.expected p t x otherDid aid).2 :=
  And.intro rfl rfl

theorem school_cases :
    let p : Provider := ⟨.negated, .negated, .negated, .established, .negated, .established⟩
    let x : Conduct := ⟨.negated, .established⟩
    incident.expected p .established x .established .negated = (.negated, .established) ∧
    incident.expected p .established x .negated .established = (.established, .negated) ∧
    incident.expected p .established x .established .undetermined = (.negated, .undetermined) ∧
    incident.expected p .established ⟨.negated, .negated⟩ .negated .negated =
      (.negated, .negated) := ⟨rfl, rfl, rfl, rfl⟩

theorem duty_sources :
    let ref (i : String) : LawSource.Provision :=
      ⟨.registered "cn_04_020", "2009-08-27", ArticleId.ordinary 8, i⟩
    teacherDutiesClause.reading.source.provision :: [professionalGap.reading, workGap.reading, educationGap.reading,
      careGap.reading, interventionGap.reading, phenomenonGap.reading, developmentGap.reading].map
      (·.source.provision) =
      [ref "1", ref "1.1", ref "1.2", ref "1.3", ref "1.4", ref "1.5", ref "1.5", ref "1.6"] := rfl

-- 拼接含目的语的较长引文时需要展开字符串。
set_option maxRecDepth 4096 in
theorem support_sources :
    let ref (i : String) : LawSource.Provision :=
      ⟨.registered "cn_04_020", "2009-08-27", ArticleId.ordinary 9, i⟩
    [responsible.reading, safetyGap.reading, materialsGap.reading, creativeGap.reading,
      incident.reading].map (·.source.provision) =
      [ref "1", ref "1.1", ref "1.2", ref "1.3", ref "1.4"] ∧
    incident.reading.supporting.map (·.source.provision) =
      [ref "1", interventionGap.reading.source.provision] ∧
    institutionalActorClause.reading.source.provision = ref "1" ∧
    institutionalDutiesClause.quotation = "为保障教师完成教育教学任务，" ++ institutionalActorClause.quotation :=
  ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Administrative.Teachers.TeachingDutiesAndSupport
