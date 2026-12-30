import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 教师法第18、20条 师资培养、专业奖学金和社会实践保障
2009-08-27 修正并施行。2026-12-30 对照教育部公布文本和全国人大常委会关于修改部分法律的决定。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/tnull_1314.html
https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/200908/t20090801_444401.html

核实实际承担的培养或培训任务，任务对象“中小学教师”采用第40条第3项的定义。第20条另按第2条核实教师，不限于中小学教师。
-/

namespace CnLaw.Semantics.Administrative.Teachers.TeacherPreparationAndPractice
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive TeacherRule where
  | government
  | further
  | general
  | scholarship
  | practice
  deriving Repr, DecidableEq

@[legal_model] def governmentClause : LegalModel (List TeacherRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 18) "1"
       "各级人民政府和有关部门应当办好师范教育，并采取措施，鼓励优秀青年进入各级师范学校学习。"
     methods := [.literal]
     conclusion := "各级政府和有关部门应当办好师范教育，采取措施鼓励优秀青年进入各级师范学校学习。"
     scopeNote := "查措施及其指向，不由招生人数单独判断。" },
    [.government]⟩

@[legal_model] def governmentMapping : LegalModel.EnumerationMapping governmentClause :=
  governmentClause.mapSingleExplicit
    "各级人民政府和有关部门应当办好师范教育，并采取措施，鼓励优秀青年进入各级师范学校学习" [.government]

@[norm_projection] def governmentProjection :
    LegalModel.EnumerationProjection governmentClause :=
  governmentMapping.statement .duty "各级人民政府和有关部门"
    (decode := governmentMapping.decodeExact
      "办好师范教育，并采取措施，鼓励优秀青年进入各级师范学校学习"
      "各级人民政府和有关部门应当办好师范教育，并采取措施，鼓励优秀青年进入各级师范学校学习")
    (wrongActors := ["普通企业"])

@[legal_model] def furtherClause : LegalModel (List TeacherRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 18) "1"
       "各级教师进修学校承担培训中小学教师的任务。"
     methods := [.literal]
     conclusion := "各级教师进修学校承担中小学教师的培训任务。"
     scopeNote := "按本句核查培训，另查非师范学校的任务。" },
    [.further]⟩

@[legal_model] def furtherMapping : LegalModel.EnumerationMapping furtherClause :=
  furtherClause.mapSingleExplicit
    "各级教师进修学校承担培训中小学教师的任务" [.further]

@[norm_projection] def furtherProjection :
    LegalModel.EnumerationProjection furtherClause :=
  furtherMapping.statement .duty "各级教师进修学校"
    (decode := furtherMapping.decodeExact
      "承担培训中小学教师的任务"
      "各级教师进修学校承担培训中小学教师的任务")
    (wrongActors := ["学生个人"])

@[legal_model] def generalClause : LegalModel (List TeacherRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 18) "2"
       "非师范学校应当承担培养和培训中小学教师的任务。"
     methods := [.literal]
     conclusion := "非师范学校须承担中小学教师培养和培训任务。"
     scopeNote := "就任务承担情况核实，不将两种任务视为任选其一。" },
    [.general]⟩

@[legal_model] def generalMapping : LegalModel.EnumerationMapping generalClause :=
  generalClause.mapSingleExplicit
    "非师范学校应当承担培养和培训中小学教师的任务" [.general]

@[norm_projection] def generalProjection :
    LegalModel.EnumerationProjection generalClause :=
  generalMapping.statement .duty "非师范学校"
    (decode := generalMapping.decodeExact
      "承担培养和培训中小学教师的任务"
      "非师范学校应当承担培养和培训中小学教师的任务")
    (wrongActors := ["学生个人"])

@[legal_model] def scholarshipClause : LegalModel (List TeacherRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 18) "3"
       "各级师范学校学生享受专业奖学金。"
     methods := [.literal]
     conclusion := "各级师范学校学生享受专业奖学金。"
     scopeNote := "本款没有规定统一金额，不从一笔其他奖助款反推。" },
    [.scholarship]⟩

@[legal_model] def scholarshipMapping : LegalModel.EnumerationMapping scholarshipClause :=
  scholarshipClause.mapSingleExplicit
    "各级师范学校学生享受专业奖学金" [.scholarship]

@[norm_projection] def scholarshipProjection :
    LegalModel.EnumerationProjection scholarshipClause :=
  scholarshipMapping.statement .right "各级师范学校学生"
    (decode := scholarshipMapping.decodeExact
      "享受专业奖学金"
      "各级师范学校学生享受专业奖学金")
    (wrongActors := ["非学生的教职工"])

@[legal_model] def practiceClause : LegalModel (List TeacherRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_020", "2009-08-27"⟩ (ArticleId.ordinary 20) "1"
       "国家机关、企业事业单位和其他社会组织应当为教师的社会调查和社会实践提供方便，给予协助。"
     methods := [.literal]
     conclusion := "国家机关、企业事业单位和其他社会组织应为教师的社会调查和社会实践提供方便、给予协助。"
     scopeNote := "对同一活动、同一主体逐项核实，不从本条推出任意资料的调取权。" },
    [.practice]⟩

@[legal_model] def practiceMapping : LegalModel.EnumerationMapping practiceClause :=
  practiceClause.mapSingleExplicit
    "国家机关、企业事业单位和其他社会组织应当为教师的社会调查和社会实践提供方便，给予协助" [.practice]

@[norm_projection] def practiceProjection :
    LegalModel.EnumerationProjection practiceClause :=
  practiceMapping.statement .duty "国家机关、企业事业单位和其他社会组织"
    (decode := practiceMapping.decodeExact
      "为教师的社会调查和社会实践提供方便，给予协助"
      "国家机关、企业事业单位和其他社会组织应当为教师的社会调查和社会实践提供方便，给予协助")
    (wrongActors := ["个人消费者"])

example :
    [governmentClause.expected, furtherClause.expected, generalClause.expected,
     scholarshipClause.expected, practiceClause.expected].flatten =
     [.government, .further, .general, .scholarship, .practice] := rfl

/-! ## 第18条第1款 政府、有关部门和教师进修学校 -/

@[legal_model] structure PublicWork where
  government : FactStatus
  department : FactStatus
  teacherEducation : FactStatus
  measuresTaken : FactStatus
  encourageEntry : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def publicGap : LegalModel (PublicWork → FactStatus) :=
  ⟨{ source := governmentClause.reading.source
     methods := [.literal]
     conclusion := "对所查政府或有关部门，办好师范教育和采取有相应指向的鼓励措施都须核实。"
     scopeNote := "核查同一主体职责内的工作。措施是否鼓励优秀青年进入各级师范学校学习，不以最终报考人数代替。"
     externalFacts := ["该主体是否为人民政府、有关部门，是否办好师范教育，是否采取措施，措施是否指向鼓励优秀青年进入各级师范学校学习。"] },
    fun p => (p.government.or p.department).and
      (p.teacherEducation.and (p.measuresTaken.and p.encourageEntry)).not⟩

theorem public_gap_iff (p : PublicWork) :
    (publicGap.expected p = .established ↔
      (p.government = .established ∨ p.department = .established) ∧
      (p.teacherEducation = .negated ∨ p.measuresTaken = .negated ∨ p.encourageEntry = .negated)) ∧
    (publicGap.expected p = .negated ↔
      (p.government = .negated ∧ p.department = .negated) ∨
      (p.teacherEducation = .established ∧ p.measuresTaken = .established ∧
       p.encourageEntry = .established)) := by
  simp only [publicGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem encouragement_target :
    let p : PublicWork := ⟨.negated, .established, .established, .established, .undetermined⟩
    publicGap.expected p = .undetermined ∧
    publicGap.expected { p with encourageEntry := .negated } = .established ∧
    publicGap.expected { p with measuresTaken := .negated } = .established ∧
    publicGap.expected { p with encourageEntry := .established } = .negated := by decide

@[legal_model] def furtherGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := furtherClause.reading.source
     methods := [.literal]
     conclusion := "各级教师进修学校未承担培训中小学教师的任务，存在本句的缺口。"
     scopeNote := "判断学校是否承担任务，不由某位教师是否完成培训推定。"
     externalFacts := ["是否为教师进修学校、是否承担培训本法所指中小学教师的任务。"] },
    fun school training => school.and training.not⟩

theorem further_gap_iff (s t : FactStatus) :
    (furtherGap.expected s t = .established ↔ s = .established ∧ t = .negated) ∧
    (furtherGap.expected s t = .negated ↔ s = .negated ∨ t = .established) := by
  simp only [furtherGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第18条第2、3款 非师范学校的任务与师范学校学生的权利 -/

@[legal_model] def generalGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := generalClause.reading.source
     methods := [.literal]
     conclusion := "非师范学校未承担中小学教师的培养或培训任务，均有相应缺口。"
     scopeNote := "按任务对象和内容核实。培养对象不以已经任教为前提。参加培训不证明学校已承担培养任务。"
     externalFacts := ["是否为非师范学校、是否承担面向本法所指中小学教师的培养任务、是否承担相应培训任务。"] },
    fun other preparation training => other.and (preparation.and training).not⟩

theorem general_gap_iff (s p t : FactStatus) :
    (generalGap.expected s p t = .established ↔
      s = .established ∧ (p = .negated ∨ t = .negated)) ∧
    (generalGap.expected s p t = .negated ↔
      s = .negated ∨ (p = .established ∧ t = .established)) := by
  simp only [generalGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem training_without_preparation :
    furtherGap.expected .established .established = .negated ∧
    generalGap.expected .established .negated .established = .established ∧
    generalGap.expected .established .undetermined .established = .undetermined ∧
    generalGap.expected .established .established .negated = .established ∧
    generalGap.expected .negated .negated .negated = .negated := by decide

@[legal_model] def scholarshipRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := scholarshipClause.reading.source
     methods := [.literal]
     conclusion := "所查学校为师范学校且该人是该校学生，享有本款专业奖学金权利。"
     scopeNote := "身份必须对应同一所学校。本款权利不以成绩、承诺任教或已经收到款项为模型条件。"
     externalFacts := ["所查学校是否为各级师范学校之一、该人是否为该校学生。"] },
    fun normalSchool enrolled => normalSchool.and enrolled⟩

theorem scholarship_right_iff (s e : FactStatus) :
    (scholarshipRight.expected s e = .established ↔ s = .established ∧ e = .established) ∧
    (scholarshipRight.expected s e = .negated ↔ s = .negated ∨ e = .negated) := by
  simp only [scholarshipRight, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

theorem same_school :
    scholarshipRight.expected .established .established = .established ∧
    scholarshipRight.expected .established .undetermined = .undetermined ∧
    scholarshipRight.expected .established .negated = .negated ∧
    scholarshipRight.expected .negated .established = .negated := by decide

/-! ## 第20条 同一教师、同一活动与同一协助主体 -/

@[legal_model] structure Host where
  stateOrgan : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  socialOrganization : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def hostScope : LegalModel (Host → FactStatus) :=
  ⟨{ source := practiceClause.reading.source
     methods := [.literal]
     conclusion := "国家机关、企业、事业单位和其他社会组织分别属于本条主体。"
     scopeNote := "只核实本次所查主体身份。个人本身不因曾在企业任职而成为该企业。"
     externalFacts := ["同一主体是否属于国家机关、企业、事业单位或其他社会组织。"] },
    fun h => (h.stateOrgan.or h.enterprise).or (h.publicInstitution.or h.socialOrganization)⟩

theorem host_scope_iff (h : Host) :
    (hostScope.expected h = .established ↔
      (h.stateOrgan = .established ∨ h.enterprise = .established) ∨
      (h.publicInstitution = .established ∨ h.socialOrganization = .established)) ∧
    (hostScope.expected h = .negated ↔
      (h.stateOrgan = .negated ∧ h.enterprise = .negated) ∧
      (h.publicInstitution = .negated ∧ h.socialOrganization = .negated)) := by
  simp only [hostScope, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure Visit where
  teacher : FactStatus
  socialSurvey : FactStatus
  socialPractice : FactStatus
  facilitated : FactStatus
  assisted : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def practiceGap : LegalModel (Host → Visit → FactStatus) :=
  ⟨{ source := practiceClause.reading.source
     methods := [.literal]
     conclusion := "就教师的社会调查或社会实践，所查主体未提供方便或未给予协助均有缺口。"
     scopeNote := "限本主体应当配合的具体事项。核实支持措施的实际作用，一项举措可能兼有两种作用。"
     externalFacts := ["该人是否为本法所指教师，所查活动是否为社会调查、社会实践。所查主体身份。",
       "在具体事项依法应当配合的范围内，是否提供方便、是否给予协助。"] },
    fun h v => ((hostScope.expected h).and
      (v.teacher.and (v.socialSurvey.or v.socialPractice))).and (v.facilitated.and v.assisted).not⟩

theorem practice_gap_iff (h : Host) (v : Visit) :
    practiceGap.expected h v = .established ↔
      (hostScope.expected h = .established ∧ v.teacher = .established ∧
        (v.socialSurvey = .established ∨ v.socialPractice = .established)) ∧
      (v.facilitated = .negated ∨ v.assisted = .negated) := by
  simp only [practiceGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem practice_gap_excluded (h : Host) (v : Visit) :
    practiceGap.expected h v = .negated ↔
      (hostScope.expected h = .negated ∨ v.teacher = .negated ∨
        (v.socialSurvey = .negated ∧ v.socialPractice = .negated)) ∨
      (v.facilitated = .established ∧ v.assisted = .established) := by
  simp only [practiceGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem survey_at_enterprise :
    let h : Host := ⟨.negated, .established, .negated, .negated⟩
    let v : Visit := ⟨.established, .established, .negated, .established, .negated⟩
    practiceGap.expected h v = .established ∧
    practiceGap.expected h { v with assisted := .undetermined } = .undetermined ∧
    practiceGap.expected h { v with assisted := .established } = .negated ∧
    practiceGap.expected h { v with teacher := .negated } = .negated ∧
    practiceGap.expected h { v with socialSurvey := .negated } = .negated := by decide

theorem social_practice_boundaries :
    let v : Visit := ⟨.established, .negated, .established, .negated, .established⟩
    practiceGap.expected ⟨.negated, .negated, .negated, .established⟩ v = .established ∧
    practiceGap.expected ⟨.negated, .negated, .negated, .negated⟩ v = .negated ∧
    practiceGap.expected ⟨.negated, .negated, .undetermined, .negated⟩ v = .undetermined :=
  by decide

theorem preparation_practice_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_020", "2009-08-27", ArticleId.ordinary n, p⟩
    [governmentClause.reading, furtherClause.reading, generalClause.reading,
     scholarshipClause.reading, practiceClause.reading].map (·.source.provision) =
      [ref 18 "1", ref 18 "1", ref 18 "2", ref 18 "3", ref 20 "1"] := rfl

end CnLaw.Semantics.Administrative.Teachers.TeacherPreparationAndPractice
