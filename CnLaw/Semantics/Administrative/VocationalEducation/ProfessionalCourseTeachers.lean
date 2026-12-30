import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 职业教育法第46、47条 专业课教师与高技能人才参与
2022-04-20 修订，2022-05-01 施行。2026-12-30 对照教育部文本及主席令第一一二号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html
https://www.spp.gov.cn/spp/tt/202204/t20220420_554699.shtml

将制度、专业课教师的一般要求、特定人员的任教路径、按技术职称聘任、
学历要求的调整和参与培养分别核对。输入均限同一人、同一岗位及同一核查时点。
-/

namespace CnLaw.Semantics.Administrative.VocationalEducation.ProfessionalCourseTeachers
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive FacultyRule where
  | posts
  | practice
  | entry
  | engagement
  deriving Repr, DecidableEq

@[legal_model] def postsClause : LegalModel (List FacultyRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 46) "1"
       "国家建立健全符合职业教育特点和发展要求的职业学校教师岗位设置和职务（职称）评聘制度。"
     methods := [.literal]
     conclusion := "国家建立健全职业学校教师岗位设置和职务（职称）评聘制度。"
     scopeNote := "核对制度及其对职业教育特点和发展要求的适应性。" },
    [.posts]⟩

@[legal_model] def postsMapping : LegalModel.EnumerationMapping postsClause :=
  postsClause.mapSingleExplicit
    "国家建立健全符合职业教育特点和发展要求的职业学校教师岗位设置和职务（职称）评聘制度" [.posts]

@[norm_projection] def postsProjection :
    LegalModel.EnumerationProjection postsClause :=
  postsMapping.statement .duty "国家"
    (decode := postsMapping.decodeExact
      "建立健全符合职业教育特点和发展要求的职业学校教师岗位设置和职务（职称）评聘制度"
      "国家建立健全符合职业教育特点和发展要求的职业学校教师岗位设置和职务（职称）评聘制度")
    (wrongActors := ["职业学校"])

@[legal_model] def practiceClause : LegalModel (List FacultyRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 46) "2"
       "职业学校的专业课教师（含实习指导教师）应当具有一定年限的相应工作经历或者实践经验，达到相应的技术技能水平。"
     methods := [.literal]
     conclusion := "实习指导教师也要满足相应经历或经验以及技术技能水平要求。"
     scopeNote := "年限及其对两种经历的适用依外部标准认定，不自行填写具体数值。" },
    [.practice]⟩

@[legal_model] def practiceMapping : LegalModel.EnumerationMapping practiceClause :=
  practiceClause.mapSingleExplicit
    "职业学校的专业课教师（含实习指导教师）应当具有一定年限的相应工作经历或者实践经验，达到相应的技术技能水平" [.practice]

@[norm_projection] def practiceProjection :
    LegalModel.EnumerationProjection practiceClause :=
  practiceMapping.statement .duty "职业学校的专业课教师（含实习指导教师）"
    (decode := practiceMapping.decodeExact
      "应当具有一定年限的相应工作经历或者实践经验，达到相应的技术技能水平"
      "职业学校的专业课教师（含实习指导教师）应当具有一定年限的相应工作经历或者实践经验，达到相应的技术技能水平")
    (quantityConstraint := some "一定年限")
    (wrongActors := ["普通学校学生"])

@[legal_model] def entryClause : LegalModel (List FacultyRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 46) "3"
       "具备条件的企业、事业单位经营管理和专业技术人员，以及其他有专业知识或者特殊技能的人员，经教育教学能力培训合格的，可以担任职业学校的专职或者兼职专业课教师；取得教师资格的，可以根据其技术职称聘任为相应的教师职务。取得职业学校专业课教师资格可以视情况降低学历要求。"
     methods := [.literal]
     conclusion := "分查培训合格者任教、取得教师资格后按技术职称聘任及学历要求可能降低。"
     scopeNote := "抽取将全款并为一项。培训条件对应首段任教路径，不直接移作降低学历的条件。" },
    [.entry]⟩

@[legal_model] def entryMapping : LegalModel.EnumerationMapping entryClause :=
  entryClause.mapSingleExplicit
    "具备条件的企业、事业单位经营管理和专业技术人员，以及其他有专业知识或者特殊技能的人员，经教育教学能力培训合格的，可以担任职业学校的专职或者兼职专业课教师；取得教师资格的，可以根据其技术职称聘任为相应的教师职务。取得职业学校专业课教师资格可以视情况降低学历要求" [.entry]

@[norm_projection] def entryProjection :
    LegalModel.EnumerationProjection entryClause :=
  entryMapping.statement .permission "具备条件的企业、事业单位经营管理和专业技术人员，以及其他有专业知识或者特殊技能的人员"
    (decode := entryMapping.decodeExact
      "经教育教学能力培训合格的，可以担任职业学校的专职或者兼职专业课教师；取得教师资格的，可以根据其技术职称聘任为相应的教师职务。取得职业学校专业课教师资格可以视情况降低学历要求"
      "具备条件的企业、事业单位经营管理和专业技术人员，以及其他有专业知识或者特殊技能的人员，经教育教学能力培训合格的，可以担任职业学校的专职或者兼职专业课教师；取得教师资格的，可以根据其技术职称聘任为相应的教师职务。取得职业学校专业课教师资格可以视情况降低学历要求")
    (prerequisites := ["经教育教学能力培训合格"])
    (wrongActors := ["职业学校学生"])

@[legal_model] def engagementClause : LegalModel (List FacultyRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 47) "1"
       "国家鼓励职业学校聘请技能大师、劳动模范、能工巧匠、非物质文化遗产代表性传承人等高技能人才，通过担任专职或者兼职专业课教师、设立工作室等方式，参与人才培养、技术开发、技能传承等工作。"
     methods := [.literal]
     conclusion := "国家鼓励职业学校聘请高技能人才参与相关工作。"
     scopeNote := "投影沿用许可类抽取标签，原文为鼓励。列举开放，不能据此认定任职条件。" },
    [.engagement]⟩

@[legal_model] def engagementMapping : LegalModel.EnumerationMapping engagementClause :=
  engagementClause.mapSingleExplicit
    "国家鼓励职业学校聘请技能大师、劳动模范、能工巧匠、非物质文化遗产代表性传承人等高技能人才，通过担任专职或者兼职专业课教师、设立工作室等方式，参与人才培养、技术开发、技能传承等工作" [.engagement]

@[norm_projection] def engagementProjection :
    LegalModel.EnumerationProjection engagementClause :=
  engagementMapping.statement .permission "职业学校"
    (decode := engagementMapping.decodeExact
      "聘请技能大师、劳动模范、能工巧匠、非物质文化遗产代表性传承人等高技能人才，通过担任专职或者兼职专业课教师、设立工作室等方式，参与人才培养、技术开发、技能传承等工作"
      "国家鼓励职业学校聘请技能大师、劳动模范、能工巧匠、非物质文化遗产代表性传承人等高技能人才，通过担任专职或者兼职专业课教师、设立工作室等方式，参与人才培养、技术开发、技能传承等工作")
    (wrongActors := ["职业培训机构"])

example :
    [postsClause.expected, practiceClause.expected, entryClause.expected,
     engagementClause.expected].flatten =
     [.posts, .practice, .entry, .engagement] := rfl

/-! ## 第46条 岗位制度和专业课教师要求 -/

@[legal_model] def systemGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postsClause.reading.source
     methods := [.literal]
     conclusion := "国家的制度建设须覆盖岗位设置和职务评聘，并符合职业教育特点与发展要求。"
     scopeNote := "制度建设缺失不直接决定个人能否任教。"
     externalFacts := ["岗位设置制度、职务（职称）评聘制度是否健全，是否符合职业教育特点和发展要求。"] },
    fun postsReady evaluationReady fitsVocational meetsDevelopment =>
      (postsReady.and (evaluationReady.and (fitsVocational.and meetsDevelopment))).not⟩

theorem systems_required (p e v d : FactStatus) :
    (systemGap.expected p e v d = .established ↔
      p = .negated ∨ e = .negated ∨ v = .negated ∨ d = .negated) ∧
    (systemGap.expected p e v d = .negated ↔
      p = .established ∧ e = .established ∧ v = .established ∧ d = .established) := by
  simp only [systemGap, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.and_eq_established_iff, iff_self, and_self]

@[legal_model] structure Experience where
  qualifyingWork : FactStatus
  qualifyingPractice : FactStatus
  skillLevel : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def preparation : LegalModel (Experience → FactStatus) :=
  ⟨{ source := practiceClause.reading.source
     methods := [.literal]
     conclusion := "相应工作经历或实践经验具备其一，还须达到相应技术技能水平。"
     scopeNote := "各路径是否满足一定年限等适用条件由外部评价，不能仅凭做过相关工作即肯定。"
     externalFacts := ["相应工作经历、实践经验各自是否达标，以及相应技术技能水平。"] },
    fun e => (e.qualifyingWork.or e.qualifyingPractice).and e.skillLevel⟩

theorem preparation_iff (e : Experience) :
    (preparation.expected e = .established ↔
      (e.qualifyingWork = .established ∨ e.qualifyingPractice = .established) ∧
      e.skillLevel = .established) ∧
    (preparation.expected e = .negated ↔
      (e.qualifyingWork = .negated ∧ e.qualifyingPractice = .negated) ∨
      e.skillLevel = .negated) := by
  simp only [preparation, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def teachingGap : LegalModel (FactStatus → FactStatus → Experience → FactStatus) :=
  ⟨{ source := practiceClause.reading.source
     methods := [.literal]
     conclusion := "职业学校的专业课教师含实习指导教师，任一身份适用时审查经历与水平。"
     scopeNote := "两项身份均限定在职业学校，不将一般的工作室参与者推为专业课教师。"
     externalFacts := ["专业课任教、实习指导教师身份、相应工作经历或实践经验及技术技能水平。"] },
    fun course instructor e => (course.or instructor).and (preparation.expected e).not⟩

theorem teaching_gap_iff (c i : FactStatus) (e : Experience) :
    (teachingGap.expected c i e = .established ↔
      (c = .established ∨ i = .established) ∧ preparation.expected e = .negated) ∧
    (teachingGap.expected c i e = .negated ↔
      (c = .negated ∧ i = .negated) ∨ preparation.expected e = .established) := by
  simp only [teachingGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem practice_instructor :
    teachingGap.expected .undetermined .established
      ⟨.negated, .established, .established⟩ = .negated ∧
    teachingGap.expected .undetermined .established
      ⟨.negated, .established, .negated⟩ = .established ∧
    teachingGap.expected .undetermined .established
      ⟨.negated, .undetermined, .established⟩ = .undetermined := by decide

/-! ## 第46条第3款 特定人员、按职称聘任及学历条件 -/

@[legal_model] structure Candidate where
  eligibleManagement : FactStatus
  eligibleTechnical : FactStatus
  otherExpertise : FactStatus
  otherSpecialSkill : FactStatus
  trainingPassed : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def trainedCandidate : LegalModel (Candidate → FactStatus) :=
  ⟨{ source := entryClause.reading.source
     methods := [.literal]
     conclusion := "列明人员经教育教学能力培训合格，取得本款前段的任教依据。"
     scopeNote := "只判断本款前段，第二款的一般要求另查。"
     assumptions := ["前两项分别包括企事业单位、对应人员类别和具备条件的认定。"]
     externalFacts := ["经营管理或专业技术人员资格，其他人员的专业知识或特殊技能，培训合格情况。"] },
    fun c => (c.eligibleManagement.or (c.eligibleTechnical.or
      (c.otherExpertise.or c.otherSpecialSkill))).and c.trainingPassed⟩

theorem trained_candidate_iff (c : Candidate) :
    (trainedCandidate.expected c = .established ↔
      (c.eligibleManagement = .established ∨ c.eligibleTechnical = .established ∨
        c.otherExpertise = .established ∨ c.otherSpecialSkill = .established) ∧
      c.trainingPassed = .established) ∧
    (trainedCandidate.expected c = .negated ↔
      (c.eligibleManagement = .negated ∧ c.eligibleTechnical = .negated ∧
        c.otherExpertise = .negated ∧ c.otherSpecialSkill = .negated) ∨
      c.trainingPassed = .negated) := by
  simp only [trainedCandidate, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def courseRoute :
    LegalModel (Candidate → Experience → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := entryClause.reading.source
     methods := [.systematic]
     supporting := [⟨preparation.reading.source, .relatedProvision, "专业课教师的一般要求。"⟩]
     conclusion := "考察专职或兼职专业课任教时，同时核对人员与培训和第二款要求。"
     scopeNote := "限本条此路径，不确认聘用事实、证书取得或其他规定下的全部条件。"
     externalFacts := ["特定人员与培训、经历和技能水平、拟任职业学校专职或兼职专业课岗位。"] },
    fun c e fullTime partTime =>
      (fullTime.or partTime).and ((trainedCandidate.expected c).and (preparation.expected e))⟩

theorem course_route_iff (c : Candidate) (e : Experience) (full part : FactStatus) :
    (courseRoute.expected c e full part = .established ↔
      (full = .established ∨ part = .established) ∧ trainedCandidate.expected c = .established ∧
        preparation.expected e = .established) ∧
    (courseRoute.expected c e full part = .negated ↔
      (full = .negated ∧ part = .negated) ∨ trainedCandidate.expected c = .negated ∨
        preparation.expected e = .negated) := by
  simp only [courseRoute, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem part_time_still_requires_preparation :
    let c : Candidate := ⟨.negated, .negated, .negated, .established, .established⟩
    courseRoute.expected c ⟨.negated, .established, .established⟩
      .negated .established = .established ∧
    courseRoute.expected c ⟨.negated, .established, .negated⟩
      .negated .established = .negated ∧
    courseRoute.expected c ⟨.undetermined, .negated, .established⟩
      .negated .established = .undetermined := by decide

@[legal_model] def titleRoute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := entryClause.reading.source
     methods := [.literal]
     conclusion := "本句所指人员取得教师资格后，可根据技术职称聘任为相应教师职务。"
     scopeNote := "限按技术职称聘任的依据，不保证实际获聘。前段的人员指向及其他适用条件另行确认。"
     externalFacts := ["是否属于该句所指人员、已取得教师资格、技术职称与拟聘教师职务的对应关系。"] },
    fun withinReference qualified corresponding =>
      withinReference.and (qualified.and corresponding)⟩

theorem title_route_iff (r q t : FactStatus) :
    (titleRoute.expected r q t = .established ↔
      r = .established ∧ q = .established ∧ t = .established) ∧
    (titleRoute.expected r q t = .negated ↔
      r = .negated ∨ q = .negated ∨ t = .negated) := by
  simp only [titleRoute, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem distinct_credentials :
    let c : Candidate := ⟨.established, .negated, .negated, .negated, .established⟩
    courseRoute.expected c ⟨.established, .negated, .established⟩
      .established .negated = .established ∧
    titleRoute.expected .established .negated .established = .negated ∧
    titleRoute.expected .established .established .undetermined = .undetermined := by decide

@[legal_model] def educationDiscretion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := entryClause.reading.source
     methods := [.literal]
     conclusion := "取得职业学校专业课教师资格时，可以视情况降低学历要求。"
     scopeNote := "只判断能否考虑降低，不能推出已经降低或已经取得资格。"
     externalFacts := ["是否为该类资格认定、是否具有可考虑降低学历要求的情形。"] },
    fun courseCredential circumstances => courseCredential.and circumstances⟩

theorem discretion_iff (q c : FactStatus) :
    (educationDiscretion.expected q c = .established ↔ q = .established ∧ c = .established) ∧
    (educationDiscretion.expected q c = .negated ↔ q = .negated ∨ c = .negated) := by
  simp only [educationDiscretion, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

theorem no_automatic_qualification :
    educationDiscretion.expected .established .established = .established ∧
    titleRoute.expected .established .undetermined .established = .undetermined ∧
    titleRoute.expected .established .negated .established = .negated := by decide

/-! ## 第47条 鼓励的方式和工作均非封闭列举 -/

@[legal_model] structure Contribution where
  fullTimeCourse : FactStatus
  partTimeCourse : FactStatus
  studio : FactStatus
  otherForm : FactStatus
  talentTraining : FactStatus
  technologyDevelopment : FactStatus
  transferOfSkills : FactStatus
  otherWork : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def encouraged :
    LegalModel (FactStatus → FactStatus → Contribution → FactStatus) :=
  ⟨{ source := engagementClause.reading.source
     methods := [.literal]
     conclusion := "国家鼓励职业学校聘请高技能人才，以列明或其他适格方式参与相应工作。"
     scopeNote := "只判断是否落入鼓励范围，不代行教师资格认定或岗位聘任。"
     assumptions := ["高技能人才包括技能大师、劳动模范、能工巧匠、非物质文化遗产代表性传承人等。"]
     externalFacts := ["职业学校聘请事项、高技能人才身份、参与方式及工作内容，其他方式或工作须另认定。"] },
    fun engagement skilled p =>
      (engagement.and skilled).and
        ((p.fullTimeCourse.or (p.partTimeCourse.or (p.studio.or p.otherForm))).and
          (p.talentTraining.or (p.technologyDevelopment.or (p.transferOfSkills.or p.otherWork))))⟩

theorem encouraged_iff (i h : FactStatus) (p : Contribution) :
    encouraged.expected i h p = .established ↔
      (i = .established ∧ h = .established) ∧
      (p.fullTimeCourse = .established ∨ p.partTimeCourse = .established ∨
       p.studio = .established ∨ p.otherForm = .established) ∧
      (p.talentTraining = .established ∨ p.technologyDevelopment = .established ∨
       p.transferOfSkills = .established ∨ p.otherWork = .established) := by
  simp only [encouraged, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem encouragement_excluded (i h : FactStatus) (p : Contribution) :
    encouraged.expected i h p = .negated ↔
      (i = .negated ∨ h = .negated) ∨
      (p.fullTimeCourse = .negated ∧ p.partTimeCourse = .negated ∧
       p.studio = .negated ∧ p.otherForm = .negated) ∨
      (p.talentTraining = .negated ∧ p.technologyDevelopment = .negated ∧
       p.transferOfSkills = .negated ∧ p.otherWork = .negated) := by
  simp only [encouraged, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem open_examples :
    encouraged.expected .established .established
      ⟨.negated, .negated, .negated, .established,
       .negated, .negated, .negated, .established⟩ = .established ∧
    encouraged.expected .established .established
      ⟨.negated, .negated, .negated, .undetermined,
       .negated, .negated, .negated, .established⟩ = .undetermined := by decide

theorem studio_not_teaching :
    let c : Candidate := ⟨.negated, .negated, .negated, .established, .negated⟩
    courseRoute.expected c ⟨.negated, .established, .established⟩
      .negated .established = .negated ∧
    encouraged.expected .established .established
      ⟨.negated, .negated, .established, .negated,
       .negated, .negated, .established, .negated⟩ = .established := by decide

theorem vocational_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_029", "2022-04-20", ArticleId.ordinary n, p⟩
    [postsClause.reading, practiceClause.reading, entryClause.reading, engagementClause.reading].map
      (·.source.provision) = [ref 46 "1", ref 46 "2", ref 46 "3", ref 47 "1"] ∧
    courseRoute.reading.supporting.map (·.source.provision) = [ref 46 "2"] := And.intro rfl rfl

end CnLaw.Semantics.Administrative.VocationalEducation.ProfessionalCourseTeachers
