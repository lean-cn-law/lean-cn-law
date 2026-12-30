import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 学前教育法第37、38条 任教资格与园长任职
2024-11-08 通过，2025-06-01 施行。2026-12-30 核对市场监管总局和教育部公布文本。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html

对同一人分别核实任教路径、园长任职条件、任用与备案、岗位培训。
第37条后段允许任教，其对第38条第2款的意义需要独立解释。
-/

namespace CnLaw.Semantics.Administrative.Preschool.TeachingAndPrincipalQualifications
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive StaffRule where
  | certificate
  | alternative
  | appointment
  | requirements
  | rankSystem
  | postTraining
  deriving Repr, DecidableEq

@[legal_model] def certificateClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 37) "1"
       "担任幼儿园教师应当取得幼儿园教师资格"
     methods := [.literal]
     conclusion := "通常须取得幼儿园教师资格。"
     scopeNote := "这里只对照通常资格，另有第37条后段的任教路径。" },
    [.certificate]⟩

@[legal_model] def certificateMapping : LegalModel.EnumerationMapping certificateClause :=
  certificateClause.mapSingleExplicit
    "担任幼儿园教师应当取得幼儿园教师资格" [.certificate]

@[norm_projection] def certificateProjection :
    LegalModel.EnumerationProjection certificateClause :=
  certificateMapping.statement .duty "担任幼儿园教师的人员"
    (decode := certificateMapping.decodeExact
      "应当取得幼儿园教师资格"
      "担任幼儿园教师应当取得幼儿园教师资格")
    (prerequisites := ["担任幼儿园教师"])
    (wrongActors := ["幼儿园园长"])

@[legal_model] def alternativeClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 37) "1"
       "已取得其他教师资格并经县级以上地方人民政府教育行政部门组织的学前教育专业培训合格的，可以在幼儿园任教。"
     methods := [.literal]
     conclusion := "持其他教师资格者按规定经专业培训合格可以在幼儿园任教。"
     scopeNote := "只确认本条任教依据，不能据此改写证书种类。" },
    [.alternative]⟩

@[legal_model] def alternativeMapping : LegalModel.EnumerationMapping alternativeClause :=
  alternativeClause.mapSingleExplicit
    "已取得其他教师资格并经县级以上地方人民政府教育行政部门组织的学前教育专业培训合格的，可以在幼儿园任教" [.alternative]

@[norm_projection] def alternativeProjection :
    LegalModel.EnumerationProjection alternativeClause :=
  alternativeMapping.statement .permission "已取得其他教师资格并经培训合格的人员"
    (decode := alternativeMapping.decodeExact
      "可以在幼儿园任教"
      "已取得其他教师资格并经县级以上地方人民政府教育行政部门组织的学前教育专业培训合格的，可以在幼儿园任教")
    (prerequisites := ["已取得其他教师资格", "经县级以上地方人民政府教育行政部门组织的学前教育专业培训合格"])
    (wrongActors := ["幼儿园园长"])

@[legal_model] def appointmentClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 38) "1"
       "幼儿园园长由其举办者或者决策机构依法任命或者聘任，并报县级人民政府教育行政部门备案。"
     methods := [.literal]
     conclusion := "依法任命或聘任园长，并向县级人民政府教育行政部门备案。"
     scopeNote := "只核对形成程序和备案，不推断备案的效力。" },
    [.appointment]⟩

@[legal_model] def appointmentMapping : LegalModel.EnumerationMapping appointmentClause :=
  appointmentClause.mapSingleExplicit
    "幼儿园园长由其举办者或者决策机构依法任命或者聘任，并报县级人民政府教育行政部门备案" [.appointment]

@[norm_projection] def appointmentProjection :
    LegalModel.EnumerationProjection appointmentClause :=
  appointmentMapping.statement .procedure "幼儿园举办者或者决策机构"
    (decode := appointmentMapping.decodeExact
      "依法任命或者聘任幼儿园园长，并报县级人民政府教育行政部门备案"
      "幼儿园园长由其举办者或者决策机构依法任命或者聘任，并报县级人民政府教育行政部门备案")
    (prerequisites := ["任命或聘任幼儿园园长"])
    (wrongActors := ["幼儿园教师"])

@[legal_model] def requirementsClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 38) "2"
       "幼儿园园长应当具有本法第三十七条规定的教师资格、大学专科以上学历、五年以上幼儿园教师或者幼儿园管理工作经历。"
     methods := [.literal]
     conclusion := "园长的教师资格、学历、工作经历三项要求须同时核实。"
     scopeNote := "仅对照本款，第三十七条的衔接另作判断。" },
    [.requirements]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirementsClause :=
  requirementsClause.mapSingleExplicit
    "幼儿园园长应当具有本法第三十七条规定的教师资格、大学专科以上学历、五年以上幼儿园教师或者幼儿园管理工作经历" [.requirements]

@[norm_projection] def requirementsProjection :
    LegalModel.EnumerationProjection requirementsClause :=
  requirementsMapping.statement .duty "幼儿园园长"
    (decode := requirementsMapping.decodeExact
      "应当具有本法第三十七条规定的教师资格、大学专科以上学历、五年以上幼儿园教师或者幼儿园管理工作经历"
      "幼儿园园长应当具有本法第三十七条规定的教师资格、大学专科以上学历、五年以上幼儿园教师或者幼儿园管理工作经历")
    (prerequisites := ["担任幼儿园园长"])
    (quantityConstraint := some "大学专科以上学历；五年以上幼儿园教师或者幼儿园管理工作经历")
    (wrongActors := ["幼儿园举办者"])

@[legal_model] def rankSystemClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 38) "3"
       "国家推行幼儿园园长职级制。"
     methods := [.literal]
     conclusion := "国家推行幼儿园园长职级制。"
     scopeNote := "国家推行的制度与园长个人的岗位培训义务分开。" },
    [.rankSystem]⟩

@[legal_model] def rankSystemMapping : LegalModel.EnumerationMapping rankSystemClause :=
  rankSystemClause.mapSingleExplicit
    "国家推行幼儿园园长职级制" [.rankSystem]

@[norm_projection] def rankSystemProjection :
    LegalModel.EnumerationProjection rankSystemClause :=
  rankSystemMapping.statement .other "国家"
    (decode := rankSystemMapping.decodeExact
      "推行幼儿园园长职级制"
      "国家推行幼儿园园长职级制")
    (wrongActors := ["幼儿园教师"])

@[legal_model] def postTrainingClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 38) "3"
       "幼儿园园长应当参加县级以上地方人民政府教育行政部门组织的园长岗位培训。"
     methods := [.literal]
     conclusion := "园长应参加法定机关组织的园长岗位培训。"
     scopeNote := "这里核对参加，不添加本句未写明的合格条件。" },
    [.postTraining]⟩

@[legal_model] def postTrainingMapping : LegalModel.EnumerationMapping postTrainingClause :=
  postTrainingClause.mapSingleExplicit
    "幼儿园园长应当参加县级以上地方人民政府教育行政部门组织的园长岗位培训" [.postTraining]

@[norm_projection] def postTrainingProjection :
    LegalModel.EnumerationProjection postTrainingClause :=
  postTrainingMapping.statement .duty "幼儿园园长"
    (decode := postTrainingMapping.decodeExact
      "应当参加县级以上地方人民政府教育行政部门组织的园长岗位培训"
      "幼儿园园长应当参加县级以上地方人民政府教育行政部门组织的园长岗位培训")
    (prerequisites := ["担任幼儿园园长"])
    (wrongActors := ["幼儿园举办者"])

example :
    [certificateClause.expected, alternativeClause.expected, appointmentClause.expected,
     requirementsClause.expected, rankSystemClause.expected, postTrainingClause.expected].flatten =
      [.certificate, .alternative, .appointment, .requirements, .rankSystem, .postTraining] := rfl

/-! ## 任教和园长任职条件 -/

@[legal_model] structure Course where
  localEducationAuthority : FactStatus
  atLeastCounty : FactStatus
  preschoolCourse : FactStatus
  passed : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def courseTest : LegalModel (Course → FactStatus) :=
  ⟨{ source := alternativeClause.reading.source
     methods := [.literal]
     conclusion := "核实县级以上地方人民政府教育行政部门组织的学前教育专业培训合格。"
     scopeNote := "只核对一次培训，不据此直接认定任教资格。"
     assumptions := ["机关、级别、课程和合格结论均属同一次培训。"]
     externalFacts := ["地方人民政府教育行政部门组织、层级、培训类别和合格结论。"] },
    fun c => c.localEducationAuthority.and (c.atLeastCounty.and (c.preschoolCourse.and c.passed))⟩

theorem course_requirements (c : Course) :
    (courseTest.expected c = .established ↔
      c.localEducationAuthority = .established ∧ c.atLeastCounty = .established ∧
      c.preschoolCourse = .established ∧ c.passed = .established) ∧
    (courseTest.expected c = .negated ↔
      c.localEducationAuthority = .negated ∨ c.atLeastCounty = .negated ∨
      c.preschoolCourse = .negated ∨ c.passed = .negated) := by
  simp only [courseTest, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

@[legal_model] structure TeachingRecord where
  kindergartenCertificate : FactStatus
  otherCertificate : FactStatus
  courses : List Course
  coursesComplete : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def trainedRoute : LegalModel (TeachingRecord → FactStatus) :=
  ⟨{ source := alternativeClause.reading.source
     methods := [.literal]
     conclusion := "其他教师资格和至少一次规定的专业培训合格共同构成另一任教依据。"
     scopeNote := "其他教师资格已排除时本路径排除。否则以培训均不符合为由排除须调查完备。"
     assumptions := ["只取该人员的培训，未查到材料不直接视为没有培训。"]
     externalFacts := ["其他教师资格、逐次培训事实和调查完备性。"] },
    fun t =>
      let courses := FactStatus.any (t.courses.map courseTest.expected)
      t.otherCertificate.and (courses.or (t.coursesComplete.not.and .undetermined))⟩

theorem training_tests (t : TeachingRecord) :
    (trainedRoute.expected t = .established ↔
      t.otherCertificate = .established ∧
      ∃ c ∈ t.courses, courseTest.expected c = .established) ∧
    (trainedRoute.expected t = .negated ↔
      t.otherCertificate = .negated ∨
      (∀ c ∈ t.courses, courseTest.expected c = .negated) ∧
      t.coursesComplete = .established) := by
  simp [trainedRoute, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.any_eq_negated_iff, FactStatus.any_eq_established_iff]

theorem no_splicing :
    let a : Course := ⟨.established, .established, .established, .negated⟩
    let b : Course := ⟨.established, .negated, .established, .established⟩
    let c : Course := ⟨.established, .established, .established, .established⟩
    trainedRoute.expected ⟨.negated, .established, [a, b], .established⟩ = .negated ∧
    trainedRoute.expected ⟨.negated, .established, [a, b], .undetermined⟩ = .undetermined ∧
    trainedRoute.expected ⟨.negated, .established, [a, b, c], .negated⟩ = .established :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def teaching : LegalModel (TeachingRecord → FactStatus) :=
  ⟨{ source := certificateClause.reading.source
     methods := [.systematic]
     supporting := [⟨trainedRoute.reading.source, .relatedProvision, "经培训合格的任教依据。"⟩]
     conclusion := "幼儿园教师资格或第37条后段的任教依据成立，即可通过本条核查。"
     scopeNote := "不处理其他任职限制，也不认定取得幼儿园教师资格证书。"
     assumptions := ["对同一人核对两条路径。"]
     externalFacts := ["幼儿园教师资格、其他教师资格和专业培训事实。"] },
    fun t => t.kindergartenCertificate.or (trainedRoute.expected t)⟩

theorem teaching_alternatives (t : TeachingRecord) :
    (teaching.expected t = .established ↔
      t.kindergartenCertificate = .established ∨ trainedRoute.expected t = .established) ∧
    (teaching.expected t = .negated ↔
      t.kindergartenCertificate = .negated ∧ trainedRoute.expected t = .negated) := by
  simp only [teaching, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 记录表示可单独评价的完整经历。年数是已经核定的完整年数。 -/
@[legal_model] structure Service where
  kindergartenTeaching : FactStatus
  kindergartenManagement : FactStatus
  fullYears : Option Nat
  deriving Repr, DecidableEq

@[legal_model] def serviceTest : LegalModel (Service → FactStatus) :=
  ⟨{ source := requirementsClause.reading.source
     methods := [.literal]
     conclusion := "幼儿园教师或者幼儿园管理工作经历须满五年。"
     scopeNote := "不自动相加分段经历，不以普通学校经历代替幼儿园经历。"
     assumptions := ["计年、合并和去重由外部依适用口径核定。年数未知时不按零年处理。"]
     externalFacts := ["整段经历所属工作类别及认可的完整年数。"] },
    fun s =>
      let duration := match s.fullYears with
        | none => FactStatus.undetermined
        | some years => FactStatus.ofBool (decide (5 ≤ years))
      (s.kindergartenTeaching.or s.kindergartenManagement).and duration⟩

theorem five_years (t m : FactStatus) (years : Nat) :
    (serviceTest.expected ⟨t, m, some years⟩ = .established ↔
      (t = .established ∨ m = .established) ∧ 5 ≤ years) ∧
    (serviceTest.expected ⟨t, m, some years⟩ = .negated ↔
      (t = .negated ∧ m = .negated) ∨ years < 5) := by
  simp [serviceTest, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff]

theorem service_boundaries :
    serviceTest.expected ⟨.established, .negated, some 4⟩ = .negated ∧
    serviceTest.expected ⟨.negated, .established, some 5⟩ = .established ∧
    serviceTest.expected ⟨.negated, .negated, some 6⟩ = .negated ∧
    serviceTest.expected ⟨.established, .negated, none⟩ = .undetermined :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def experience : LegalModel (List Service → FactStatus → FactStatus) :=
  ⟨{ source := requirementsClause.reading.source
     methods := [.literal]
     conclusion := "有一份满足年限与类别的完整经历即可，排除则须调查完备且逐份排除。"
     scopeNote := "调查是否完备仅控制否定结论，不是额外任职条件。"
     assumptions := ["仍待认定的合并经历须保留在记录中，或将调查完备性记为待核。"]
     externalFacts := ["各份经历的类别、年限及调查完备性。"] },
    fun records complete =>
      (FactStatus.any (records.map serviceTest.expected)).or (complete.not.and .undetermined)⟩

theorem experience_witness (records : List Service) (complete : FactStatus) :
    experience.expected records complete = .established ↔
      ∃ s ∈ records, serviceTest.expected s = .established := by
  simp [experience, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.any_eq_established_iff]

theorem experience_excluded (records : List Service) (complete : FactStatus) :
    experience.expected records complete = .negated ↔
      (∀ s ∈ records, serviceTest.expected s = .negated) ∧ complete = .established := by
  simp [experience, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.any_eq_negated_iff]

/-- acceptsTrainingRoute 是对第38条转引范围的外部解释。待核时不替解释者选择。 -/
@[legal_model] def principal :
    LegalModel (TeachingRecord → FactStatus → FactStatus → List Service → FactStatus → FactStatus) :=
  ⟨{ source := requirementsClause.reading.source
     methods := [.systematic]
     supporting := [⟨teaching.reading.source, .relatedProvision, "通常教师资格。"⟩,
                    ⟨trainedRoute.reading.source, .relatedProvision, "任教许可的转引范围待核。"⟩]
     conclusion := "园长须满足教师资格、大学专科以上学历及五年以上法定经历。"
     scopeNote := "其他教师资格加培训合格可否满足转引，须由适用解释确定。"
     assumptions := ["转引范围的两种取值用于比较，不表示已有权威解释。"]
     externalFacts := ["任教记录、转引范围、学历、工作经历和调查完备性。"] },
    fun t acceptsTrainingRoute college records complete =>
      let credential := t.kindergartenCertificate.or
        ((trainedRoute.expected t).and acceptsTrainingRoute)
      credential.and (college.and (experience.expected records complete))⟩

theorem principal_test (t : TeachingRecord) (a c : FactStatus) (xs : List Service) (done : FactStatus) :
    (principal.expected t a c xs done = .established ↔
      (t.kindergartenCertificate = .established ∨
       (trainedRoute.expected t = .established ∧ a = .established)) ∧
      c = .established ∧ experience.expected xs done = .established) ∧
    (principal.expected t a c xs done = .negated ↔
      (t.kindergartenCertificate = .negated ∧
       (trainedRoute.expected t = .negated ∨ a = .negated)) ∨
      c = .negated ∨ experience.expected xs done = .negated) := by
  simp only [principal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem principal_implies_teaching (t : TeachingRecord) (a c : FactStatus)
    (xs : List Service) (done : FactStatus) (h : principal.expected t a c xs done = .established) :
    teaching.expected t = .established := by
  rw [(teaching_alternatives t).1]
  exact ((principal_test t a c xs done).1.mp h).1.imp_right And.left

theorem reference_boundary :
    let t : TeachingRecord :=
      ⟨.negated, .established, [⟨.established, .established, .established, .established⟩], .established⟩
    let xs : List Service := [⟨.negated, .established, some 5⟩]
    teaching.expected t = .established ∧
    principal.expected t .undetermined .established xs .established = .undetermined ∧
    principal.expected t .established .established xs .established = .established ∧
    principal.expected t .negated .established xs .established = .negated ∧
    principal.expected t .established .negated xs .established = .negated :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 任用程序、备案和岗位培训 -/

@[legal_model] structure Selection where
  organizer : FactStatus
  decisionBody : FactStatus
  appointed : FactStatus
  engaged : FactStatus
  lawful : FactStatus
  filed : FactStatus
  countyEducationAuthority : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def process : LegalModel (Selection → FactStatus × FactStatus) :=
  ⟨{ source := appointmentClause.reading.source
     methods := [.literal]
     conclusion := "举办者或决策机构依法任命或聘任，另查有无报县级人民政府教育行政部门备案。"
     scopeNote := "两项分别返回符合情况，不把备案当作事前审批。"
     assumptions := ["同一幼儿园、同一位园长和同一次任用。依法指任用行为本身。"]
     externalFacts := ["实施主体、任命或聘任、行为合法性、报备事实及接收机关。"] },
    fun s =>
      ((s.organizer.or s.decisionBody).and ((s.appointed.or s.engaged).and s.lawful),
       s.filed.and s.countyEducationAuthority)⟩

theorem appointment_test (s : Selection) :
    ((process.expected s).1 = .established ↔
      (s.organizer = .established ∨ s.decisionBody = .established) ∧
      (s.appointed = .established ∨ s.engaged = .established) ∧ s.lawful = .established) ∧
    ((process.expected s).2 = .established ↔
      s.filed = .established ∧ s.countyEducationAuthority = .established) := by
  simp only [process, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    iff_self, and_self]

theorem filing_separate :
    process.expected ⟨.established, .negated, .negated, .established, .established,
      .established, .negated⟩ = (.established, .negated) ∧
    process.expected ⟨.negated, .negated, .established, .negated, .established,
      .established, .established⟩ = (.negated, .established) ∧
    process.expected ⟨.negated, .established, .established, .negated, .undetermined,
      .negated, .undetermined⟩ = (.undetermined, .negated) := ⟨rfl, rfl, rfl⟩

@[legal_model] structure PostCourse where
  localEducationAuthority : FactStatus
  atLeastCounty : FactStatus
  principalCourse : FactStatus
  attended : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def attendedPostCourse : LegalModel (PostCourse → FactStatus) :=
  ⟨{ source := postTrainingClause.reading.source
     methods := [.literal]
     conclusion := "核对参加法定机关组织的园长岗位培训的事实。"
     scopeNote := "本句要求参加，不能将第37条的培训合格条件移用到这里。"
     assumptions := ["全部事实属于同一次岗位培训。"]
     externalFacts := ["组织机关性质和级别、岗位培训性质及参加事实。"] },
    fun p => p.localEducationAuthority.and (p.atLeastCounty.and (p.principalCourse.and p.attended))⟩

theorem post_course (p : PostCourse) :
    (attendedPostCourse.expected p = .established ↔
      p.localEducationAuthority = .established ∧ p.atLeastCounty = .established ∧
      p.principalCourse = .established ∧ p.attended = .established) ∧
    (attendedPostCourse.expected p = .negated ↔
      p.localEducationAuthority = .negated ∨ p.atLeastCounty = .negated ∨
      p.principalCourse = .negated ∨ p.attended = .negated) := by
  simp only [attendedPostCourse, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

@[legal_model] def postTrainingGap :
    LegalModel (FactStatus → List PostCourse → FactStatus → FactStatus) :=
  ⟨{ source := postTrainingClause.reading.source
     methods := [.literal]
     conclusion := "园长应参加县级以上地方人民政府教育行政部门组织的园长岗位培训。"
     scopeNote := "单次培训不合要求不等于未参加过符合要求的培训。职级制不作个人义务。"
     assumptions := ["只在需要检验是否已履行时核对，不设本条没有规定的期限。"]
     externalFacts := ["园长身份、逐次岗位培训及参加事实、调查完备性。"] },
    fun director courses complete =>
      let attended := FactStatus.any (courses.map attendedPostCourse.expected)
      director.and (attended.or (complete.not.and .undetermined)).not⟩

theorem post_training (d : FactStatus) (xs : List PostCourse) (done : FactStatus) :
    (postTrainingGap.expected d xs done = .established ↔
      d = .established ∧ (∀ p ∈ xs, attendedPostCourse.expected p = .negated) ∧
      done = .established) ∧
    (postTrainingGap.expected d xs done = .negated ↔
      d = .negated ∨ ∃ p ∈ xs, attendedPostCourse.expected p = .established) := by
  simp [postTrainingGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.any_eq_established_iff, FactStatus.any_eq_negated_iff]

theorem staff_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_080", "2024-11-08", ArticleId.ordinary n, p⟩
    [certificateClause.reading, alternativeClause.reading, appointmentClause.reading,
     requirementsClause.reading, rankSystemClause.reading, postTrainingClause.reading].map
      (·.source.provision) =
      [ref 37 "1", ref 37 "1", ref 38 "1", ref 38 "2", ref 38 "3", ref 38 "3"] ∧
    principal.reading.supporting.map (·.source.provision) =
      [ref 37 "1", ref 37 "1"] := And.intro rfl rfl

end CnLaw.Semantics.Administrative.Preschool.TeachingAndPrincipalQualifications
