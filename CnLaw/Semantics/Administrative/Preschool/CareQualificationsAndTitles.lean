import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 学前教育法第39、40条 保育、卫生保健岗位与教师和医护职称
2024-11-08 通过，2025-06-01 施行。2026-12-30 核对国家市场监督管理总局、教育部法律全文。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html

每次核对同一幼儿园内的同一任职或评审事项。任职条件、职称系列、组织评审与评审结果分开。
-/

namespace CnLaw.Semantics.Administrative.Preschool.CareQualificationsAndTitles
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive StaffRule where
  | childcare
  | healthTeam
  | license
  | healthAide
  | otherStaff
  | ranks
  | standard
  | clinical
  deriving Repr, DecidableEq

@[legal_model] def childcareClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 39) "1"
       "保育员应当具有国家规定的学历，并经过幼儿保育职业培训。"
     methods := [.literal]
     conclusion := "保育员须有国家规定的学历并经过幼儿保育职业培训。"
     scopeNote := "不以卫生保健专业知识培训代替保育职业培训。" },
    [.childcare]⟩

@[legal_model] def childcareMapping : LegalModel.EnumerationMapping childcareClause :=
  childcareClause.mapSingleExplicit
    "保育员应当具有国家规定的学历，并经过幼儿保育职业培训" [.childcare]

@[norm_projection] def childcareProjection :
    LegalModel.EnumerationProjection childcareClause :=
  childcareMapping.statement .duty "保育员"
    (decode := childcareMapping.decodeExact
      "应当具有国家规定的学历，并经过幼儿保育职业培训"
      "保育员应当具有国家规定的学历，并经过幼儿保育职业培训")
    (prerequisites := ["担任保育员"])
    (wrongActors := ["保健员"])

@[legal_model] def healthTeamClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 39) "2"
       "卫生保健人员包括医师、护士和保健员"
     methods := [.literal]
     conclusion := "医师、护士和保健员属于本款列明的卫生保健人员。"
     scopeNote := "核对人员类别，不从中推导每所园必须同时配备这些岗位。" },
    [.healthTeam]⟩

@[legal_model] def healthTeamMapping : LegalModel.EnumerationMapping healthTeamClause :=
  healthTeamClause.mapSingleExplicit
    "卫生保健人员包括医师、护士和保健员" [.healthTeam]

@[norm_projection] def healthTeamProjection :
    LegalModel.EnumerationProjection healthTeamClause :=
  healthTeamMapping.statement .composition "卫生保健人员"
    (decode := healthTeamMapping.decodeExact
      "包括医师、护士和保健员"
      "卫生保健人员包括医师、护士和保健员")
    (wrongActors := ["幼儿园教师"])

@[legal_model] def licenseClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 39) "2"
       "医师、护士应当取得相应执业资格"
     methods := [.literal]
     conclusion := "医师、护士须有各自相应的执业资格。"
     scopeNote := "不得将医师与护士的资格相互替代。" },
    [.license]⟩

@[legal_model] def licenseMapping : LegalModel.EnumerationMapping licenseClause :=
  licenseClause.mapSingleExplicit
    "医师、护士应当取得相应执业资格" [.license]

@[norm_projection] def licenseProjection :
    LegalModel.EnumerationProjection licenseClause :=
  licenseMapping.statement .duty "医师、护士"
    (decode := licenseMapping.decodeExact
      "应当取得相应执业资格"
      "医师、护士应当取得相应执业资格")
    (prerequisites := ["担任幼儿园卫生保健人员中的医师或护士"])
    (wrongActors := ["保育员"])

@[legal_model] def healthAideClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 39) "2"
       "保健员应当具有国家规定的学历，并经过卫生保健专业知识培训。"
     methods := [.literal]
     conclusion := "保健员须有国家规定的学历并经过卫生保健专业知识培训。"
     scopeNote := "不以幼儿保育职业培训替代本项培训。" },
    [.healthAide]⟩

@[legal_model] def healthAideMapping : LegalModel.EnumerationMapping healthAideClause :=
  healthAideClause.mapSingleExplicit
    "保健员应当具有国家规定的学历，并经过卫生保健专业知识培训" [.healthAide]

@[norm_projection] def healthAideProjection :
    LegalModel.EnumerationProjection healthAideClause :=
  healthAideMapping.statement .duty "保健员"
    (decode := healthAideMapping.decodeExact
      "应当具有国家规定的学历，并经过卫生保健专业知识培训"
      "保健员应当具有国家规定的学历，并经过卫生保健专业知识培训")
    (prerequisites := ["担任幼儿园卫生保健人员中的保健员"])
    (wrongActors := ["保育员"])

@[legal_model] def otherStaffClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 39) "3"
       "幼儿园其他工作人员的任职资格条件，按照有关规定执行。"
     methods := [.literal]
     conclusion := "其他工作人员的任职资格按有关规定核对。"
     scopeNote := "不直接套用前列岗位要求。" },
    [.otherStaff]⟩

@[legal_model] def otherStaffMapping : LegalModel.EnumerationMapping otherStaffClause :=
  otherStaffClause.mapSingleExplicit
    "幼儿园其他工作人员的任职资格条件，按照有关规定执行" [.otherStaff]

@[norm_projection] def otherStaffProjection :
    LegalModel.EnumerationProjection otherStaffClause :=
  otherStaffMapping.statement .other "幼儿园其他工作人员"
    (decode := otherStaffMapping.decodeExact
      "任职资格条件按照有关规定执行"
      "幼儿园其他工作人员的任职资格条件，按照有关规定执行")
    (wrongActors := ["幼儿园园长"])

@[legal_model] def ranksClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 40) "1"
       "幼儿园教师职务（职称）分为初级、中级和高级。"
     methods := [.literal]
     conclusion := "幼儿园教师职务（职称）按初级、中级和高级分类。"
     scopeNote := "仅检查法定层级，具体岗位或子等级另行判断。" },
    [.ranks]⟩

@[legal_model] def ranksMapping : LegalModel.EnumerationMapping ranksClause :=
  ranksClause.mapSingleExplicit
    "幼儿园教师职务（职称）分为初级、中级和高级" [.ranks]

@[norm_projection] def ranksProjection :
    LegalModel.EnumerationProjection ranksClause :=
  ranksMapping.statement .composition "幼儿园教师职务（职称）"
    (decode := ranksMapping.decodeExact
      "分为初级、中级和高级"
      "幼儿园教师职务（职称）分为初级、中级和高级")
    (wrongActors := ["幼儿园保育员"])

@[legal_model] def standardClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 40) "2"
       "幼儿园教师职务（职称）评审标准应当符合学前教育的专业特点和要求。"
     methods := [.literal]
     conclusion := "教师职称评审标准须符合学前教育的专业特点和要求。"
     scopeNote := "不推导个人评审结果。" },
    [.standard]⟩

@[legal_model] def standardMapping : LegalModel.EnumerationMapping standardClause :=
  standardClause.mapSingleExplicit
    "幼儿园教师职务（职称）评审标准应当符合学前教育的专业特点和要求" [.standard]

@[norm_projection] def standardProjection :
    LegalModel.EnumerationProjection standardClause :=
  standardMapping.statement .duty "幼儿园教师职务（职称）评审标准"
    (decode := standardMapping.decodeExact
      "应当符合学前教育的专业特点和要求"
      "幼儿园教师职务（职称）评审标准应当符合学前教育的专业特点和要求")
    (wrongActors := ["卫生专业技术人员职称评审标准"])

@[legal_model] def clinicalClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2024-11-08"⟩ (ArticleId.ordinary 40) "3"
       "幼儿园卫生保健人员中的医师、护士纳入卫生专业技术人员职称系列，由人力资源社会保障、卫生健康行政部门组织评审。"
     methods := [.literal]
     conclusion := "医师、护士纳入卫生专业技术人员职称系列，由人力资源社会保障、卫生健康行政部门组织评审。"
     scopeNote := "不将保健员仅因属于卫生保健人员纳入本款。" },
    [.clinical]⟩

@[legal_model] def clinicalMapping : LegalModel.EnumerationMapping clinicalClause :=
  clinicalClause.mapSingleExplicit
    "幼儿园卫生保健人员中的医师、护士纳入卫生专业技术人员职称系列，由人力资源社会保障、卫生健康行政部门组织评审" [.clinical]

@[norm_projection] def clinicalProjection :
    LegalModel.EnumerationProjection clinicalClause :=
  clinicalMapping.statement .procedure "人力资源社会保障、卫生健康行政部门"
    (decode := clinicalMapping.decodeExact
      "组织评审幼儿园卫生保健人员中的医师、护士的卫生专业技术人员职称"
      "幼儿园卫生保健人员中的医师、护士纳入卫生专业技术人员职称系列，由人力资源社会保障、卫生健康行政部门组织评审")
    (prerequisites := ["幼儿园卫生保健人员中的医师、护士"])
    (wrongActors := ["幼儿园单独评审"])

example :
    [childcareClause.expected, healthTeamClause.expected, licenseClause.expected,
     healthAideClause.expected, otherStaffClause.expected, ranksClause.expected,
     standardClause.expected, clinicalClause.expected].flatten =
     [.childcare, .healthTeam, .license, .healthAide, .otherStaff,
     .ranks, .standard, .clinical] := rfl

/-! ## 第39条 岗位、学历、培训与执业资格 -/

@[legal_model] structure TrainingFile where
  childcareEducation : FactStatus
  childcareCourse : FactStatus
  healthEducation : FactStatus
  healthCourse : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def childcareGap : LegalModel (FactStatus → TrainingFile → FactStatus) :=
  ⟨{ source := childcareClause.reading.source
     methods := [.literal]
     conclusion := "保育员学历未达到国家规定或未经过幼儿保育职业培训，有任职条件缺口。"
     scopeNote := "只检查该岗位的学历和培训，不能把保健员培训直接计作保育培训。"
     externalFacts := ["是否担任保育员、学历是否符合该岗位国家规定、是否经过幼儿保育职业培训。"] },
    fun role f => role.and (f.childcareEducation.and f.childcareCourse).not⟩

theorem childcare_gap_iff (r : FactStatus) (f : TrainingFile) :
    (childcareGap.expected r f = .established ↔ r = .established ∧
      (f.childcareEducation = .negated ∨ f.childcareCourse = .negated)) ∧
    (childcareGap.expected r f = .negated ↔ r = .negated ∨
      (f.childcareEducation = .established ∧ f.childcareCourse = .established)) := by
  simp only [childcareGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure HealthPosts where
  physician : FactStatus
  nurse : FactStatus
  aide : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def listedPost : LegalModel (HealthPosts → FactStatus) :=
  ⟨{ source := healthTeamClause.reading.source
     methods := [.literal]
     conclusion := "幼儿园医师、护士、保健员均属于列明的卫生保健人员。"
     scopeNote := "仅判断是否为明列岗位，未列入不等于不得从事其他工作。"
     externalFacts := ["此人在幼儿园是否任医师、护士、保健员。"] },
    fun p => p.physician.or (p.nurse.or p.aide)⟩

theorem listed_post_iff (p : HealthPosts) :
    (listedPost.expected p = .established ↔
      p.physician = .established ∨ p.nurse = .established ∨ p.aide = .established) ∧
    (listedPost.expected p = .negated ↔
      p.physician = .negated ∧ p.nurse = .negated ∧ p.aide = .negated) := by
  simp only [listedPost, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def licenseGap :
    LegalModel (HealthPosts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := licenseClause.reading.source
     methods := [.literal]
     conclusion := "医师缺相应医师执业资格，或护士缺相应护士执业资格，均有执业资格缺口。"
     scopeNote := "按岗核对，不把持有任一种资格一概视为满足。"
     externalFacts := ["幼儿园卫生保健岗位、相应医师执业资格、相应护士执业资格。"] },
    fun p medical nursing =>
      (p.physician.and medical.not).or (p.nurse.and nursing.not)⟩

theorem license_gap_iff (p : HealthPosts) (m n : FactStatus) :
    licenseGap.expected p m n = .established ↔
      (p.physician = .established ∧ m = .negated) ∨
      (p.nurse = .established ∧ n = .negated) := by
  simp only [licenseGap, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem license_gap_excluded (p : HealthPosts) (m n : FactStatus) :
    licenseGap.expected p m n = .negated ↔
      (p.physician = .negated ∨ m = .established) ∧
      (p.nurse = .negated ∨ n = .established) := by
  simp only [licenseGap, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem cannot_swap_licenses :
    licenseGap.expected ⟨.established, .negated, .negated⟩ .negated .established = .established ∧
    licenseGap.expected ⟨.negated, .established, .negated⟩ .established .negated = .established ∧
    licenseGap.expected ⟨.negated, .established, .negated⟩ .established .undetermined =
      .undetermined := by decide

@[legal_model] def aideGap : LegalModel (HealthPosts → TrainingFile → FactStatus) :=
  ⟨{ source := healthAideClause.reading.source
     methods := [.literal]
     conclusion := "保健员学历未达到国家规定或未经过卫生保健专业知识培训，有任职条件缺口。"
     scopeNote := "独立判断该项培训，不从保育员的培训记录推断。"
     externalFacts := ["是否担任保健员、学历是否符合该岗位国家规定、是否经过卫生保健专业知识培训。"] },
    fun p f => p.aide.and (f.healthEducation.and f.healthCourse).not⟩

theorem aide_gap_iff (p : HealthPosts) (f : TrainingFile) :
    (aideGap.expected p f = .established ↔ p.aide = .established ∧
      (f.healthEducation = .negated ∨ f.healthCourse = .negated)) ∧
    (aideGap.expected p f = .negated ↔ p.aide = .negated ∨
      (f.healthEducation = .established ∧ f.healthCourse = .established)) := by
  simp only [aideGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem different_training :
    let f : TrainingFile := ⟨.established, .established, .established, .negated⟩
    let a : HealthPosts := ⟨.negated, .negated, .established⟩
    childcareGap.expected .established f = .negated ∧
    aideGap.expected a f = .established ∧
    aideGap.expected a { f with healthCourse := .undetermined } = .undetermined ∧
    childcareGap.expected .established
      ⟨.established, .negated, .established, .established⟩ = .established := by decide

@[legal_model] def referralGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := otherStaffClause.reading.source
     methods := [.literal]
     conclusion := "幼儿园其他工作人员的资格是否符合要求，须按适用的有关规定确定。"
     scopeNote := "只接受按所适用规定核实的结果。尚未查明规定或符合情况时保留待核。"
     externalFacts := ["是否属于其他工作人员、按有关规定核实的该岗位任职资格符合情况。"] },
    fun other meetsRules => other.and meetsRules.not⟩

theorem referral_gap_iff (o m : FactStatus) :
    (referralGap.expected o m = .established ↔ o = .established ∧ m = .negated) ∧
    (referralGap.expected o m = .negated ↔ o = .negated ∨ m = .established) := by
  simp only [referralGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第40条 教师职称与医护人员职称 -/

@[legal_model] structure GradeRecord where
  junior : FactStatus
  intermediate : FactStatus
  senior : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def teacherGrade : LegalModel (FactStatus → GradeRecord → FactStatus) :=
  ⟨{ source := ranksClause.reading.source
     methods := [.literal]
     conclusion := "幼儿园教师职务（职称）的法定层级为初级、中级和高级。"
     scopeNote := "只核所查职称是否属于列明层级。输入的具体等级归属须先核实，不用来决定个人晋升。"
     externalFacts := ["是否在核查幼儿园教师职务或职称，归于初级、中级或高级的情况。"] },
    fun teacher g => teacher.and (g.junior.or (g.intermediate.or g.senior))⟩

theorem teacher_grade_iff (t : FactStatus) (g : GradeRecord) :
    (teacherGrade.expected t g = .established ↔ t = .established ∧
      (g.junior = .established ∨ g.intermediate = .established ∨ g.senior = .established)) ∧
    (teacherGrade.expected t g = .negated ↔ t = .negated ∨
      (g.junior = .negated ∧ g.intermediate = .negated ∧ g.senior = .negated)) := by
  simp only [teacherGrade, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def standardGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := standardClause.reading.source
     methods := [.literal]
     conclusion := "幼儿园教师职称评审标准未符合学前教育的专业特点或要求，存在标准缺口。"
     scopeNote := "核查标准本身，不查评审对象的个人资格。"
     externalFacts := ["是否为幼儿园教师职务职称评审标准、是否符合学前教育的专业特点和要求。"] },
    fun standard features requirements => standard.and (features.and requirements).not⟩

theorem standard_gap_iff (s f r : FactStatus) :
    (standardGap.expected s f r = .established ↔
      s = .established ∧ (f = .negated ∨ r = .negated)) ∧
    (standardGap.expected s f r = .negated ↔
      s = .negated ∨ (f = .established ∧ r = .established)) := by
  simp only [standardGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def clinicalScope : LegalModel (HealthPosts → FactStatus) :=
  ⟨{ source := clinicalClause.reading.source
     supporting := [⟨healthTeamClause.reading.source, .relatedProvision, "对照卫生保健人员的列举。"⟩]
     methods := [.literal]
     conclusion := "幼儿园卫生保健人员中的医师、护士纳入卫生专业技术人员职称系列。"
     scopeNote := "仅有保健员身份不足以适用本款。"
     externalFacts := ["在幼儿园卫生保健人员中担任医师、护士的情况。"] },
    fun p => p.physician.or p.nurse⟩

theorem clinical_scope_iff (p : HealthPosts) :
    (clinicalScope.expected p = .established ↔
      p.physician = .established ∨ p.nurse = .established) ∧
    (clinicalScope.expected p = .negated ↔
      p.physician = .negated ∧ p.nurse = .negated) := by
  simp only [clinicalScope, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

theorem clinical_subset (p : HealthPosts) (h : clinicalScope.expected p = .established) :
    listedPost.expected p = .established := by
  apply (listed_post_iff p).1.mpr
  exact ((clinical_scope_iff p).1.mp h).imp_right Or.inl

@[legal_model] structure Review where
  healthSeries : FactStatus
  humanResources : FactStatus
  healthAuthority : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def reviewGap : LegalModel (HealthPosts → Review → FactStatus) :=
  ⟨{ source := clinicalClause.reading.source
     methods := [.literal]
     conclusion := "本款医师、护士的职称系列归入及人力资源社会保障、卫生健康行政部门的组织评审职责分别核对。"
     scopeNote := "对已进入评审程序的事项，核查各部门按职责参与组织的情况，不额外要求同场评审或指定签署方式。"
     externalFacts := ["卫生保健岗位、是否归入卫生专业技术人员职称系列、两个部门是否分别履行组织评审职责。"] },
    fun p r => (clinicalScope.expected p).and
      (r.healthSeries.and (r.humanResources.and r.healthAuthority)).not⟩

theorem review_gap_iff (p : HealthPosts) (r : Review) :
    (reviewGap.expected p r = .established ↔ clinicalScope.expected p = .established ∧
      (r.healthSeries = .negated ∨ r.humanResources = .negated ∨ r.healthAuthority = .negated)) ∧
    (reviewGap.expected p r = .negated ↔ clinicalScope.expected p = .negated ∨
      (r.healthSeries = .established ∧ r.humanResources = .established ∧
       r.healthAuthority = .established)) := by
  simp only [reviewGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem aide_outside_clinical :
    let p : HealthPosts := ⟨.negated, .negated, .established⟩
    listedPost.expected p = .established ∧ clinicalScope.expected p = .negated ∧
    licenseGap.expected p .negated .negated = .negated ∧
    reviewGap.expected p ⟨.negated, .negated, .negated⟩ = .negated ∧
    clinicalScope.expected { p with nurse := .undetermined } = .undetermined := by decide

theorem review_not_licensure :
    let p : HealthPosts := ⟨.negated, .established, .negated⟩
    licenseGap.expected p .negated .established = .negated ∧
    reviewGap.expected p ⟨.established, .established, .negated⟩ = .established ∧
    reviewGap.expected p ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    referralGap.expected .established .undetermined = .undetermined := by decide

theorem care_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_080", "2024-11-08", ArticleId.ordinary n, p⟩
    [childcareClause.reading, healthTeamClause.reading, licenseClause.reading,
      healthAideClause.reading, otherStaffClause.reading, ranksClause.reading,
      standardClause.reading, clinicalClause.reading].map (·.source.provision) =
      [ref 39 "1", ref 39 "2", ref 39 "2", ref 39 "2", ref 39 "3",
       ref 40 "1", ref 40 "2", ref 40 "3"] ∧
    clinicalScope.reading.supporting.map (·.source.provision) = [ref 39 "2"] := And.intro rfl rfl

end CnLaw.Semantics.Administrative.Preschool.CareQualificationsAndTitles
