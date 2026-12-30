import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 职业教育法第45、48条 教师实践岗位与教职工配备
2022-04-20 修订，2022-05-01 施行。2026-12-30 核对教育部公布文本、主席令第一一二号及第69条。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html
https://www.12371.cn/2022/04/20/ARTI1650457211505786.shtml

两处“一定比例”分别涉及企业岗位与公办职业学校教职工人员规模，是否达到适用要求须另核，不设统一数值。
-/

namespace CnLaw.Semantics.Administrative.VocationalEducation.TeacherPracticeAndStaffing
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive StaffRule where
  | system
  | measures
  | placement
  | national
  | regional
  | staff
  deriving Repr, DecidableEq

@[legal_model] def systemClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 45) "1"
       "国家建立健全职业教育教师培养培训体系。"
     methods := [.literal]
     conclusion := "国家建立健全职业教育教师培养培训体系。"
     scopeNote := "体系建立与健全分别查证。" },
    [.system]⟩

@[legal_model] def systemMapping : LegalModel.EnumerationMapping systemClause :=
  systemClause.mapSingleExplicit
    "国家建立健全职业教育教师培养培训体系" [.system]

@[norm_projection] def systemProjection :
    LegalModel.EnumerationProjection systemClause :=
  systemMapping.statement .duty "国家"
    (decode := systemMapping.decodeExact
      "建立健全职业教育教师培养培训体系"
      "国家建立健全职业教育教师培养培训体系")
    (wrongActors := ["学校个人教师"])

@[legal_model] def measuresClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 45) "2"
       "各级人民政府应当采取措施，加强职业教育教师专业化培养培训，鼓励设立专门的职业教育师范院校，支持高等学校设立相关专业，培养职业教育教师；鼓励行业组织、企业共同参与职业教育教师培养培训。"
     methods := [.literal]
     conclusion := "各级人民政府加强师资专业化培养培训，鼓励设专门师范院校，支持高校设专业培养师资，鼓励行业组织与企业共同参与培养培训。"
     scopeNote := "对鼓励支持查具体措施，不以办学结果代替。" },
    [.measures]⟩

@[legal_model] def measuresMapping : LegalModel.EnumerationMapping measuresClause :=
  measuresClause.mapSingleExplicit
    "各级人民政府应当采取措施，加强职业教育教师专业化培养培训，鼓励设立专门的职业教育师范院校，支持高等学校设立相关专业，培养职业教育教师；鼓励行业组织、企业共同参与职业教育教师培养培训" [.measures]

@[norm_projection] def measuresProjection :
    LegalModel.EnumerationProjection measuresClause :=
  measuresMapping.statement .duty "各级人民政府"
    (decode := measuresMapping.decodeExact
      "采取措施，加强职业教育教师专业化培养培训，鼓励设立专门的职业教育师范院校，支持高等学校设立相关专业，培养职业教育教师；鼓励行业组织、企业共同参与职业教育教师培养培训"
      "各级人民政府应当采取措施，加强职业教育教师专业化培养培训，鼓励设立专门的职业教育师范院校，支持高等学校设立相关专业，培养职业教育教师；鼓励行业组织、企业共同参与职业教育教师培养培训")
    (wrongActors := ["学生个人"])

@[legal_model] def placementClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 45) "3"
       "产教融合型企业、规模以上企业应当安排一定比例的岗位，接纳职业学校、职业培训机构教师实践。"
     methods := [.literal]
     conclusion := "产教融合型企业、规模以上企业应安排一定比例的岗位接纳职业学校、职业培训机构教师实践。"
     scopeNote := "查教师实践岗位及接纳情况，不套用学生实习规则。" },
    [.placement]⟩

@[legal_model] def placementMapping : LegalModel.EnumerationMapping placementClause :=
  placementClause.mapSingleExplicit
    "产教融合型企业、规模以上企业应当安排一定比例的岗位，接纳职业学校、职业培训机构教师实践" [.placement]

@[norm_projection] def placementProjection :
    LegalModel.EnumerationProjection placementClause :=
  placementMapping.statement .duty "产教融合型企业、规模以上企业"
    (decode := placementMapping.decodeExact
      "安排一定比例的岗位，接纳职业学校、职业培训机构教师实践"
      "产教融合型企业、规模以上企业应当安排一定比例的岗位，接纳职业学校、职业培训机构教师实践")
    (quantityConstraint := some "一定比例的岗位")
    (wrongActors := ["普通学生"])

@[legal_model] def nationalClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 48) "1"
       "国家制定职业学校教职工配备基本标准。"
     methods := [.literal]
     conclusion := "国家制定职业学校教职工配备基本标准。"
     scopeNote := "不据此推定已经制定地区标准。" },
    [.national]⟩

@[legal_model] def nationalMapping : LegalModel.EnumerationMapping nationalClause :=
  nationalClause.mapSingleExplicit
    "国家制定职业学校教职工配备基本标准" [.national]

@[norm_projection] def nationalProjection :
    LegalModel.EnumerationProjection nationalClause :=
  nationalMapping.statement .duty "国家"
    (decode := nationalMapping.decodeExact
      "制定职业学校教职工配备基本标准"
      "国家制定职业学校教职工配备基本标准")
    (wrongActors := ["单所学校"])

@[legal_model] def regionalClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 48) "1"
       "省、自治区、直辖市应当根据基本标准，制定本地区职业学校教职工配备标准。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市应当根据基本标准制定本地区职业学校教职工配备标准。"
     scopeNote := "查是否制定及是否以基本标准为依据。" },
    [.regional]⟩

@[legal_model] def regionalMapping : LegalModel.EnumerationMapping regionalClause :=
  regionalClause.mapSingleExplicit
    "省、自治区、直辖市应当根据基本标准，制定本地区职业学校教职工配备标准" [.regional]

@[norm_projection] def regionalProjection :
    LegalModel.EnumerationProjection regionalClause :=
  regionalMapping.statement .duty "省、自治区、直辖市"
    (decode := regionalMapping.decodeExact
      "根据基本标准，制定本地区职业学校教职工配备标准"
      "省、自治区、直辖市应当根据基本标准，制定本地区职业学校教职工配备标准")
    (wrongActors := ["乡人民政府"])

@[legal_model] def staffClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_029", "2022-04-20"⟩ (ArticleId.ordinary 48) "2"
       "县级以上地方人民政府应当根据教职工配备标准、办学规模等，确定公办职业学校教职工人员规模，其中一定比例可以用于支持职业学校面向社会公开招聘专业技术人员、技能人才担任专职或者兼职教师。"
     methods := [.literal]
     conclusion := "县级以上地方政府根据配备标准和办学规模等确定公办职业学校教职工人员规模，其中一定比例可用于支持特定的公开招聘。"
     scopeNote := "确定规模是义务。支持公开招聘是许可，不设强制使用比例。" },
    [.staff]⟩

@[legal_model] def staffMapping : LegalModel.EnumerationMapping staffClause :=
  staffClause.mapSingleExplicit
    "县级以上地方人民政府应当根据教职工配备标准、办学规模等，确定公办职业学校教职工人员规模，其中一定比例可以用于支持职业学校面向社会公开招聘专业技术人员、技能人才担任专职或者兼职教师" [.staff]

@[norm_projection] def staffProjection :
    LegalModel.EnumerationProjection staffClause :=
  staffMapping.statement .duty "县级以上地方人民政府"
    (decode := staffMapping.decodeExact
      "根据教职工配备标准、办学规模等，确定公办职业学校教职工人员规模，其中一定比例可以用于支持职业学校面向社会公开招聘专业技术人员、技能人才担任专职或者兼职教师"
      "县级以上地方人民政府应当根据教职工配备标准、办学规模等，确定公办职业学校教职工人员规模，其中一定比例可以用于支持职业学校面向社会公开招聘专业技术人员、技能人才担任专职或者兼职教师")
    (quantityConstraint := some "一定比例")
    (wrongActors := ["乡人民政府"])

example :
    [systemClause.expected, measuresClause.expected, placementClause.expected,
     nationalClause.expected, regionalClause.expected, staffClause.expected].flatten =
     [.system, .measures, .placement, .national, .regional,
     .staff] := rfl

/-! ## 第45条 体系建设、培养培训措施及企业实践 -/

@[legal_model] def systemGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := systemClause.reading.source
     methods := [.literal]
     conclusion := "国家层面的职业教育教师培养培训体系须建立并健全。"
     scopeNote := "核实整体体系，不能仅从一次培训推定。"
     externalFacts := ["是否国家主体、培养培训体系是否建立、是否健全。"] },
    fun state created sound => state.and (created.and sound).not⟩

theorem system_gap_iff (s c d : FactStatus) :
    (systemGap.expected s c d = .established ↔ s = .established ∧
      (c = .negated ∨ d = .negated)) ∧
    (systemGap.expected s c d = .negated ↔ s = .negated ∨
      (c = .established ∧ d = .established)) := by
  simp only [systemGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Measures where
  professionalPreparation : FactStatus
  professionalTraining : FactStatus
  encourageColleges : FactStatus
  supportPrograms : FactStatus
  jointParticipation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def measuresGap : LegalModel (FactStatus → Measures → FactStatus) :=
  ⟨{ source := measuresClause.reading.source
     methods := [.literal]
     conclusion := "政府加强专业化培养培训、鼓励设立专门院校、支持高校设置相关专业培养教师和鼓励共同参与的措施都须查明。"
     scopeNote := "以同一政府职责内的措施为准，不从行业组织或企业是否最终参加反推。"
     externalFacts := ["是否为人民政府，是否采取措施分别加强职业教育教师专业化培养、培训。",
       "是否鼓励设立专门的职业教育师范院校，支持高等学校设相关专业培养职业教育教师，鼓励行业组织、企业共同参与培养培训。"] },
    fun gov m => gov.and ((m.professionalPreparation.and m.professionalTraining).and
      (m.encourageColleges.and (m.supportPrograms.and m.jointParticipation))).not⟩

theorem measures_gap_iff (g : FactStatus) (m : Measures) :
    measuresGap.expected g m = .established ↔ g = .established ∧
      ((m.professionalPreparation = .negated ∨ m.professionalTraining = .negated) ∨
       m.encourageColleges = .negated ∨ m.supportPrograms = .negated ∨
       m.jointParticipation = .negated) := by
  simp only [measuresGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem measures_gap_excluded (g : FactStatus) (m : Measures) :
    measuresGap.expected g m = .negated ↔ g = .negated ∨
      ((m.professionalPreparation = .established ∧ m.professionalTraining = .established) ∧
       m.encourageColleges = .established ∧ m.supportPrograms = .established ∧
       m.jointParticipation = .established) := by
  simp only [measuresGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem system_and_measures :
    systemGap.expected .established .established .established = .negated ∧
    measuresGap.expected .established
      ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    systemGap.expected .established .established .undetermined = .undetermined := by decide

@[legal_model] structure Placement where
  integratedEnterprise : FactStatus
  aboveScale : FactStatus
  requiredShare : FactStatus
  teacherAccess : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def placementGap : LegalModel (Placement → FactStatus) :=
  ⟨{ source := placementClause.reading.source
     methods := [.literal]
     conclusion := "产教融合型企业或规模以上企业未按要求安排一定比例的岗位，或未履行教师实践接纳要求，有本款缺口。"
     scopeNote := "查同一企业、同一期间内的岗位和接纳安排。不以接纳实习学生或教师实际到岗人数替代履行判断。"
     externalFacts := ["是否为产教融合型企业、规模以上企业，所安排的教师实践岗位是否符合一定比例的要求。",
       "对职业学校、职业培训机构教师的实践接纳要求是否履行。没有申请时也须另核安排，不能只看参加人数。"] },
    fun p => (p.integratedEnterprise.or p.aboveScale).and (p.requiredShare.and p.teacherAccess).not⟩

theorem placement_gap_iff (p : Placement) :
    (placementGap.expected p = .established ↔
      (p.integratedEnterprise = .established ∨ p.aboveScale = .established) ∧
      (p.requiredShare = .negated ∨ p.teacherAccess = .negated)) ∧
    (placementGap.expected p = .negated ↔
      (p.integratedEnterprise = .negated ∧ p.aboveScale = .negated) ∨
      (p.requiredShare = .established ∧ p.teacherAccess = .established)) := by
  simp only [placementGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem places_and_access :
    placementGap.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    placementGap.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    placementGap.expected ⟨.negated, .established, .undetermined, .established⟩ = .undetermined ∧
    placementGap.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated := by decide

/-! ## 第48条第1款 基本标准和地区标准 -/

@[legal_model] def nationalGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := nationalClause.reading.source
     methods := [.literal]
     conclusion := "国家未制定职业学校教职工配备基本标准，有本句缺口。"
     scopeNote := "只查基本标准，不代替地区层面工作。"
     externalFacts := ["国家主体，职业学校教职工配备基本标准是否制定。"] },
    fun state basic => state.and basic.not⟩

theorem national_gap_iff (s b : FactStatus) :
    (nationalGap.expected s b = .established ↔ s = .established ∧ b = .negated) ∧
    (nationalGap.expected s b = .negated ↔ s = .negated ∨ b = .established) := by
  simp only [nationalGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def regionalGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regionalClause.reading.source
     methods := [.literal]
     conclusion := "省、自治区、直辖市应制定本地区标准并以国家基本标准为依据。"
     scopeNote := "地区文件存在不证明其以基本标准为依据。"
     externalFacts := ["是否为省、自治区、直辖市，是否已制定本地区配备标准，是否根据国家基本标准制定。"] },
    fun province adopted basedOnBasic => province.and (adopted.and basedOnBasic).not⟩

theorem regional_gap_iff (r a b : FactStatus) :
    (regionalGap.expected r a b = .established ↔ r = .established ∧
      (a = .negated ∨ b = .negated)) ∧
    (regionalGap.expected r a b = .negated ↔ r = .negated ∨
      (a = .established ∧ b = .established)) := by
  simp only [regionalGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem two_levels_of_standards :
    nationalGap.expected .established .established = .negated ∧
    regionalGap.expected .established .established .negated = .established ∧
    regionalGap.expected .established .established .undetermined = .undetermined := by decide

/-! ## 第48条第2款 核定人员规模与支持招聘的用途 -/

@[legal_model] structure Staffing where
  localAuthority : FactStatus
  publicVocational : FactStatus
  sizeDetermined : FactStatus
  staffingStandard : FactStatus
  schoolScale : FactStatus
  otherFactors : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def staffingGap : LegalModel (Staffing → FactStatus) :=
  ⟨{ source := staffClause.reading.source
     methods := [.literal]
     conclusion := "县级以上地方政府须根据配备标准、办学规模等确定公办职业学校教职工人员规模。"
     scopeNote := "核实本次确定规模的依据，其他应考虑因素经查不适用才视为满足。"
     externalFacts := ["是否为县级以上地方政府、对象是否为公办职业学校、是否确定教职工人员规模。",
       "是否根据教职工配备标准、办学规模和其他适用因素作出本次决定。"] },
    fun s => (s.localAuthority.and s.publicVocational).and
      (s.sizeDetermined.and (s.staffingStandard.and (s.schoolScale.and s.otherFactors))).not⟩

theorem staffing_gap_iff (s : Staffing) :
    (staffingGap.expected s = .established ↔
      (s.localAuthority = .established ∧ s.publicVocational = .established) ∧
      (s.sizeDetermined = .negated ∨ s.staffingStandard = .negated ∨
       s.schoolScale = .negated ∨ s.otherFactors = .negated)) ∧
    (staffingGap.expected s = .negated ↔
      (s.localAuthority = .negated ∨ s.publicVocational = .negated) ∨
      (s.sizeDetermined = .established ∧ s.staffingStandard = .established ∧
       s.schoolScale = .established ∧ s.otherFactors = .established)) := by
  simp only [staffingGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Recruitment where
  publicStaffShare : FactStatus
  publicRecruitment : FactStatus
  professional : FactStatus
  skilled : FactStatus
  fullTimeTeacher : FactStatus
  partTimeTeacher : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def recruitmentUse : LegalModel (Recruitment → FactStatus) :=
  ⟨{ source := staffClause.reading.source
     methods := [.literal]
     conclusion := "公办职业学校教职工人员规模中的一定比例，可以用于支持学校面向社会公开招聘专业技术人员、技能人才担任专职或兼职教师。"
     scopeNote := "只核实具体拟议用途是否属于本款许可，不要求必须使用，也不据此判断个人任教资格。"
     externalFacts := ["所用份额是否属于该公办职业学校教职工人员规模中可用的一定比例、是否支持该校面向社会公开招聘。",
       "同一人是否为专业技术人员或技能人才、拟任岗位是否为专职或兼职教师。"] },
    fun r => (r.publicStaffShare.and r.publicRecruitment).and
      ((r.professional.or r.skilled).and (r.fullTimeTeacher.or r.partTimeTeacher))⟩

theorem recruitment_use_iff (r : Recruitment) :
    (recruitmentUse.expected r = .established ↔
      (r.publicStaffShare = .established ∧ r.publicRecruitment = .established) ∧
      (r.professional = .established ∨ r.skilled = .established) ∧
      (r.fullTimeTeacher = .established ∨ r.partTimeTeacher = .established)) ∧
    (recruitmentUse.expected r = .negated ↔
      (r.publicStaffShare = .negated ∨ r.publicRecruitment = .negated) ∨
      (r.professional = .negated ∧ r.skilled = .negated) ∨
      (r.fullTimeTeacher = .negated ∧ r.partTimeTeacher = .negated)) := by
  simp only [recruitmentUse, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem no_recruitment_required :
    staffingGap.expected
      ⟨.established, .established, .established, .established, .established, .established⟩ =
      .negated ∧
    recruitmentUse.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    staffingGap.expected
      ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated := by decide

theorem recruitment_and_placements :
    let r : Recruitment :=
      ⟨.established, .established, .negated, .established, .negated, .established⟩
    recruitmentUse.expected r = .established ∧
    recruitmentUse.expected { r with publicRecruitment := .negated } = .negated ∧
    recruitmentUse.expected { r with publicStaffShare := .undetermined } = .undetermined ∧
    placementGap.expected ⟨.established, .negated, .negated, .established⟩ = .established :=
  by decide

theorem teacher_staff_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_029", "2022-04-20", ArticleId.ordinary n, p⟩
    [systemClause.reading, measuresClause.reading, placementClause.reading,
     nationalClause.reading, regionalClause.reading, staffClause.reading].map
      (·.source.provision) =
      [ref 45 "1", ref 45 "2", ref 45 "3", ref 48 "1", ref 48 "1", ref 48 "2"] := rfl

end CnLaw.Semantics.Administrative.VocationalEducation.TeacherPracticeAndStaffing
