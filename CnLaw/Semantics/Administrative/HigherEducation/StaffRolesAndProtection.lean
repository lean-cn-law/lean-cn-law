import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 高等教育法第49、50、52条 岗位制度、国家保障和教职人员履职
2018-12-29 第二次修正施行。2026-12-30 核对教育部文本和主席令第二十三号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620257.html
https://www.12371.cn/2018/12/30/ARTI1546152207663339.shtml

按同一高校、同一人在同一时期的岗位事实分别审查。兼岗是否获准、岗位身份和
其他教育工作者的范围须外部查明。教师聘任以及学校考核适用相邻条文。
-/

namespace CnLaw.Semantics.Administrative.HigherEducation.StaffRolesAndProtection
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive StaffClause where
  | administration
  | professional
  | stateCare
  | workFocus
  deriving Repr, DecidableEq

@[legal_model] def administrationClause : LegalModel (List StaffClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 49) "1"
       "高等学校的管理人员，实行教育职员制度。"
     methods := [.literal]
     conclusion := "高校管理人员实行教育职员制度。"
     scopeNote := "按管理身份判断，不据此授予具体职位。" },
    [.administration]⟩

@[legal_model] def administrationMapping : LegalModel.EnumerationMapping administrationClause :=
  administrationClause.mapSingleExplicit
    "高等学校的管理人员，实行教育职员制度" [.administration]

@[norm_projection] def administrationProjection :
    LegalModel.EnumerationProjection administrationClause :=
  administrationMapping.statement .other "高等学校的管理人员"
    (decode := administrationMapping.decodeExact
      "实行教育职员制度"
      "高等学校的管理人员，实行教育职员制度")
    (wrongActors := ["高等学校的学生"])

@[legal_model] def professionalClause : LegalModel (List StaffClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 49) "1"
       "高等学校的教学辅助人员及其他专业技术人员，实行专业技术职务聘任制度。"
     methods := [.literal]
     conclusion := "教学辅助人员及其他专业技术人员实行专业技术职务聘任制度。"
     scopeNote := "教师的聘任另见第48条，不能仅凭教师身份套用本句。" },
    [.professional]⟩

@[legal_model] def professionalMapping : LegalModel.EnumerationMapping professionalClause :=
  professionalClause.mapSingleExplicit
    "高等学校的教学辅助人员及其他专业技术人员，实行专业技术职务聘任制度" [.professional]

@[norm_projection] def professionalProjection :
    LegalModel.EnumerationProjection professionalClause :=
  professionalMapping.statement .other "高等学校的教学辅助人员及其他专业技术人员"
    (decode := professionalMapping.decodeExact
      "实行专业技术职务聘任制度"
      "高等学校的教学辅助人员及其他专业技术人员，实行专业技术职务聘任制度")
    (wrongActors := ["高等学校的管理人员"])

@[legal_model] def stateCareClause : LegalModel (List StaffClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 50) "1"
       "国家保护高等学校教师及其他教育工作者的合法权益，采取措施改善高等学校教师及其他教育工作者的工作条件和生活条件。"
     methods := [.literal]
     conclusion := "国家保护高校教师及其他教育工作者的合法权益，并采取措施改善工作和生活条件。"
     scopeNote := "权益保护和两类措施分别核实，不设改善幅度。" },
    [.stateCare]⟩

@[legal_model] def stateCareMapping : LegalModel.EnumerationMapping stateCareClause :=
  stateCareClause.mapSingleExplicit
    "国家保护高等学校教师及其他教育工作者的合法权益，采取措施改善高等学校教师及其他教育工作者的工作条件和生活条件" [.stateCare]

@[norm_projection] def stateCareProjection :
    LegalModel.EnumerationProjection stateCareClause :=
  stateCareMapping.statement .duty "国家"
    (decode := stateCareMapping.decodeExact
      "保护高等学校教师及其他教育工作者的合法权益，采取措施改善其工作条件和生活条件"
      "国家保护高等学校教师及其他教育工作者的合法权益，采取措施改善高等学校教师及其他教育工作者的工作条件和生活条件")
    (wrongActors := ["高等学校"])

@[legal_model] def workFocusClause : LegalModel (List StaffClause) :=
  ⟨{ source := .inEdition ⟨"cn_04_035", "2018-12-29"⟩ (ArticleId.ordinary 52) "1"
       "高等学校的教师、管理人员和教学辅助人员及其他专业技术人员，应当以教学和培养人才为中心做好本职工作。"
     methods := [.literal]
     conclusion := "四类人员履行本职工作应以教学和培养人才为中心。"
     scopeNote := "聚焦本职工作，不把直接授课增设为所有人员的要求。" },
    [.workFocus]⟩

@[legal_model] def workFocusMapping : LegalModel.EnumerationMapping workFocusClause :=
  workFocusClause.mapSingleExplicit
    "高等学校的教师、管理人员和教学辅助人员及其他专业技术人员，应当以教学和培养人才为中心做好本职工作" [.workFocus]

@[norm_projection] def workFocusProjection :
    LegalModel.EnumerationProjection workFocusClause :=
  workFocusMapping.statement .duty "高等学校的教师、管理人员和教学辅助人员及其他专业技术人员"
    (decode := workFocusMapping.decodeExact
      "以教学和培养人才为中心做好本职工作"
      "高等学校的教师、管理人员和教学辅助人员及其他专业技术人员，应当以教学和培养人才为中心做好本职工作")
    (wrongActors := ["国家"])

example :
    [administrationClause.expected, professionalClause.expected, stateCareClause.expected,
     workFocusClause.expected].flatten =
     [.administration, .professional, .stateCare, .workFocus] := rfl

/-! ## 第49条 分别核实岗位身份和制度适用 -/

@[legal_model] structure Roles where
  atHigherSchool : FactStatus
  teacher : FactStatus
  manager : FactStatus
  teachingSupport : FactStatus
  otherTechnical : FactStatus
  otherEducator : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def staffSystem : LegalModel (Roles → FactStatus) :=
  ⟨{ source := administrationClause.reading.source
     methods := [.literal]
     conclusion := "高校管理身份对应教育职员制度。"
     scopeNote := "只识别制度适用范围，不判断具体职级。"
     externalFacts := ["本人与高校的关系、管理人员身份。"] },
    fun r => r.atHigherSchool.and r.manager⟩

theorem management_scope (r : Roles) :
    (staffSystem.expected r = .established ↔
      r.atHigherSchool = .established ∧ r.manager = .established) ∧
    (staffSystem.expected r = .negated ↔
      r.atHigherSchool = .negated ∨ r.manager = .negated) := by
  simp only [staffSystem, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def technicalSystem : LegalModel (Roles → FactStatus) :=
  ⟨{ source := professionalClause.reading.source
     methods := [.literal]
     conclusion := "高校教学辅助人员和其他专业技术人员适用专业技术职务聘任制度。"
     scopeNote := "其他专业技术人员单列，不从教师或管理身份自动推出。"
     externalFacts := ["本人与高校的关系、教学辅助身份和其他专业技术身份。"] },
    fun r => r.atHigherSchool.and (r.teachingSupport.or r.otherTechnical)⟩

theorem technical_scope (r : Roles) :
    (technicalSystem.expected r = .established ↔ r.atHigherSchool = .established ∧
      (r.teachingSupport = .established ∨ r.otherTechnical = .established)) ∧
    (technicalSystem.expected r = .negated ↔ r.atHigherSchool = .negated ∨
      (r.teachingSupport = .negated ∧ r.otherTechnical = .negated)) := by
  simp only [technicalSystem, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def placementGap : LegalModel (Roles → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := administrationClause.reading.source
     methods := [.systematic]
     supporting := [⟨technicalSystem.reading.source, .relatedProvision, "另一类岗位的聘任制度。"⟩]
     conclusion := "任何适用岗位没有按相应制度处理，即有制度适用缺失。"
     scopeNote := "按各自岗位核对制度，不从本条推出兼岗许可或个人当然受聘。"
     assumptions := ["同时具有不同岗位身份以各自已依法确定为前提。"]
     externalFacts := ["高校岗位身份、管理岗按教育职员制度处理、相应技术岗按专业技术职务聘任制度处理。"] },
    fun r staffApplied technicalApplied =>
      ((staffSystem.expected r).and staffApplied.not).or
        ((technicalSystem.expected r).and technicalApplied.not)⟩

theorem placement_iff (r : Roles) (a b : FactStatus) :
    placementGap.expected r a b = .established ↔
      (staffSystem.expected r = .established ∧ a = .negated) ∨
      (technicalSystem.expected r = .established ∧ b = .negated) := by
  simp only [placementGap, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem gaps_excluded (r : Roles) (a b : FactStatus) :
    placementGap.expected r a b = .negated ↔
      (staffSystem.expected r = .negated ∨ a = .established) ∧
      (technicalSystem.expected r = .negated ∨ b = .established) := by
  simp only [placementGap, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem dual_roles :
    let r : Roles := ⟨.established, .negated, .established, .established, .negated, .undetermined⟩
    placementGap.expected r .established .negated = .established ∧
    placementGap.expected r .negated .established = .established ∧
    placementGap.expected r .established .undetermined = .undetermined ∧
    placementGap.expected r .established .established = .negated := by decide

theorem unverified_role :
    let r : Roles := ⟨.established, .established, .negated, .undetermined, .negated, .negated⟩
    technicalSystem.expected r = .undetermined ∧
    placementGap.expected r .negated .negated = .undetermined := by decide

/-! ## 第50条 国家保障的对象、权益与措施 -/

@[legal_model] def beneficiary : LegalModel (Roles → FactStatus) :=
  ⟨{ source := stateCareClause.reading.source
     methods := [.literal]
     conclusion := "高校教师或其他教育工作者属于国家保障对象。"
     scopeNote := "对其他教育工作者须另作认定，不以岗位名称替代。"
     externalFacts := ["本人与高校的关系、教师身份、其他教育工作者身份。"] },
    fun r => r.atHigherSchool.and (r.teacher.or r.otherEducator)⟩

theorem beneficiary_scope (r : Roles) :
    (beneficiary.expected r = .established ↔ r.atHigherSchool = .established ∧
      (r.teacher = .established ∨ r.otherEducator = .established)) ∧
    (beneficiary.expected r = .negated ↔ r.atHigherSchool = .negated ∨
      (r.teacher = .negated ∧ r.otherEducator = .negated)) := by
  simp only [beneficiary, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure StateRecord where
  lawfulInterest : FactStatus
  rightsProtected : FactStatus
  workingMeasures : FactStatus
  livingMeasures : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def careGap : LegalModel (Roles → StateRecord → FactStatus) :=
  ⟨{ source := stateCareClause.reading.source
     methods := [.literal]
     conclusion := "具体合法权益未获保护，或者改善工作、生活条件的措施有缺失，分别构成保障缺失。"
     scopeNote := "措施义务不以个别权益请求成立为前提，不从实际效果反推措施有无。"
     assumptions := ["保护和措施均查国家履责情况，权益判断限于本次指定事项。"]
     externalFacts := ["保障对象身份、所查权益合法性、保护情况及两类改善措施。"] },
    fun r f => (beneficiary.expected r).and
      ((f.lawfulInterest.and f.rightsProtected.not).or (f.workingMeasures.and f.livingMeasures).not)⟩

theorem care_gap_iff (r : Roles) (f : StateRecord) :
    careGap.expected r f = .established ↔ beneficiary.expected r = .established ∧
      ((f.lawfulInterest = .established ∧ f.rightsProtected = .negated) ∨
        f.workingMeasures = .negated ∨ f.livingMeasures = .negated) := by
  simp only [careGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem care_excluded (r : Roles) (f : StateRecord) :
    careGap.expected r f = .negated ↔ beneficiary.expected r = .negated ∨
      ((f.lawfulInterest = .negated ∨ f.rightsProtected = .established) ∧
        f.workingMeasures = .established ∧ f.livingMeasures = .established) := by
  simp only [careGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem measures_independent :
    let r : Roles := ⟨.established, .negated, .negated, .established, .negated, .established⟩
    careGap.expected r ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    careGap.expected r ⟨.undetermined, .negated, .established, .established⟩ = .undetermined ∧
    careGap.expected r ⟨.established, .negated, .established, .established⟩ = .established := by decide

/-! ## 第52条 本职工作 -/

@[legal_model] def responsible : LegalModel (Roles → FactStatus) :=
  ⟨{ source := workFocusClause.reading.source
     methods := [.literal]
     conclusion := "教师、管理人员、教学辅助人员及其他专业技术人员各自承担履职义务。"
     scopeNote := "按四类身份判断，其他教育工作者这一概括身份本身不替代列举身份。"
     externalFacts := ["本人与高校的关系、教师、管理、教学辅助和其他专业技术身份。"] },
    fun r => r.atHigherSchool.and
      (r.teacher.or (r.manager.or (r.teachingSupport.or r.otherTechnical)))⟩

theorem work_scope (r : Roles) :
    responsible.expected r = .established ↔ r.atHigherSchool = .established ∧
      (r.teacher = .established ∨ r.manager = .established ∨
       r.teachingSupport = .established ∨ r.otherTechnical = .established) := by
  simp only [responsible, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem either_system_implies_work (r : Roles)
    (h : staffSystem.expected r = .established ∨ technicalSystem.expected r = .established) :
    responsible.expected r = .established := by
  apply (work_scope r).2
  rcases h with m | p
  · obtain ⟨a,b⟩ := (management_scope r).1.mp m
    exact ⟨a, .inr (.inl b)⟩
  · obtain ⟨a,b⟩ := (technical_scope r).1.mp p
    exact ⟨a, .inr (.inr b)⟩

@[legal_model] def workGap :
    LegalModel (Roles → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := workFocusClause.reading.source
     methods := [.literal]
     conclusion := "履职须围绕教学、培养人才并做好本职工作。"
     scopeNote := "按本人的岗位职责评价，本条不直接作出聘任或处分决定。"
     externalFacts := ["高校人员身份、以教学为中心、以培养人才为中心和做好本职工作的评价。"] },
    fun r teaching training performed => (responsible.expected r).and
      (teaching.and (training.and performed)).not⟩

theorem work_gap_iff (r : Roles) (t u p : FactStatus) :
    workGap.expected r t u p = .established ↔ responsible.expected r = .established ∧
      (t = .negated ∨ u = .negated ∨ p = .negated) := by
  simp only [workGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem teacher_only :
    let r : Roles := ⟨.established, .established, .negated, .negated, .negated, .negated⟩
    staffSystem.expected r = .negated ∧ technicalSystem.expected r = .negated ∧
    beneficiary.expected r = .established ∧ responsible.expected r = .established := by decide

theorem distinct_scopes :
    let r : Roles := ⟨.established, .negated, .established, .negated, .negated, .undetermined⟩
    beneficiary.expected r = .undetermined ∧
    workGap.expected r .established .negated .established = .established ∧
    workGap.expected r .established .established .undetermined = .undetermined := by decide

theorem staff_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_04_035", "2018-12-29", ArticleId.ordinary n, "1"⟩
    [administrationClause.reading, professionalClause.reading, stateCareClause.reading,
     workFocusClause.reading].map (·.source.provision) =
        [ref 49, ref 49, ref 50, ref 52] ∧
    placementGap.reading.supporting.map (·.source.provision) = [ref 49] := And.intro rfl rfl

end CnLaw.Semantics.Administrative.HigherEducation.StaffRolesAndProtection
