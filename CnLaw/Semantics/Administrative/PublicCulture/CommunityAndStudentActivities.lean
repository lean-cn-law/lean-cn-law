import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 公共文化服务保障法第37、38条 群众性文体活动与学校支持
2016-12-25 通过，2017-03-01 施行。2026-12-30 核对文化和旅游部正文与河北省文化和旅游厅转载的主席令第六十号。
https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905423.html
https://whly.hebei.gov.cn/c/2024-04-08/576064.html

按同一主体、事项与期间核实。国家鼓励的方向、地方政府支持和社区及单位的具体工作分开判断。
-/

namespace CnLaw.Semantics.Administrative.PublicCulture.CommunityAndStudentActivities
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive CultureRule where
  | initiative
  | assistance
  | events
  | cooperation
  | staff
  | students
  deriving Repr, DecidableEq

@[legal_model] def initiativeClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 37) "1"
       "国家鼓励公民主动参与公共文化服务，自主开展健康文明的群众性文化体育活动；"
     methods := [.literal]
     conclusion := "国家鼓励公民主动参与公共文化服务和自主开展健康文明的群众性文体活动。"
     scopeNote := "不由国家鼓励推出公民必须参加。" },
    [.initiative]⟩

@[legal_model] def initiativeMapping : LegalModel.EnumerationMapping initiativeClause :=
  initiativeClause.mapSingleExplicit
    "国家鼓励公民主动参与公共文化服务，自主开展健康文明的群众性文化体育活动；" [.initiative]

@[norm_projection] def initiativeProjection :
    LegalModel.EnumerationProjection initiativeClause :=
  initiativeMapping.statement .purpose "国家"
    (decode := initiativeMapping.decodeExact
      "鼓励公民主动参与公共文化服务，自主开展健康文明的群众性文化体育活动"
      "国家鼓励公民主动参与公共文化服务，自主开展健康文明的群众性文化体育活动；")
    (wrongActors := ["学校"])

@[legal_model] def assistanceClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 37) "1"
       "地方各级人民政府应当给予必要的指导、支持和帮助。"
     methods := [.literal]
     conclusion := "地方各级人民政府对本款所指的公民参与和自主活动给予必要的指导、支持和帮助。"
     scopeNote := "必要范围按同一事项具体核实。" },
    [.assistance]⟩

@[legal_model] def assistanceMapping : LegalModel.EnumerationMapping assistanceClause :=
  assistanceClause.mapSingleExplicit
    "地方各级人民政府应当给予必要的指导、支持和帮助" [.assistance]

@[norm_projection] def assistanceProjection :
    LegalModel.EnumerationProjection assistanceClause :=
  assistanceMapping.statement .duty "地方各级人民政府"
    (decode := assistanceMapping.decodeExact
      "给予必要的指导、支持和帮助"
      "地方各级人民政府应当给予必要的指导、支持和帮助")
    (prerequisites := ["公民主动参与公共文化服务，自主开展健康文明的群众性文化体育活动"])
    (wrongActors := ["市民个人"])

@[legal_model] def eventsClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 37) "2"
       "居民委员会、村民委员会应当根据居民的需求开展群众性文化体育活动"
     methods := [.literal]
     conclusion := "居委会、村委会应根据居民需求开展群众性文化体育活动。"
     scopeNote := "分别核实活动与居民需要，不以活动次数推定符合。" },
    [.events]⟩

@[legal_model] def eventsMapping : LegalModel.EnumerationMapping eventsClause :=
  eventsClause.mapSingleExplicit
    "居民委员会、村民委员会应当根据居民的需求开展群众性文化体育活动" [.events]

@[norm_projection] def eventsProjection :
    LegalModel.EnumerationProjection eventsClause :=
  eventsMapping.statement .duty "居民委员会、村民委员会"
    (decode := eventsMapping.decodeExact
      "根据居民的需求开展群众性文化体育活动"
      "居民委员会、村民委员会应当根据居民的需求开展群众性文化体育活动")
    (wrongActors := ["学校"])

@[legal_model] def cooperationClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 37) "2"
       "并协助当地人民政府有关部门开展公共文化服务相关工作。"
     methods := [.literal]
     conclusion := "居委会、村委会应协助当地政府有关部门开展公共文化服务相关工作。"
     scopeNote := "活动记录和协助记录分开核实。" },
    [.cooperation]⟩

@[legal_model] def cooperationMapping : LegalModel.EnumerationMapping cooperationClause :=
  cooperationClause.mapSingleExplicit
    "并协助当地人民政府有关部门开展公共文化服务相关工作" [.cooperation]

@[norm_projection] def cooperationProjection :
    LegalModel.EnumerationProjection cooperationClause :=
  cooperationMapping.statement .duty "居民委员会、村民委员会"
    (decode := cooperationMapping.decodeExact
      "协助当地人民政府有关部门开展公共文化服务相关工作"
      "并协助当地人民政府有关部门开展公共文化服务相关工作")
    (wrongActors := ["企业"])

@[legal_model] def staffClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 37) "3"
       "国家机关、社会组织、企业事业单位应当结合自身特点和需要，组织开展群众性文化体育活动，丰富职工文化生活。"
     methods := [.literal]
     conclusion := "国家机关、社会组织、企业事业单位要结合自身特点和需要组织群众性文体活动，丰富职工文化生活。"
     scopeNote := "职工范围与面向在校学生的公共文化服务区分。" },
    [.staff]⟩

@[legal_model] def staffMapping : LegalModel.EnumerationMapping staffClause :=
  staffClause.mapSingleExplicit
    "国家机关、社会组织、企业事业单位应当结合自身特点和需要，组织开展群众性文化体育活动，丰富职工文化生活" [.staff]

@[norm_projection] def staffProjection :
    LegalModel.EnumerationProjection staffClause :=
  staffMapping.statement .duty "国家机关、社会组织、企业事业单位"
    (decode := staffMapping.decodeExact
      "结合自身特点和需要，组织开展群众性文化体育活动，丰富职工文化生活"
      "国家机关、社会组织、企业事业单位应当结合自身特点和需要，组织开展群众性文化体育活动，丰富职工文化生活")
    (wrongActors := ["职工个人"])

@[legal_model] def studentsClause : LegalModel (List CultureRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_064", "2016-12-25"⟩ (ArticleId.ordinary 38) "1"
       "地方各级人民政府应当加强面向在校学生的公共文化服务，支持学校开展适合在校学生特点的文化体育活动，促进德智体美教育。"
     methods := [.literal]
     conclusion := "地方政府须加强在校学生公共文化服务并支持学校开展适合在校学生特点的文体活动，促进德智体美教育。"
     scopeNote := "不因学生参加了社区活动就推定已给学校支持。" },
    [.students]⟩

@[legal_model] def studentsMapping : LegalModel.EnumerationMapping studentsClause :=
  studentsClause.mapSingleExplicit
    "地方各级人民政府应当加强面向在校学生的公共文化服务，支持学校开展适合在校学生特点的文化体育活动，促进德智体美教育" [.students]

@[norm_projection] def studentsProjection :
    LegalModel.EnumerationProjection studentsClause :=
  studentsMapping.statement .duty "地方各级人民政府"
    (decode := studentsMapping.decodeExact
      "加强面向在校学生的公共文化服务，支持学校开展适合在校学生特点的文化体育活动，促进德智体美教育"
      "地方各级人民政府应当加强面向在校学生的公共文化服务，支持学校开展适合在校学生特点的文化体育活动，促进德智体美教育")
    (wrongActors := ["学生家长"])

example :
    [initiativeClause.expected, assistanceClause.expected, eventsClause.expected,
     cooperationClause.expected, staffClause.expected, studentsClause.expected].flatten =
     [.initiative, .assistance, .events, .cooperation, .staff,
     .students] := rfl

/-! ## 第37条第1款 国家鼓励与地方政府必要协助 -/

@[legal_model] def encouragement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := initiativeClause.reading.source
     methods := [.literal]
     conclusion := "国家鼓励的两方面内容是公民主动参与公共文化服务以及自主开展健康文明的群众性文体活动。"
     scopeNote := "判断两方面鼓励措施是否齐备，不以某一公民实际参加为前提。"
     externalFacts := ["是否国家层面的措施，是否鼓励公民主动参与公共文化服务、鼓励其自主开展健康文明的群众性文体活动。"] },
    fun state participation autonomous => state.and (participation.and autonomous)⟩

theorem encouragement_iff (s p a : FactStatus) :
    (encouragement.expected s p a = .established ↔
      s = .established ∧ p = .established ∧ a = .established) ∧
    (encouragement.expected s p a = .negated ↔
      s = .negated ∨ p = .negated ∨ a = .negated) := by
  simp only [encouragement, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure Assistance where
  localGovernment : FactStatus
  coveredInitiative : FactStatus
  necessaryGuidance : FactStatus
  necessarySupport : FactStatus
  necessaryHelp : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def assistanceGap : LegalModel (Assistance → FactStatus) :=
  ⟨{ source := assistanceClause.reading.source
     methods := [.literal]
     conclusion := "对于本款所列公民参与或自主活动，地方政府未提供必要的指导、支持或帮助时存在相应缺口。"
     scopeNote := "按具体事项分别核实必要范围。某类措施经确认无必要时该项满足，必要性不明不视为无必要。"
     externalFacts := ["是否地方各级人民政府，事项是否属于公民主动参与公共文化服务或自主开展健康文明群众性文体活动。",
       "指导、支持和帮助是否分别达到该事项所需范围。"] },
    fun a => (a.localGovernment.and a.coveredInitiative).and
      (a.necessaryGuidance.and (a.necessarySupport.and a.necessaryHelp)).not⟩

theorem assistance_gap_iff (a : Assistance) :
    assistanceGap.expected a = .established ↔
      (a.localGovernment = .established ∧ a.coveredInitiative = .established) ∧
      (a.necessaryGuidance = .negated ∨ a.necessarySupport = .negated ∨
       a.necessaryHelp = .negated) := by
  simp only [assistanceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem assistance_gap_excluded (a : Assistance) :
    assistanceGap.expected a = .negated ↔
      (a.localGovernment = .negated ∨ a.coveredInitiative = .negated) ∨
      (a.necessaryGuidance = .established ∧ a.necessarySupport = .established ∧
       a.necessaryHelp = .established) := by
  simp only [assistanceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem encouragement_and_local_help :
    encouragement.expected .established .established .established = .established ∧
    encouragement.expected .established .established .undetermined = .undetermined ∧
    assistanceGap.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    assistanceGap.expected
      ⟨.established, .established, .established, .established, .undetermined⟩ = .undetermined :=
  by decide

/-! ## 第37条第2款 同一居委会或村委会的两项工作 -/

@[legal_model] structure Committee where
  residentsCommittee : FactStatus
  villagersCommittee : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def eventGap : LegalModel (Committee → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := eventsClause.reading.source
     methods := [.literal]
     conclusion := "居委会、村委会须根据居民需求开展群众性文化体育活动。"
     scopeNote := "按同一委员会的工作核实，举办过活动不能单独证明以居民需求为依据。"
     externalFacts := ["是否居民委员会或村民委员会，是否开展群众性文体活动，是否根据居民需求开展。"] },
    fun c held basedOnNeeds => (c.residentsCommittee.or c.villagersCommittee).and
      (held.and basedOnNeeds).not⟩

theorem event_gap_iff (c : Committee) (h b : FactStatus) :
    (eventGap.expected c h b = .established ↔
      (c.residentsCommittee = .established ∨ c.villagersCommittee = .established) ∧
      (h = .negated ∨ b = .negated)) ∧
    (eventGap.expected c h b = .negated ↔
      (c.residentsCommittee = .negated ∧ c.villagersCommittee = .negated) ∨
      (h = .established ∧ b = .established)) := by
  simp only [eventGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def cooperationGap : LegalModel (Committee → FactStatus → FactStatus) :=
  ⟨{ source := cooperationClause.reading.source
     methods := [.literal]
     conclusion := "协助当地人民政府有关部门开展公共文化服务相关工作是居委会、村委会另需核实的事项。"
     scopeNote := "核实具体协助事项，不能仅因办过活动或未收到书面请求就推定已履行。"
     externalFacts := ["是否居民委员会或村民委员会，是否已就公共文化服务相关工作向当地人民政府有关部门提供应有协助。"] },
    fun c assisted => (c.residentsCommittee.or c.villagersCommittee).and assisted.not⟩

theorem cooperation_gap_iff (c : Committee) (a : FactStatus) :
    (cooperationGap.expected c a = .established ↔
      (c.residentsCommittee = .established ∨ c.villagersCommittee = .established) ∧
      a = .negated) ∧
    (cooperationGap.expected c a = .negated ↔
      (c.residentsCommittee = .negated ∧ c.villagersCommittee = .negated) ∨
      a = .established) := by
  simp only [cooperationGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem committee_work_can_diverge :
    let r : Committee := ⟨.established, .negated⟩
    let v : Committee := ⟨.negated, .established⟩
    eventGap.expected r .established .established = .negated ∧
    cooperationGap.expected r .negated = .established ∧
    eventGap.expected v .established .negated = .established ∧
    cooperationGap.expected v .established = .negated ∧
    eventGap.expected v .established .undetermined = .undetermined ∧
    cooperationGap.expected r .undetermined = .undetermined := by decide

/-! ## 第37条第3款 职工文化生活 -/

@[legal_model] structure Organizer where
  stateOrgan : FactStatus
  socialOrganization : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure StaffWork where
  ownCharacteristics : FactStatus
  ownNeeds : FactStatus
  organizedActivities : FactStatus
  enrichingStaffLife : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def staffGap : LegalModel (Organizer → StaffWork → FactStatus) :=
  ⟨{ source := staffClause.reading.source
     methods := [.literal]
     conclusion := "国家机关、社会组织、企业事业单位须结合自身特点和需要组织群众性文体活动，丰富职工文化生活。"
     scopeNote := "核对单位面向职工文化生活的工作，不从职工个人是否到场或满意度推定。"
     externalFacts := ["同一主体是否为国家机关、社会组织、企业、事业单位。",
       "是否分别结合自身特点及需要，是否组织开展群众性文体活动，是否以此开展丰富职工文化生活的工作。"] },
    fun o w => ((o.stateOrgan.or o.socialOrganization).or
      (o.enterprise.or o.publicInstitution)).and
      ((w.ownCharacteristics.and w.ownNeeds).and
        (w.organizedActivities.and w.enrichingStaffLife)).not⟩

theorem staff_gap_iff (o : Organizer) (w : StaffWork) :
    staffGap.expected o w = .established ↔
      ((o.stateOrgan = .established ∨ o.socialOrganization = .established) ∨
       o.enterprise = .established ∨ o.publicInstitution = .established) ∧
      ((w.ownCharacteristics = .negated ∨ w.ownNeeds = .negated) ∨
       w.organizedActivities = .negated ∨ w.enrichingStaffLife = .negated) := by
  simp only [staffGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem staff_gap_excluded (o : Organizer) (w : StaffWork) :
    staffGap.expected o w = .negated ↔
      ((o.stateOrgan = .negated ∧ o.socialOrganization = .negated) ∧
       o.enterprise = .negated ∧ o.publicInstitution = .negated) ∨
      ((w.ownCharacteristics = .established ∧ w.ownNeeds = .established) ∧
       w.organizedActivities = .established ∧ w.enrichingStaffLife = .established) := by
  simp only [staffGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem staff_purpose_matters :
    let o : Organizer := ⟨.negated, .negated, .negated, .established⟩
    staffGap.expected o ⟨.established, .established, .established, .negated⟩ = .established ∧
    staffGap.expected o ⟨.established, .established, .established, .undetermined⟩ =
      .undetermined := by decide

/-! ## 第38条 地方各级人民政府与在校学生服务 -/

@[legal_model] structure StudentWork where
  servicesForStudents : FactStatus
  supportsSchool : FactStatus
  suitedToStudents : FactStatus
  promotesEducation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def studentGap : LegalModel (FactStatus → StudentWork → FactStatus) :=
  ⟨{ source := studentsClause.reading.source
     methods := [.literal]
     conclusion := "地方各级政府须加强在校学生公共文化服务、支持学校开展适合在校学生特点的文体活动，促进德智体美教育。"
     scopeNote := "核对所支持的活动和教育方向，不据学生参加其他活动推定政府对学校的支持。"
     externalFacts := ["是否地方各级人民政府，是否加强面向在校学生的公共文化服务。",
       "是否支持学校开展文体活动，活动是否适合在校学生特点，是否采取措施促进德智体美教育。"] },
    fun localGov w => localGov.and
      ((w.servicesForStudents.and w.supportsSchool).and
        (w.suitedToStudents.and w.promotesEducation)).not⟩

theorem student_gap_iff (g : FactStatus) (w : StudentWork) :
    studentGap.expected g w = .established ↔ g = .established ∧
      ((w.servicesForStudents = .negated ∨ w.supportsSchool = .negated) ∨
       w.suitedToStudents = .negated ∨ w.promotesEducation = .negated) := by
  simp only [studentGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem student_gap_excluded (g : FactStatus) (w : StudentWork) :
    studentGap.expected g w = .negated ↔ g = .negated ∨
      ((w.servicesForStudents = .established ∧ w.supportsSchool = .established) ∧
       w.suitedToStudents = .established ∧ w.promotesEducation = .established) := by
  simp only [studentGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem community_without_school_support :
    eventGap.expected ⟨.established, .negated⟩ .established .established = .negated ∧
    cooperationGap.expected ⟨.established, .negated⟩ .established = .negated ∧
    studentGap.expected .established
      ⟨.established, .negated, .established, .established⟩ = .established ∧
    studentGap.expected .established
      ⟨.established, .undetermined, .established, .established⟩ = .undetermined ∧
    studentGap.expected .established
      ⟨.established, .established, .negated, .established⟩ = .established := by decide

theorem culture_participation_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_064", "2016-12-25", ArticleId.ordinary n, p⟩
    [initiativeClause.reading, assistanceClause.reading, eventsClause.reading,
     cooperationClause.reading, staffClause.reading, studentsClause.reading].map
      (·.source.provision) =
      [ref 37 "1", ref 37 "1", ref 37 "2", ref 37 "2", ref 37 "3", ref 38 "1"] := rfl

end CnLaw.Semantics.Administrative.PublicCulture.CommunityAndStudentActivities
