import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 义务教育法第28、29条 教师权利、教学要求与学生保护
2018-12-29 第二次修正并施行。2026-12-30 对照教育部文本和主席令第二十二号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202110/t20211029_575949.html
https://www.12371.cn/2018/12/30/ARTI1546152150414330.shtml

同一教师面对同一学生时，分别核对法定依据、职业要求、教育教学与人格保护。
每项事实须独立查明。学生是否违纪、教师是否拥有管理权限均不能消除法定禁令。
-/

namespace CnLaw.Semantics.Administrative.CompulsoryEducation.TeacherConduct
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ConductRule where
  | teacherRight
  | teacherDuty
  | exampleDuty
  | socialRespect
  | instruction
  | dignity
  | bias
  | punishment
  | infringement
  deriving Repr, DecidableEq

@[legal_model] def teacherRightClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 28) "1"
       "教师享有法律规定的权利"
     methods := [.literal]
     conclusion := "教师享有法律规定的权利。"
     scopeNote := "具体权利的法律依据和适用条件另查。" },
    [.teacherRight]⟩

@[legal_model] def teacherRightMapping : LegalModel.EnumerationMapping teacherRightClause :=
  teacherRightClause.mapSingleExplicit
    "教师享有法律规定的权利" [.teacherRight]

@[norm_projection] def teacherRightProjection :
    LegalModel.EnumerationProjection teacherRightClause :=
  teacherRightMapping.statement .right "教师"
    (decode := teacherRightMapping.decodeExact
      "享有法律规定的权利"
      "教师享有法律规定的权利")
    (wrongActors := ["学校"])

@[legal_model] def teacherDutyClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 28) "1"
       "履行法律规定的义务"
     methods := [.literal]
     conclusion := "教师须履行法律规定的义务。"
     scopeNote := "下文只检查被指明的一项法定义务。" },
    [.teacherDuty]⟩

@[legal_model] def teacherDutyMapping : LegalModel.EnumerationMapping teacherDutyClause :=
  teacherDutyClause.mapSingleExplicit
    "履行法律规定的义务" [.teacherDuty]

@[norm_projection] def teacherDutyProjection :
    LegalModel.EnumerationProjection teacherDutyClause :=
  teacherDutyMapping.statement .duty "教师"
    (decode := teacherDutyMapping.decodeExact
      "履行法律规定的义务"
      "履行法律规定的义务")
    (wrongActors := ["学校"])

@[legal_model] def exampleDutyClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 28) "1"
       "应当为人师表，忠诚于人民的教育事业"
     methods := [.literal]
     conclusion := "教师应当为人师表，忠诚于人民的教育事业。"
     scopeNote := "两项表现分别认定。" },
    [.exampleDuty]⟩

@[legal_model] def exampleDutyMapping : LegalModel.EnumerationMapping exampleDutyClause :=
  exampleDutyClause.mapSingleExplicit
    "应当为人师表，忠诚于人民的教育事业" [.exampleDuty]

@[norm_projection] def exampleDutyProjection :
    LegalModel.EnumerationProjection exampleDutyClause :=
  exampleDutyMapping.statement .duty "教师"
    (decode := exampleDutyMapping.decodeExact
      "为人师表，忠诚于人民的教育事业"
      "应当为人师表，忠诚于人民的教育事业")
    (wrongActors := ["全社会"])

@[legal_model] def socialRespectClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 28) "2"
       "全社会应当尊重教师"
     methods := [.literal]
     conclusion := "社会各方应尊重教师。"
     scopeNote := "不能据此免除教师义务。" },
    [.socialRespect]⟩

@[legal_model] def socialRespectMapping : LegalModel.EnumerationMapping socialRespectClause :=
  socialRespectClause.mapSingleExplicit
    "全社会应当尊重教师" [.socialRespect]

@[norm_projection] def socialRespectProjection :
    LegalModel.EnumerationProjection socialRespectClause :=
  socialRespectMapping.statement .duty "全社会"
    (decode := socialRespectMapping.decodeExact
      "尊重教师"
      "全社会应当尊重教师")
    (wrongActors := ["教师"])

@[legal_model] def instructionClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 29) "1"
       "教师在教育教学中应当平等对待学生，关注学生的个体差异，因材施教，促进学生的充分发展"
     methods := [.literal]
     conclusion := "教师在教育教学中应当平等对待学生，同时关注差异，因材施教，促进学生的充分发展。"
     scopeNote := "评价促进发展的行为，不作结果保证。" },
    [.instruction]⟩

@[legal_model] def instructionMapping : LegalModel.EnumerationMapping instructionClause :=
  instructionClause.mapSingleExplicit
    "教师在教育教学中应当平等对待学生，关注学生的个体差异，因材施教，促进学生的充分发展" [.instruction]

@[norm_projection] def instructionProjection :
    LegalModel.EnumerationProjection instructionClause :=
  instructionMapping.statement .duty "教师"
    (decode := instructionMapping.decodeExact
      "平等对待学生，关注学生的个体差异，因材施教，促进学生的充分发展"
      "教师在教育教学中应当平等对待学生，关注学生的个体差异，因材施教，促进学生的充分发展")
    (prerequisites := ["在教育教学中"])
    (wrongActors := ["学生"])

@[legal_model] def dignityClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 29) "2"
       "教师应当尊重学生的人格"
     methods := [.literal]
     conclusion := "教师应当尊重学生的人格。"
     scopeNote := "积极义务与各项禁令分别判断。" },
    [.dignity]⟩

@[legal_model] def dignityMapping : LegalModel.EnumerationMapping dignityClause :=
  dignityClause.mapSingleExplicit
    "教师应当尊重学生的人格" [.dignity]

@[norm_projection] def dignityProjection :
    LegalModel.EnumerationProjection dignityClause :=
  dignityMapping.statement .duty "教师"
    (decode := dignityMapping.decodeExact
      "尊重学生的人格"
      "教师应当尊重学生的人格")
    (wrongActors := ["学生"])

@[legal_model] def biasClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 29) "2"
       "不得歧视学生"
     methods := [.literal]
     conclusion := "教师不得歧视学生。"
     scopeNote := "歧视须另行认定，不能从方法不同直接推定。" },
    [.bias]⟩

@[legal_model] def biasMapping : LegalModel.EnumerationMapping biasClause :=
  biasClause.mapSingleExplicit
    "不得歧视学生" [.bias]

@[norm_projection] def biasProjection :
    LegalModel.EnumerationProjection biasClause :=
  biasMapping.statement .prohibition "教师"
    (decode := biasMapping.decodeExact
      "歧视学生"
      "不得歧视学生")
    (wrongActors := ["全社会"])

@[legal_model] def punishmentClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 29) "2"
       "不得对学生实施体罚、变相体罚或者其他侮辱人格尊严的行为"
     methods := [.literal]
     conclusion := "体罚、变相体罚和其他侮辱人格尊严行为均被禁止。"
     scopeNote := "不以另有身体损害为必要输入。" },
    [.punishment]⟩

@[legal_model] def punishmentMapping : LegalModel.EnumerationMapping punishmentClause :=
  punishmentClause.mapSingleExplicit
    "不得对学生实施体罚、变相体罚或者其他侮辱人格尊严的行为" [.punishment]

@[norm_projection] def punishmentProjection :
    LegalModel.EnumerationProjection punishmentClause :=
  punishmentMapping.statement .prohibition "教师"
    (decode := punishmentMapping.decodeExact
      "对学生实施体罚、变相体罚或者其他侮辱人格尊严的行为"
      "不得对学生实施体罚、变相体罚或者其他侮辱人格尊严的行为")
    (wrongActors := ["学生"])

@[legal_model] def infringementClause : LegalModel (List ConductRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_008", "2018-12-29"⟩ (ArticleId.ordinary 29) "2"
       "不得侵犯学生合法权益"
     methods := [.literal]
     conclusion := "教师不得侵犯学生合法权益。"
     scopeNote := "独立核实权益及侵害，不限于前列行为。" },
    [.infringement]⟩

@[legal_model] def infringementMapping : LegalModel.EnumerationMapping infringementClause :=
  infringementClause.mapSingleExplicit
    "不得侵犯学生合法权益" [.infringement]

@[norm_projection] def infringementProjection :
    LegalModel.EnumerationProjection infringementClause :=
  infringementMapping.statement .prohibition "教师"
    (decode := infringementMapping.decodeExact
      "侵犯学生合法权益"
      "不得侵犯学生合法权益")
    (wrongActors := ["学生"])

example :
    [teacherRightClause.expected, teacherDutyClause.expected, exampleDutyClause.expected,
     socialRespectClause.expected, instructionClause.expected, dignityClause.expected,
     biasClause.expected, punishmentClause.expected, infringementClause.expected].flatten =
     [.teacherRight, .teacherDuty, .exampleDuty, .socialRespect, .instruction,
     .dignity, .bias, .punishment, .infringement] := rfl

/-! ## 第28条 权利依据与履责情况分别审查 -/

@[legal_model] def rightBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := teacherRightClause.reading.source
     methods := [.literal]
     conclusion := "本条承接教师依法享有的具体权利。"
     scopeNote := "只确认该项权利的依据，不核准个别行使方法。"
     externalFacts := ["义务教育教师身份、法律是否规定该权利及适用条件是否具备。"] },
    fun teacher statute applicable => teacher.and (statute.and applicable)⟩

theorem right_conditions (t s a : FactStatus) :
    (rightBasis.expected t s a = .established ↔
      t = .established ∧ s = .established ∧ a = .established) ∧
    (rightBasis.expected t s a = .negated ↔
      t = .negated ∨ s = .negated ∨ a = .negated) := by
  simp only [rightBasis, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def dutyGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := teacherDutyClause.reading.source
     methods := [.literal]
     conclusion := "具体法定义务适用且未履行时成立该项缺失。"
     scopeNote := "不从享有权利推定履责，未到履行期不能直接记作不履行。"
     externalFacts := ["义务教育教师身份、被审查法定义务现已适用、履行情况。"] },
    fun teacher due performed => teacher.and (due.and performed.not)⟩

theorem duty_gap_iff (t d p : FactStatus) :
    dutyGap.expected t d p = .established ↔
      t = .established ∧ d = .established ∧ p = .negated := by
  simp only [dutyGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem no_offset :
    rightBasis.expected .established .established .established = .established ∧
    dutyGap.expected .established .established .negated = .established ∧
    dutyGap.expected .established .undetermined .negated = .undetermined ∧
    dutyGap.expected .established .negated .negated = .negated := by decide

@[legal_model] def professionalGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := exampleDutyClause.reading.source
     methods := [.literal]
     conclusion := "为人师表和忠诚于人民的教育事业任一欠缺，均应单列。"
     scopeNote := "评价标准由外部提供，不从教学成绩反推职业表现。"
     externalFacts := ["义务教育教师身份、为人师表和忠诚于人民的教育事业的认定。"] },
    fun teacher roleModel devoted => teacher.and (roleModel.and devoted).not⟩

theorem professional_gap_iff (t r d : FactStatus) :
    professionalGap.expected t r d = .established ↔
      t = .established ∧ (r = .negated ∨ d = .negated) := by
  simp only [professionalGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def socialGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := socialRespectClause.reading.source
     methods := [.literal]
     conclusion := "全社会应尊重教师，对指明的行为核对其对象和表现。"
     scopeNote := "不限制依法反映情况、提出申诉的权利。"
     externalFacts := ["所涉对象是否为本条教师、社会成员的行为是否尊重教师。"] },
    fun teacherTarget respected => teacherTarget.and respected.not⟩

theorem respect_gap_iff (t r : FactStatus) :
    (socialGap.expected t r = .established ↔ t = .established ∧ r = .negated) ∧
    (socialGap.expected t r = .negated ↔ t = .negated ∨ r = .established) := by
  simp only [socialGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第29条 在同一师生关系中分别审查两款 -/

@[legal_model] structure Teaching where
  equalTreatment : FactStatus
  attendsToDifferences : FactStatus
  adaptsInstruction : FactStatus
  promotesDevelopment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def teachingGap : LegalModel (FactStatus → FactStatus → Teaching → FactStatus) :=
  ⟨{ source := instructionClause.reading.source
     methods := [.literal]
     conclusion := "在教育教学中，四项教学要求任何一项未满足均有缺失。"
     scopeNote := "平等与因材施教可以并存。促进充分发展按教学行为评价。"
     assumptions := ["师生关系限于本法适用范围。"]
     externalFacts := ["师生关系、教育教学场景、平等对待、关注个体差异、因材施教和促进充分发展。"] },
    fun relation teaching f =>
      (relation.and teaching).and (f.equalTreatment.and (f.attendsToDifferences.and
        (f.adaptsInstruction.and f.promotesDevelopment))).not⟩

theorem teaching_gap_iff (r t : FactStatus) (f : Teaching) :
    teachingGap.expected r t f = .established ↔
      (r = .established ∧ t = .established) ∧
      (f.equalTreatment = .negated ∨ f.attendsToDifferences = .negated ∨
       f.adaptsInstruction = .negated ∨ f.promotesDevelopment = .negated) := by
  simp only [teachingGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem teaching_exclusion_iff (r t : FactStatus) (f : Teaching) :
    teachingGap.expected r t f = .negated ↔
      (r = .negated ∨ t = .negated) ∨
      (f.equalTreatment = .established ∧ f.attendsToDifferences = .established ∧
       f.adaptsInstruction = .established ∧ f.promotesDevelopment = .established) := by
  simp only [teachingGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem equal_alone_insufficient :
    teachingGap.expected .established .established
      ⟨.established, .established, .negated, .established⟩ = .established ∧
    teachingGap.expected .established .established
      ⟨.established, .established, .undetermined, .established⟩ = .undetermined ∧
    teachingGap.expected .established .established
      ⟨.established, .established, .established, .established⟩ = .negated := by decide

@[legal_model] structure Treatment where
  respectsPerson : FactStatus
  discrimination : FactStatus
  corporal : FactStatus
  disguised : FactStatus
  otherHumiliation : FactStatus
  rightsViolated : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def abuse : LegalModel (Treatment → FactStatus) :=
  ⟨{ source := punishmentClause.reading.source
     methods := [.literal]
     conclusion := "三类行为任一成立即命中该组禁令所列行为。"
     scopeNote := "只辨认行为类型，师生关系另查。"
     externalFacts := ["对同一学生的体罚、变相体罚及其他侮辱人格尊严行为。"] },
    fun f => f.corporal.or (f.disguised.or f.otherHumiliation)⟩

theorem abuse_alternatives (f : Treatment) :
    (abuse.expected f = .established ↔ f.corporal = .established ∨
      f.disguised = .established ∨ f.otherHumiliation = .established) ∧
    (abuse.expected f = .negated ↔ f.corporal = .negated ∧
      f.disguised = .negated ∧ f.otherHumiliation = .negated) := by
  simp only [abuse, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def protectionGap : LegalModel (FactStatus → Treatment → FactStatus) :=
  ⟨{ source := dignityClause.reading.source
     methods := [.systematic]
     supporting := [⟨biasClause.reading.source, .relatedProvision, "禁止歧视。"⟩,
                    ⟨abuse.reading.source, .relatedProvision, "体罚等三类禁止行为。"⟩,
                    ⟨infringementClause.reading.source, .relatedProvision, "不得侵犯合法权益。"⟩]
     conclusion := "未尊重学生人格或命中任一禁令均构成本款缺失。"
     scopeNote := "限本法所涉师生关系，不把第1款的教育教学场景增设为本款要件。"
     assumptions := ["各项输入是独立的证据评价，可有重叠，不按命中次数累加责任。"]
     externalFacts := ["师生关系、尊重人格情况、歧视、体罚等行为及侵害学生合法权益的认定。"] },
    fun relation f =>
      relation.and (f.respectsPerson.not.or
        (f.discrimination.or ((abuse.expected f).or f.rightsViolated)))⟩

theorem protection_gap_iff (r : FactStatus) (f : Treatment) :
    protectionGap.expected r f = .established ↔
      r = .established ∧ (f.respectsPerson = .negated ∨ f.discrimination = .established ∨
      (f.corporal = .established ∨ f.disguised = .established ∨
        f.otherHumiliation = .established) ∨ f.rightsViolated = .established) := by
  simp only [protectionGap, abuse, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem protection_exclusion_iff (r : FactStatus) (f : Treatment) :
    protectionGap.expected r f = .negated ↔
      r = .negated ∨ (f.respectsPerson = .established ∧ f.discrimination = .negated ∧
      (f.corporal = .negated ∧ f.disguised = .negated ∧ f.otherHumiliation = .negated) ∧
      f.rightsViolated = .negated) := by
  simp only [protectionGap, abuse, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem evidence_boundaries :
    protectionGap.expected .established
      ⟨.undetermined, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    protectionGap.expected .undetermined
      ⟨.undetermined, .negated, .negated, .established, .negated, .undetermined⟩ = .undetermined ∧
    protectionGap.expected .established
      ⟨.undetermined, .negated, .negated, .established, .negated, .undetermined⟩ = .established := by decide

theorem independent_protection (f : Teaching) :
    teachingGap.expected .established .negated f = .negated ∧
    protectionGap.expected .established
      ⟨.undetermined, .established, .undetermined, .undetermined, .undetermined, .undetermined⟩ =
      .established := by
  constructor
  · rfl
  · decide

theorem authority_no_defence (f : Treatment) (h : f.disguised = .established) :
    rightBasis.expected .established .established .established = .established ∧
    protectionGap.expected .established f = .established := by
  exact ⟨rfl, (protection_gap_iff _ _).2 ⟨rfl, .inr (.inr (.inl (.inr (.inl h))))⟩⟩

theorem conduct_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_008", "2018-12-29", ArticleId.ordinary n, p⟩
    [teacherRightClause.reading, teacherDutyClause.reading, exampleDutyClause.reading,
     socialRespectClause.reading, instructionClause.reading, dignityClause.reading,
     biasClause.reading, punishmentClause.reading, infringementClause.reading].map
       (·.source.provision) =
      [ref 28 "1", ref 28 "1", ref 28 "1", ref 28 "2", ref 29 "1", ref 29 "2",
       ref 29 "2", ref 29 "2", ref 29 "2"] ∧
    protectionGap.reading.supporting.map (·.source.provision) =
      [ref 29 "2", ref 29 "2", ref 29 "2"] := And.intro rfl rfl

end CnLaw.Semantics.Administrative.CompulsoryEducation.TeacherConduct
