import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第44至46条 受教育者义务和身心健康保障
2021-04-29 第三次修正，2021-04-30 施行，2026-12-30 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

按本条各项分别识别缺口。学生履行义务的情况、行政部门和教育机构保护学生的职责、社会环境职责独立判断。
事实未明不视为已经违反。模型不作处分、损害赔偿或责任分配决定。
-/

namespace CnLaw.Semantics.Administrative.Education.StudentDutiesAndHealth
open CnLaw CnLaw.Organization

/-! ## 受教育者的各项义务 -/

@[legal_source] def dutiesText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 44) "1"
    "受教育者应当履行下列义务："

@[legal_model] def legalityGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 44) "1.1"
       "（一）遵守法律、法规；"
     methods := [.literal]
     supporting := [⟨dutiesText, .relatedProvision, "受教育者的义务。"⟩]
     conclusion := "受教育者未遵守一项适用的法律或法规。"
     scopeNote := "单查给定规定，不评价全部行为。"
     assumptions := ["遵守情况与经外部核实的适用规定一一对应。"]
     externalFacts := ["受教育者身份、法律或法规适用和遵守情况。"] },
    fun learner applicableLawOrRegulation complied =>
      learner.and (applicableLawOrRegulation.and complied.not)⟩

theorem law_gap (learner applicableLawOrRegulation complied : FactStatus) :
    (legalityGap.expected learner applicableLawOrRegulation complied = .established ↔
      learner = .established ∧ applicableLawOrRegulation = .established ∧ complied = .negated) ∧
    (legalityGap.expected learner applicableLawOrRegulation complied = .negated ↔
      learner = .negated ∨ applicableLawOrRegulation = .negated ∨ complied = .established) := by
  simp only [legalityGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Conduct where
  followsConductCode : FactStatus
  respectsTeachersAndElders : FactStatus
  goodCharacter : FactStatus
  goodHabits : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def conductGap : LegalModel (FactStatus → Conduct → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 44) "1.2"
       "（二）遵守学生行为规范，尊敬师长，养成良好的思想品德和行为习惯；"
     methods := [.literal]
     supporting := [⟨dutiesText, .relatedProvision, "受教育者的义务。"⟩]
     conclusion := "受教育者在遵守学生行为规范、尊敬师长、养成良好思想品德和行为习惯方面至少有一项未履行。"
     scopeNote := "不从单一成绩或孤立事件推定品德和习惯。"
     assumptions := ["状态是各项履行的外部评价，不由程序替代评价。"]
     externalFacts := ["受教育者身份、行为规范遵守情况、尊敬师长、品德和行为习惯。"] },
    fun learner x =>
      learner.and (x.followsConductCode.not.or
        (x.respectsTeachersAndElders.not.or (x.goodCharacter.not.or x.goodHabits.not)))⟩

theorem conduct_gap (learner : FactStatus) (x : Conduct) :
    (conductGap.expected learner x = .established ↔
      learner = .established ∧
      (x.followsConductCode = .negated ∨ x.respectsTeachersAndElders = .negated ∨
        x.goodCharacter = .negated ∨ x.goodHabits = .negated)) ∧
    (conductGap.expected learner x = .negated ↔
      learner = .negated ∨
      (x.followsConductCode = .established ∧ x.respectsTeachersAndElders = .established ∧
        x.goodCharacter = .established ∧ x.goodHabits = .established)) := by
  simp only [conductGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def studyGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 44) "1.3"
       "（三）努力学习，完成规定的学习任务；"
     methods := [.literal]
     supporting := [⟨dutiesText, .relatedProvision, "受教育者的义务。"⟩]
     conclusion := "受教育者未努力学习，或未完成所核对的规定学习任务。"
     scopeNote := "完成与努力分别判断，不从未完成倒推不努力。"
     assumptions := ["按一项任务判断，非规定任务不能单独触发该项缺口。"]
     externalFacts := ["受教育者身份、努力学习情况、任务是否属于规定任务及完成情况。"] },
    fun learner diligent prescribedTask completed =>
      learner.and (diligent.not.or (prescribedTask.and completed.not))⟩

theorem study_gap (learner diligent prescribedTask completed : FactStatus) :
    (studyGap.expected learner diligent prescribedTask completed = .established ↔
      learner = .established ∧
      (diligent = .negated ∨ (prescribedTask = .established ∧ completed = .negated))) ∧
    (studyGap.expected learner diligent prescribedTask completed = .negated ↔
      learner = .negated ∨
      (diligent = .established ∧ (prescribedTask = .negated ∨ completed = .established))) := by
  simp only [studyGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure LocalRule where
  ownSchool : FactStatus
  ownOtherInstitution : FactStatus
  managementRule : FactStatus
  applicable : FactStatus
  complied : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def localRuleGap : LegalModel (FactStatus → LocalRule → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 44) "1.4"
       "（四）遵守所在学校或者其他教育机构的管理制度。"
     methods := [.literal]
     supporting := [⟨dutiesText, .relatedProvision, "受教育者的义务。"⟩]
     conclusion := "受教育者未遵守所在学校或其他教育机构的一项适用管理制度。"
     scopeNote := "核对与本人的机构关系，不据此直接作出处分。"
     assumptions := ["同一机构、同一管理制度，不跨机构拼接适用事实。"]
     externalFacts := ["受教育者及其就读关系、制度性质、对本人适用与遵守情况。"] },
    fun learner r =>
      learner.and ((r.ownSchool.or r.ownOtherInstitution).and
        (r.managementRule.and (r.applicable.and r.complied.not)))⟩

theorem local_rule_gap (learner : FactStatus) (r : LocalRule) :
    (localRuleGap.expected learner r = .established ↔
      learner = .established ∧
      (r.ownSchool = .established ∨ r.ownOtherInstitution = .established) ∧
      r.managementRule = .established ∧ r.applicable = .established ∧
      r.complied = .negated) ∧
    (localRuleGap.expected learner r = .negated ↔
      learner = .negated ∨ (r.ownSchool = .negated ∧ r.ownOtherInstitution = .negated) ∨
      r.managementRule = .negated ∨ r.applicable = .negated ∨
      r.complied = .established) := by
  simp only [localRuleGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 行政部门及教育机构的体育、卫生保健和健康保护职责 -/

@[legal_source] def healthText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 45) "1"
    "教育、体育、卫生行政部门和学校及其他教育机构应当完善体育、卫生保健设施，保护学生的身心健康。"

@[legal_model] structure ResponsibleBody where
  educationAuthority : FactStatus
  sportsAuthority : FactStatus
  healthAuthority : FactStatus
  school : FactStatus
  otherEducationInstitution : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def healthDuty : LegalModel (ResponsibleBody → FactStatus) :=
  ⟨{ source := healthText, methods := [.literal]
     conclusion := "教育、体育、卫生行政部门和学校及其他教育机构负有完善体育、卫生保健设施和保护学生身心健康的职责。"
     scopeNote := "只定主体范围，不将具体设施标准或行政权限等同。"
     assumptions := ["三类行政部门按职能核实，兼具身份不影响适用。"]
     externalFacts := ["教育、体育、卫生行政部门或学校、其他教育机构身份。"] },
    fun b =>
      b.educationAuthority.or (b.sportsAuthority.or
        (b.healthAuthority.or (b.school.or b.otherEducationInstitution)))⟩

theorem health_actors (b : ResponsibleBody) :
    (healthDuty.expected b = .established ↔
      b.educationAuthority = .established ∨ b.sportsAuthority = .established ∨
      b.healthAuthority = .established ∨ b.school = .established ∨
      b.otherEducationInstitution = .established) ∧
    (healthDuty.expected b = .negated ↔
      b.educationAuthority = .negated ∧ b.sportsAuthority = .negated ∧
      b.healthAuthority = .negated ∧ b.school = .negated ∧
      b.otherEducationInstitution = .negated) := by
  simp only [healthDuty, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def facilityGap :
    LegalModel (ResponsibleBody → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := healthText, methods := [.literal]
     conclusion := "职责范围内体育或卫生保健设施的完善工作存在缺口。"
     scopeNote := "不以有设施推定已经履行完善义务。"
     assumptions := ["各项按被查主体的实际职责核定履行状态。"]
     externalFacts := ["主体身份、完善体育设施和卫生保健设施义务各自履行情况。"] },
    fun b sportsFacilities healthCareFacilities =>
      (healthDuty.expected b).and
        (sportsFacilities.not.or healthCareFacilities.not)⟩

theorem facility_gap (b : ResponsibleBody) (sportsFacilities healthCareFacilities : FactStatus) :
    (facilityGap.expected b sportsFacilities healthCareFacilities = .established ↔
      healthDuty.expected b = .established ∧
      (sportsFacilities = .negated ∨ healthCareFacilities = .negated)) ∧
    (facilityGap.expected b sportsFacilities healthCareFacilities = .negated ↔
      healthDuty.expected b = .negated ∨
      (sportsFacilities = .established ∧ healthCareFacilities = .established)) := by
  simp only [facilityGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Protection where
  physical : FactStatus
  mental : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def protectionGap : LegalModel (ResponsibleBody → Protection → FactStatus) :=
  ⟨{ source := healthText, methods := [.literal]
     conclusion := "主体在保护学生身体或心理健康方面有未履行事项。"
     scopeNote := "判断保护工作，不从学生健康结果倒推履职。"
     assumptions := ["分别核对保护学生身体、心理健康的履行情况。"]
     externalFacts := ["主体身份及本主体职责内的身体与心理健康保护情况。"] },
    fun b p => (healthDuty.expected b).and (p.physical.not.or p.mental.not)⟩

theorem protection_gap (b : ResponsibleBody) (p : Protection) :
    (protectionGap.expected b p = .established ↔
      healthDuty.expected b = .established ∧ (p.physical = .negated ∨ p.mental = .negated)) ∧
    (protectionGap.expected b p = .negated ↔
      healthDuty.expected b = .negated ∨ (p.physical = .established ∧ p.mental = .established)) := by
  simp only [protectionGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 促进身心健康成长的社会环境 -/

@[legal_source] def socialText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 46) "1"
    "国家机关、军队、企业事业组织、社会团体及其他社会组织和个人，应当依法为儿童、少年、青年学生的身心健康成长创造良好的社会环境。"

@[legal_model] structure SocialActor where
  stateOrgan : FactStatus
  military : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  association : FactStatus
  otherSocialOrganization : FactStatus
  individual : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def environmentDuty : LegalModel (SocialActor → FactStatus → FactStatus) :=
  ⟨{ source := socialText, methods := [.literal]
     conclusion := "列举主体应依法为儿童、少年、青年学生的身心健康成长创造良好的社会环境。"
     scopeNote := "本条主体与校内设施职责主体分别判断，不推设全国统一的年龄线。"
     assumptions := ["按原文整体核定儿童、少年、青年学生的保护范围。"]
     externalFacts := ["国家机关、军队、企业事业组织、社会团体及其他社会组织或个人身份，对象是否落入该条范围。"] },
    fun x coveredGroup =>
      (x.stateOrgan.or (x.military.or (x.enterprise.or (x.publicInstitution.or
        (x.association.or (x.otherSocialOrganization.or x.individual)))))).and
          coveredGroup⟩

theorem environment_scope (x : SocialActor) (coveredGroup : FactStatus) :
    (environmentDuty.expected x coveredGroup = .established ↔
      (x.stateOrgan = .established ∨ x.military = .established ∨ x.enterprise = .established ∨
        x.publicInstitution = .established ∨ x.association = .established ∨
        x.otherSocialOrganization = .established ∨ x.individual = .established) ∧
      coveredGroup = .established) ∧
    (environmentDuty.expected x coveredGroup = .negated ↔
      (x.stateOrgan = .negated ∧ x.military = .negated ∧ x.enterprise = .negated ∧
        x.publicInstitution = .negated ∧ x.association = .negated ∧
        x.otherSocialOrganization = .negated ∧ x.individual = .negated) ∨
      coveredGroup = .negated) := by
  simp only [environmentDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def environmentGap :
    LegalModel (SocialActor → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := socialText, methods := [.literal]
     conclusion := "依法应落实的具体社会环境要求未获履行。"
     scopeNote := "只查特定要求，未查到具体要求不否认本条一般义务。"
     assumptions := ["要求和履行事实必须对应同一主体与所涉对象。"]
     externalFacts := ["主体、对象、依法适用的具体要求和履行情况。"] },
    fun x coveredGroup specificRequirement fulfilled =>
      (environmentDuty.expected x coveredGroup).and
        (specificRequirement.and fulfilled.not)⟩

theorem environment_gap (x : SocialActor) (coveredGroup specificRequirement fulfilled : FactStatus) :
    (environmentGap.expected x coveredGroup specificRequirement fulfilled = .established ↔
      environmentDuty.expected x coveredGroup = .established ∧
      specificRequirement = .established ∧ fulfilled = .negated) ∧
    (environmentGap.expected x coveredGroup specificRequirement fulfilled = .negated ↔
      environmentDuty.expected x coveredGroup = .negated ∨ specificRequirement = .negated ∨
      fulfilled = .established) := by
  simp only [environmentGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 已努力但没有做完一项任务，须先核对是不是规定的任务。 -/
theorem optional_task (prescribed : FactStatus) :
    studyGap.expected .established .established prescribed .negated = prescribed := by
  cases prescribed <;> rfl

theorem other_institution (own : FactStatus) :
    localRuleGap.expected .established
      ⟨.negated, own, .established, .established, .negated⟩ = own := by
  cases own <;> rfl

/-- 学生是否完成学习任务与学校是否保护学生心理健康彼此独立。 -/
theorem independent_obligations (done mental : FactStatus) :
    let school : ResponsibleBody := ⟨.negated, .negated, .negated, .established, .negated⟩
    studyGap.expected .established .established .established done = done.not ∧
    healthDuty.expected school = .established ∧
    protectionGap.expected school ⟨.established, mental⟩ = mental.not := by
  cases done <;> cases mental <;> exact ⟨rfl, rfl, rfl⟩

theorem facilities_do_not_replace_protection (b : ResponsibleBody)
    (hb : healthDuty.expected b = .established) (mental : FactStatus) :
    facilityGap.expected b .established .established = .negated ∧
    protectionGap.expected b ⟨.established, mental⟩ = mental.not := by
  change (healthDuty.expected b).and (.or (.not .established) (.not .established)) = _ ∧
    (healthDuty.expected b).and (.or (.not .established) mental.not) = _
  rw [hb]
  cases mental <;> exact ⟨rfl, rfl⟩

theorem individual_responsibility (scope : FactStatus) :
    let person : SocialActor :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established⟩
    environmentDuty.expected person scope = scope ∧
    healthDuty.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated := by
  cases scope <;> exact ⟨rfl, rfl⟩

theorem student_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [dutiesText.provision, legalityGap.reading.source.provision, conductGap.reading.source.provision,
     studyGap.reading.source.provision, localRuleGap.reading.source.provision,
     healthDuty.reading.source.provision, facilityGap.reading.source.provision,
     protectionGap.reading.source.provision, environmentDuty.reading.source.provision,
     environmentGap.reading.source.provision] =
    [item 44 "1", item 44 "1.1", item 44 "1.2", item 44 "1.3", item 44 "1.4", item 45 "1", item 45 "1",
     item 45 "1", item 46 "1", item 46 "1"] := by rfl

example :
    [legalityGap.reading, conductGap.reading, studyGap.reading, localRuleGap.reading].map
      (fun x => x.supporting.map (·.source.provision)) =
      List.replicate 4 [dutiesText.provision] := by rfl

example :
    let sports : ResponsibleBody := ⟨.negated, .established, .negated, .negated, .negated⟩
    facilityGap.expected sports .established .undetermined = .undetermined ∧
    protectionGap.expected sports ⟨.negated, .established⟩ = .established ∧
    legalityGap.expected .established .negated .negated = .negated := by decide

end CnLaw.Semantics.Administrative.Education.StudentDutiesAndHealth
