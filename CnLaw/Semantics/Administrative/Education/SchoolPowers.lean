import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 学校及其他教育机构的权利
教育法第29条，2021-04-29 第三次修正，2021-04-30 施行，2026-12-30 核对教育部文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

institution 指权利主体是学校或其他教育机构。每次核对一项具体主张。
第一款各项分开判断。某项不匹配，仍可能有其他依据。第二款另核国家保护范围。
奖惩按所涉关系区分。一人兼有两种身份时可以分别核对，不据此推定处分合法。
-/

namespace CnLaw.Semantics.Administrative.Education.SchoolPowers
open CnLaw CnLaw.Organization

@[legal_source] def powersText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1"
    "学校及其他教育机构行使下列权利："

@[legal_model] def selfGovernance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.1"
       "（一）按照章程自主管理；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "依章程自主管理的事项落入本项权利范围。"
     scopeNote := "章程存在本身不能证明管理行为符合章程。"
     assumptions := ["核实管理行为及所适用的章程。"]
     externalFacts := ["学校或其他教育机构身份。", "自主办学事项和行为与章程的一致性。"] },
    fun institution autonomousManagement followsCharter =>
      institution.and (autonomousManagement.and followsCharter)⟩

theorem charter_scope (institution autonomousManagement followsCharter : FactStatus) :
    (selfGovernance.expected institution autonomousManagement followsCharter = .established ↔
      institution = .established ∧ autonomousManagement = .established ∧ followsCharter =
        .established) ∧
    (selfGovernance.expected institution autonomousManagement followsCharter = .negated ↔
      institution = .negated ∨ autonomousManagement = .negated ∨ followsCharter = .negated) := by
  simp only [selfGovernance, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def teaching :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.2"
       "（二）组织实施教育教学活动；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "组织实施教育教学活动落入本项权利范围。"
     scopeNote := "与协助他人活动或一般商业活动分开。"
     assumptions := ["依实际内容判断活动的性质。"]
     externalFacts := ["学校或其他教育机构身份。", "组织实施行为和教育教学性质。"] },
    fun institution organizesAndConducts educationalActivity =>
      institution.and (organizesAndConducts.and educationalActivity)⟩

theorem teaching_scope (institution organizesAndConducts educationalActivity : FactStatus) :
    (teaching.expected institution organizesAndConducts educationalActivity = .established ↔
      institution = .established ∧ organizesAndConducts = .established ∧ educationalActivity =
        .established) ∧
    (teaching.expected institution organizesAndConducts educationalActivity = .negated ↔
      institution = .negated ∨ organizesAndConducts = .negated ∨ educationalActivity = .negated) := by
  simp only [teaching, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def recruitment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.3"
       "（三）招收学生或者其他受教育者；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "招收学生或其他受教育者属于本项权利。"
     scopeNote := "不推定个人获得录取，也不免除招生规则。"
     assumptions := ["按拟招收的身份判断，不要求已有本校学籍。"]
     externalFacts := ["学校或其他教育机构身份。", "招收行为以及所招对象为学生或其他受教育者的证据。"] },
    fun institution recruitmentAct studentPlace otherLearnerPlace =>
      institution.and (recruitmentAct.and (studentPlace.or otherLearnerPlace))⟩

theorem admission_scope (institution recruitmentAct studentPlace otherLearnerPlace : FactStatus) :
    (recruitment.expected institution recruitmentAct studentPlace otherLearnerPlace = .established ↔
      institution = .established ∧ recruitmentAct = .established ∧ (studentPlace = .established ∨
        otherLearnerPlace = .established)) ∧
    (recruitment.expected institution recruitmentAct studentPlace otherLearnerPlace = .negated ↔
      institution = .negated ∨ recruitmentAct = .negated ∨ (studentPlace = .negated ∧
        otherLearnerPlace = .negated)) := by
  simp only [recruitment, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def learnerMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.4"
       "（四）对受教育者进行学籍管理，实施奖励或者处分；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "对受教育者的学籍管理、奖励或处分属于本项所列事项。"
     scopeNote := "本项不确定处分的事由、程序和效力。"
     assumptions := ["受教育关系和措施指向同一机构、同一人。"]
     externalFacts := ["学校或其他教育机构身份。", "受教育关系，学籍管理、奖励、处分各项事实。"] },
    fun institution learner enrollmentManagement studentReward studentSanction =>
      institution.and (learner.and (enrollmentManagement.or (studentReward.or studentSanction)))⟩

theorem learner_scope (institution learner enrollmentManagement
    studentReward studentSanction : FactStatus) :
    (learnerMeasures.expected institution learner enrollmentManagement studentReward
        studentSanction = .established ↔
      institution = .established ∧ learner = .established ∧ (enrollmentManagement = .established
        ∨ studentReward = .established ∨ studentSanction = .established)) ∧
    (learnerMeasures.expected institution learner enrollmentManagement studentReward
        studentSanction = .negated ↔
      institution = .negated ∨ learner = .negated ∨ (enrollmentManagement = .negated ∧
        studentReward = .negated ∧ studentSanction = .negated)) := by
  simp only [learnerMeasures, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def credential :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.5"
       "（五）对受教育者颁发相应的学业证书；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "对受教育者颁发相应学业证书落入本项。"
     scopeNote := "本项不处理学位授予资格。"
     assumptions := ["只核对拟颁发的一份证书，另核毕业等法定条件。"]
     externalFacts := ["学校或其他教育机构身份。", "受教育关系、颁发学业证书的行为及与学业的对应性。"] },
    fun institution learner academicCertificate corresponding =>
      institution.and (learner.and (academicCertificate.and corresponding))⟩

theorem certificate_scope (institution learner academicCertificate corresponding : FactStatus) :
    (credential.expected institution learner academicCertificate corresponding = .established ↔
      institution = .established ∧ learner = .established ∧ academicCertificate = .established ∧
        corresponding = .established) ∧
    (credential.expected institution learner academicCertificate corresponding = .negated ↔
      institution = .negated ∨ learner = .negated ∨ academicCertificate = .negated ∨
        corresponding = .negated) := by
  simp only [credential, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def staffMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.6"
       "（六）聘任教师及其他职工，实施奖励或者处分；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "聘任教师或其他职工，或者对教师或其他职工奖惩，属于本项所列事项。"
     scopeNote := "聘任不要求已有职工身份。职工奖惩不沿用学生身份。"
     assumptions := ["聘任按拟任岗位分类，奖惩按行为涉及的任职关系分类。"]
     externalFacts := ["学校或其他教育机构身份。", "聘任行为及教师或其他职工岗位，任职关系及奖励、处分。"] },
    fun institution teacherAppointment otherPostAppointment teacher otherStaff staffReward
        staffSanction =>
      institution.and (teacherAppointment.or (otherPostAppointment.or
        ((teacher.or otherStaff).and (staffReward.or staffSanction))))⟩

theorem staff_scope (institution teacherAppointment otherPostAppointment teacher otherStaff
      staffReward staffSanction : FactStatus) :
    (staffMeasures.expected institution teacherAppointment otherPostAppointment teacher
        otherStaff staffReward staffSanction = .established ↔
      institution = .established ∧
      (teacherAppointment = .established ∨ otherPostAppointment = .established ∨
        ((teacher = .established ∨ otherStaff = .established) ∧
         (staffReward = .established ∨ staffSanction = .established)))) ∧
    (staffMeasures.expected institution teacherAppointment otherPostAppointment teacher
        otherStaff staffReward staffSanction = .negated ↔
      institution = .negated ∨
      (teacherAppointment = .negated ∧ otherPostAppointment = .negated ∧
        ((teacher = .negated ∧ otherStaff = .negated) ∨
         (staffReward = .negated ∧ staffSanction = .negated)))) := by
  simp only [staffMeasures, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def resources :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.7"
       "（七）管理、使用本单位的设施和经费；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "管理或使用本单位的设施或经费属于本项权利。"
     scopeNote := "占有他人设施不当然是本单位设施。"
     assumptions := ["以同一项资源为单位，分别查归属与行为。"]
     externalFacts := ["学校或其他教育机构身份。", "本单位资源属性、设施或经费的类别及管理或使用行为。"] },
    fun institution ownUnit facilities funds manage use =>
      institution.and (ownUnit.and ((facilities.or funds).and (manage.or use)))⟩

theorem resource_scope (institution ownUnit facilities funds manage use : FactStatus) :
    (resources.expected institution ownUnit facilities funds manage use = .established ↔
      institution = .established ∧ ownUnit = .established ∧ (facilities = .established ∨ funds =
        .established) ∧ (manage = .established ∨ use = .established)) ∧
    (resources.expected institution ownUnit facilities funds manage use = .negated ↔
      institution = .negated ∨ ownUnit = .negated ∨ (facilities = .negated ∧ funds = .negated) ∨
        (manage = .negated ∧ use = .negated)) := by
  simp only [resources, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def refusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.8"
       "（八）拒绝任何组织和个人对教育教学活动的非法干涉；"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "学校及其他教育机构可依据本项拒绝组织或个人对教育教学活动的非法干涉。"
     scopeNote := "不能仅凭干涉者身份推定行为非法，也不能以本项拒绝合法监督。"
     assumptions := ["非法性由外部依法认定，针对同一行为核对。"]
     externalFacts := ["学校或其他教育机构身份。", "干涉主体为组织或个人、干涉事实、所涉教育教学活动和非法性。"] },
    fun institution organization individual interference teachingActivity unlawful =>
      institution.and ((organization.or individual).and (interference.and
        (teachingActivity.and unlawful)))⟩

theorem refusal_scope (institution organization individual interference
    teachingActivity unlawful : FactStatus) :
    (refusal.expected institution organization individual
        interference teachingActivity unlawful = .established ↔
      institution = .established ∧ (organization = .established ∨ individual = .established) ∧
        interference = .established ∧ teachingActivity = .established ∧ unlawful =
        .established) ∧
    (refusal.expected institution organization individual
        interference teachingActivity unlawful = .negated ↔
      institution = .negated ∨ (organization = .negated ∧ individual = .negated) ∨ interference =
        .negated ∨ teachingActivity = .negated ∨ unlawful = .negated) := by
  simp only [refusal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def residual :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "1.9"
       "（九）法律、法规规定的其他权利。"
     methods := [.literal]
     supporting := [⟨powersText, .relatedProvision, "学校及其他教育机构行使本项权利。"⟩]
     conclusion := "其他权利另有法律、法规规定时落入兜底项。"
     scopeNote := "不从校内文件本身推定法律或法规依据。"
     assumptions := ["只查前八项之外的一项具体主张。"]
     externalFacts := ["学校或其他教育机构身份。", "主张的独立性及是否有适用法律或法规规定该权利。"] },
    fun institution distinctRight statute regulation =>
      institution.and (distinctRight.and (statute.or regulation))⟩

theorem other_right_scope (institution distinctRight statute regulation : FactStatus) :
    (residual.expected institution distinctRight statute regulation = .established ↔
      institution = .established ∧ distinctRight = .established ∧ (statute = .established ∨
        regulation = .established)) ∧
    (residual.expected institution distinctRight statute regulation = .negated ↔
      institution = .negated ∨ distinctRight = .negated ∨ (statute = .negated ∧ regulation =
        .negated)) := by
  simp only [residual, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def stateProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 29) "2"
       "国家保护学校及其他教育机构的合法权益不受侵犯。"
     methods := [.literal]
     conclusion := "国家应保护该机构的合法权益不受侵犯。"
     scopeNote := "不以已发生侵害为保护前提，不直接确定赔偿或救济。"
     assumptions := ["同一权益的归属与合法性分别核实。"]
     externalFacts := ["学校或其他教育机构身份。", "相应权利或利益的归属及其合法性。"] },
    fun institution heldRight heldInterest lawful =>
      institution.and ((heldRight.or heldInterest).and lawful)⟩

theorem protection_scope (institution heldRight heldInterest lawful : FactStatus) :
    (stateProtection.expected institution heldRight heldInterest lawful = .established ↔
      institution = .established ∧ (heldRight = .established ∨ heldInterest = .established) ∧
        lawful = .established) ∧
    (stateProtection.expected institution heldRight heldInterest lawful = .negated ↔
      institution = .negated ∨ (heldRight = .negated ∧ heldInterest = .negated) ∨ lawful =
        .negated) := by
  simp only [stateProtection, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

/-- 同一项处分分别以受教育关系、任职关系主张，两个依据互不补足。 -/
theorem discipline_roles (isLearner isTeacher isStaff : FactStatus) :
    learnerMeasures.expected .established isLearner .negated .negated .established = isLearner ∧
    staffMeasures.expected .established .negated .negated isTeacher isStaff .negated .established =
      isTeacher.or isStaff := by
  cases isLearner <;> cases isTeacher <;> cases isStaff <;> exact ⟨rfl, rfl⟩

/-- 拟聘岗位与现有任职关系分开审查。 -/
theorem initial_appointment (teacher other : FactStatus) :
    staffMeasures.expected .established teacher other .negated .negated .negated .negated =
      teacher.or other := by
  cases teacher <;> cases other <;> rfl

/-- 已确认干涉教育教学活动时，组织和个人适用相同的非法性要求。 -/
theorem interference_actor (unlawful : FactStatus) :
    refusal.expected .established .established .negated .established .established unlawful = unlawful ∧
    refusal.expected .established .negated .established .established .established unlawful = unlawful := by
  cases unlawful <;> exact ⟨rfl, rfl⟩

/-- 其他合法利益受保护，不要求先由兜底项确认一项其他权利。 -/
theorem interest_without_residual (lawful : FactStatus) :
    stateProtection.expected .established .negated .established lawful = lawful ∧
    residual.expected .established .established .negated .negated = .negated := by
  cases lawful <;> exact ⟨rfl, rfl⟩

theorem school_power_sources :
    let atPart (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [powersText.provision, selfGovernance.reading.source.provision,
     teaching.reading.source.provision,
     recruitment.reading.source.provision,
     learnerMeasures.reading.source.provision,
     credential.reading.source.provision,
     staffMeasures.reading.source.provision,
     resources.reading.source.provision,
     refusal.reading.source.provision,
     residual.reading.source.provision,
     stateProtection.reading.source.provision] =
    [atPart 29 "1", atPart 29 "1.1", atPart 29 "1.2", atPart 29 "1.3",
     atPart 29 "1.4", atPart 29 "1.5", atPart 29 "1.6", atPart 29 "1.7",
     atPart 29 "1.8", atPart 29 "1.9", atPart 29 "2"] := by rfl

example :
    [selfGovernance.reading, teaching.reading, recruitment.reading,
     learnerMeasures.reading, credential.reading, staffMeasures.reading,
     resources.reading, refusal.reading, residual.reading].map
      (fun x => x.supporting.map (·.source.provision)) =
      List.replicate 9 [powersText.provision] := by rfl

example :
    refusal.expected .established .established .negated .established .established .negated = .negated ∧
    refusal.expected .established .negated .established .established .established .undetermined =
      .undetermined ∧
    resources.expected .established .negated .established .negated .negated .established = .negated ∧
    credential.expected .established .established .established .undetermined = .undetermined ∧
    recruitment.expected .established .established .negated .established = .established := by decide

end CnLaw.Semantics.Administrative.Education.SchoolPowers
