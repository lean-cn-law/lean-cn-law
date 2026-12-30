import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 妇女健康服务与用人单位的检查安排
《中华人民共和国妇女权益保障法》第30、31条。2022-10-30 修订，2023-01-01 施行。2026-12-31 核对。
https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html
https://www.12371.cn/2022/10/30/ARTI1667123252677297.shtml

按主体和所查期间判断。第31条第2款的许可类投影承载鼓励支持，不能推出捐赠义务。
医疗事实和适用周期由外部核定，不推断诊疗方案或处罚。
-/

namespace CnLaw.Semantics.Social.WomenPersonalRights.HealthServicesAndExaminations
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive HealthRule where
  | system
  | specific
  | local
  | participation
  | employer
  deriving Repr, DecidableEq

@[legal_model] def systemClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 30) "1"
       "国家建立健全妇女健康服务体系，保障妇女享有基本医疗卫生服务，开展妇女常见病、多发病的预防、筛查和诊疗，提高妇女健康水平。"
     methods := [.literal]
     conclusion := "国家建立健全妇女健康服务体系，保障基本医疗卫生服务，开展妇女常见病、多发病的预防、筛查和诊疗以提高健康水平。"
     scopeNote := "按制度和服务举措逐项核对，不以个人健康结果推断履责。" },
    [.system]⟩

@[legal_model] def systemMapping : LegalModel.EnumerationMapping systemClause :=
  systemClause.mapSingleExplicit
    "国家建立健全妇女健康服务体系，保障妇女享有基本医疗卫生服务，开展妇女常见病、多发病的预防、筛查和诊疗，提高妇女健康水平" [.system]

@[norm_projection] def systemProjection :
    LegalModel.EnumerationProjection systemClause :=
  systemMapping.statement .duty "国家"
    (decode := systemMapping.decodeExact
      "建立健全妇女健康服务体系，保障妇女享有基本医疗卫生服务，开展妇女常见病、多发病的预防、筛查和诊疗，提高妇女健康水平"
      "国家建立健全妇女健康服务体系，保障妇女享有基本医疗卫生服务，开展妇女常见病、多发病的预防、筛查和诊疗，提高妇女健康水平")
    (wrongActors := ["用人单位"])

@[legal_model] def specificClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 30) "2"
       "国家采取必要措施，开展经期、孕期、产期、哺乳期和更年期的健康知识普及、卫生保健和疾病防治，保障妇女特殊生理时期的健康需求，为有需要的妇女提供心理健康服务支持。"
     methods := [.literal]
     conclusion := "国家采取必要措施保障妇女特殊生理时期的健康需求，并为有需要的妇女提供心理健康服务支持。"
     scopeNote := "分别核查所涉时期的科普、保健和防治以及心理健康支持需求，不把两种需要捆绑。" },
    [.specific]⟩

@[legal_model] def specificMapping : LegalModel.EnumerationMapping specificClause :=
  specificClause.mapSingleExplicit
    "国家采取必要措施，开展经期、孕期、产期、哺乳期和更年期的健康知识普及、卫生保健和疾病防治，保障妇女特殊生理时期的健康需求，为有需要的妇女提供心理健康服务支持" [.specific]

@[norm_projection] def specificProjection :
    LegalModel.EnumerationProjection specificClause :=
  specificMapping.statement .duty "国家"
    (decode := specificMapping.decodeExact
      "采取必要措施，开展经期、孕期、产期、哺乳期和更年期的健康知识普及、卫生保健和疾病防治，保障妇女特殊生理时期的健康需求，为有需要的妇女提供心理健康服务支持"
      "国家采取必要措施，开展经期、孕期、产期、哺乳期和更年期的健康知识普及、卫生保健和疾病防治，保障妇女特殊生理时期的健康需求，为有需要的妇女提供心理健康服务支持")
    (wrongActors := ["妇幼保健机构"])

@[legal_model] def localClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 31) "1"
       "县级以上地方人民政府应当设立妇幼保健机构，为妇女提供保健以及常见病防治服务。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府须设立妇幼保健机构，为妇女提供保健和常见病防治服务。"
     scopeNote := "设立机构和提供服务分别核实，不要求妇女先证明受雇。" },
    [.local]⟩

@[legal_model] def localMapping : LegalModel.EnumerationMapping localClause :=
  localClause.mapSingleExplicit
    "县级以上地方人民政府应当设立妇幼保健机构，为妇女提供保健以及常见病防治服务" [.local]

@[norm_projection] def localProjection :
    LegalModel.EnumerationProjection localClause :=
  localMapping.statement .duty "县级以上地方人民政府"
    (decode := localMapping.decodeExact
      "设立妇幼保健机构，为妇女提供保健以及常见病防治服务"
      "县级以上地方人民政府应当设立妇幼保健机构，为妇女提供保健以及常见病防治服务")
    (wrongActors := ["用人单位"])

@[legal_model] def participationClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 31) "2"
       "国家鼓励和支持社会力量通过依法捐赠、资助或者提供志愿服务等方式，参与妇女卫生健康事业，提供安全的生理健康用品或者服务，满足妇女多样化、差异化的健康需求。"
     methods := [.literal]
     conclusion := "国家鼓励和支持社会力量依法参与妇女卫生健康事业，提供安全的生理健康用品或者服务以适应多样化、差异化需求。"
     scopeNote := "只查特定参与与供给是否符合鼓励方向，保留捐赠、资助、志愿服务之外的方式。" },
    [.participation]⟩

@[legal_model] def participationMapping : LegalModel.EnumerationMapping participationClause :=
  participationClause.mapSingleExplicit
    "国家鼓励和支持社会力量通过依法捐赠、资助或者提供志愿服务等方式，参与妇女卫生健康事业，提供安全的生理健康用品或者服务，满足妇女多样化、差异化的健康需求" [.participation]

@[norm_projection] def participationProjection :
    LegalModel.EnumerationProjection participationClause :=
  participationMapping.statement .permission "社会力量"
    (decode := participationMapping.decodeExact
      "通过依法捐赠、资助或者提供志愿服务等方式，参与妇女卫生健康事业，提供安全的生理健康用品或者服务，满足妇女多样化、差异化的健康需求"
      "国家鼓励和支持社会力量通过依法捐赠、资助或者提供志愿服务等方式，参与妇女卫生健康事业，提供安全的生理健康用品或者服务，满足妇女多样化、差异化的健康需求")
    (wrongActors := ["县级人民政府"])

@[legal_model] def employerClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 31) "3"
       "用人单位应当定期为女职工安排妇科疾病、乳腺疾病检查以及妇女特殊需要的其他健康检查。"
     methods := [.literal]
     conclusion := "用人单位应定期为女职工安排妇科疾病、乳腺疾病检查以及妇女特殊需要的其他健康检查。"
     scopeNote := "核对检查安排而非女职工实际到检。本条未统一规定年限，具体周期及其他适用项目另核。" },
    [.employer]⟩

@[legal_model] def employerMapping : LegalModel.EnumerationMapping employerClause :=
  employerClause.mapSingleExplicit
    "用人单位应当定期为女职工安排妇科疾病、乳腺疾病检查以及妇女特殊需要的其他健康检查" [.employer]

@[norm_projection] def employerProjection :
    LegalModel.EnumerationProjection employerClause :=
  employerMapping.statement .duty "用人单位"
    (decode := employerMapping.decodeExact
      "定期为女职工安排妇科疾病、乳腺疾病检查以及妇女特殊需要的其他健康检查"
      "用人单位应当定期为女职工安排妇科疾病、乳腺疾病检查以及妇女特殊需要的其他健康检查")
    (proceduralTiming := some "定期")
    (wrongActors := ["妇幼保健机构"])

example :
    [systemClause.expected, specificClause.expected, localClause.expected,
     participationClause.expected, employerClause.expected].flatten =
     [.system, .specific, .local, .participation, .employer] := rfl
/-! ## 国家健康服务和两类特定需要 -/

@[legal_model] structure HealthSystem where
  establishedSystem : FactStatus
  soundSystem : FactStatus
  basicServices : FactStatus
  prevention : FactStatus
  screening : FactStatus
  diagnosisAndTreatment : FactStatus
  deriving Repr, DecidableEq

/-- 以国家层面的妇女健康工作为范围，疾病服务按所查的常见病或多发病项目核对。 -/
@[legal_model] def systemGap : LegalModel (HealthSystem → FactStatus) :=
  ⟨{ source := systemClause.reading.source
     methods := [.literal]
     conclusion := "国家妇女健康服务在体系建设、基本服务保障或常见病多发病防治环节有缺项。"
     scopeNote := "按所查期间和项目判断。提高健康水平是工作目标，不要求特定个人一定康复。"
     externalFacts := ["妇女健康服务体系是否建立、是否健全，妇女享有基本医疗卫生服务是否有保障。",
       "就所查常见病、多发病是否开展预防、筛查及诊疗。"] },
    fun s => (((s.establishedSystem.and s.soundSystem).and s.basicServices).and
      ((s.prevention.and s.screening).and s.diagnosisAndTreatment)).not⟩

theorem system_gap_iff (s : HealthSystem) :
    systemGap.expected s = .established ↔
      ((s.establishedSystem = .negated ∨ s.soundSystem = .negated) ∨
        s.basicServices = .negated) ∨
      ((s.prevention = .negated ∨ s.screening = .negated) ∨
        s.diagnosisAndTreatment = .negated) := by
  simp only [systemGap, FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem system_gap_excluded (s : HealthSystem) :
    systemGap.expected s = .negated ↔
      ((s.establishedSystem = .established ∧ s.soundSystem = .established) ∧
        s.basicServices = .established) ∧
      ((s.prevention = .established ∧ s.screening = .established) ∧
        s.diagnosisAndTreatment = .established) := by
  simp only [systemGap, FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] structure Stage where
  menstruation : FactStatus
  pregnancy : FactStatus
  childbirth : FactStatus
  breastfeeding : FactStatus
  menopause : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure StageServices where
  healthEducation : FactStatus
  healthCare : FactStatus
  diseaseControl : FactStatus
  necessaryMeasures : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def stageGap : LegalModel (Stage → StageServices → FactStatus) :=
  ⟨{ source := specificClause.reading.source
     methods := [.literal]
     conclusion := "所查特殊生理时期的健康知识普及、卫生保健、疾病防治或保障该期需求的必要措施有缺口。"
     scopeNote := "对本款列明的时期逐期检查，不以另一时期的安排代替。"
     externalFacts := ["所查是否属于经期、孕期、产期、哺乳期或更年期，所查妇女在该时期的健康需求。",
       "国家在该期是否开展健康知识普及、卫生保健和疾病防治，是否采取保障需求所必要的措施。"] },
    fun t s => (((t.menstruation.or t.pregnancy).or (t.childbirth.or t.breastfeeding)).or
      t.menopause).and ((s.healthEducation.and s.healthCare).and
        (s.diseaseControl.and s.necessaryMeasures)).not⟩

theorem stage_gap_iff (t : Stage) (s : StageServices) :
    stageGap.expected t s = .established ↔
      (((t.menstruation = .established ∨ t.pregnancy = .established) ∨
        (t.childbirth = .established ∨ t.breastfeeding = .established)) ∨
        t.menopause = .established) ∧
      ((s.healthEducation = .negated ∨ s.healthCare = .negated) ∨
       (s.diseaseControl = .negated ∨ s.necessaryMeasures = .negated)) := by
  simp only [stageGap, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem stage_gap_excluded (t : Stage) (s : StageServices) :
    stageGap.expected t s = .negated ↔
      (((t.menstruation = .negated ∧ t.pregnancy = .negated) ∧
        (t.childbirth = .negated ∧ t.breastfeeding = .negated)) ∧
        t.menopause = .negated) ∨
      ((s.healthEducation = .established ∧ s.healthCare = .established) ∧
       (s.diseaseControl = .established ∧ s.necessaryMeasures = .established)) := by
  simp only [stageGap, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] def mentalSupportGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := specificClause.reading.source
     methods := [.literal]
     conclusion := "对有需要的妇女未提供心理健康服务支持。"
     scopeNote := "按本款末句的对象核对。需要支持不以处于某一特殊生理时期为前提。"
     externalFacts := ["所查对象是否为妇女，是否有心理健康服务支持需要，国家是否提供相应支持。"] },
    fun woman needsSupport supported => (woman.and needsSupport).and supported.not⟩

theorem mental_support_gap_iff (w n s : FactStatus) :
    mentalSupportGap.expected w n s = .established ↔
      (w = .established ∧ n = .established) ∧ s = .negated := by
  simp only [mentalSupportGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem mental_support_gap_excluded (w n s : FactStatus) :
    mentalSupportGap.expected w n s = .negated ↔
      (w = .negated ∨ n = .negated) ∨ s = .established := by
  simp only [mentalSupportGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem needs_beyond_stages :
    let t : Stage := ⟨.negated, .negated, .negated, .negated, .negated⟩
    let s : StageServices := ⟨.established, .established, .negated, .established⟩
    stageGap.expected t s = .negated ∧
    mentalSupportGap.expected .established .established .negated = .established ∧
    mentalSupportGap.expected .established .undetermined .negated = .undetermined ∧
    stageGap.expected { t with menopause := .established } s = .established ∧
    systemGap.expected
      ⟨.established, .established, .established, .established, .negated, .established⟩ =
      .established := by decide

theorem state_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_007", "2022-10-30", ArticleId.ordinary 30, p⟩
    [systemClause.reading, specificClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

/-! ## 机构和服务、社会参与与本期检查安排 -/

@[legal_model] structure LocalWork where
  localGovernment : FactStatus
  countyOrAbove : FactStatus
  institutionEstablished : FactStatus
  healthCare : FactStatus
  commonDiseaseControl : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def localGap : LegalModel (LocalWork → FactStatus) :=
  ⟨{ source := localClause.reading.source
     methods := [.literal]
     conclusion := "县级以上地方人民政府在妇幼保健机构设立、为妇女提供保健或常见病防治服务方面存在缺口。"
     scopeNote := "查本级政府的工作，不以辖区内有单位组织体检作为履责证明。"
     externalFacts := ["地方人民政府身份与层级，是否设立妇幼保健机构。",
       "是否为妇女提供保健服务、是否提供常见病防治服务。"] },
    fun l => (l.localGovernment.and l.countyOrAbove).and
      (l.institutionEstablished.and (l.healthCare.and l.commonDiseaseControl)).not⟩

theorem local_gap_iff (l : LocalWork) :
    localGap.expected l = .established ↔
      (l.localGovernment = .established ∧ l.countyOrAbove = .established) ∧
      (l.institutionEstablished = .negated ∨
        (l.healthCare = .negated ∨ l.commonDiseaseControl = .negated)) := by
  simp only [localGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem local_gap_excluded (l : LocalWork) :
    localGap.expected l = .negated ↔
      (l.localGovernment = .negated ∨ l.countyOrAbove = .negated) ∨
      (l.institutionEstablished = .established ∧
        (l.healthCare = .established ∧ l.commonDiseaseControl = .established)) := by
  simp only [localGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure Contribution where
  socialActor : FactStatus
  lawful : FactStatus
  donation : FactStatus
  funding : FactStatus
  volunteering : FactStatus
  otherParticipation : FactStatus
  safeProducts : FactStatus
  safeServices : FactStatus
  meetsSpecificNeeds : FactStatus
  deriving Repr, DecidableEq

/-- 按一个具体项目检查参与方式和所提供的安全用品或服务，不对参与者全部项目作总评。 -/
@[legal_model] def supportedProject : LegalModel (Contribution → FactStatus) :=
  ⟨{ source := participationClause.reading.source
     methods := [.literal]
     conclusion := "社会力量依法参与妇女卫生健康事业并提供适应不同需求的安全用品或服务，符合本款鼓励支持方向。"
     scopeNote := "限同时考察参与和供给的项目。不符合这一组合不能推导违法或排除其他形式的支持。"
     externalFacts := ["社会力量身份、所查参与行为是否合法，是否通过捐赠、资助、志愿服务或其他方式参与妇女卫生健康事业。",
       "项目是否提供安全的生理健康用品或服务，供给是否契合妇女多样化、差异化的健康需求。"] },
    fun x => ((x.socialActor.and x.lawful).and
      ((x.donation.or x.funding).or (x.volunteering.or x.otherParticipation))).and
      ((x.safeProducts.or x.safeServices).and x.meetsSpecificNeeds)⟩

theorem project_iff (x : Contribution) :
    supportedProject.expected x = .established ↔
      ((x.socialActor = .established ∧ x.lawful = .established) ∧
        ((x.donation = .established ∨ x.funding = .established) ∨
          (x.volunteering = .established ∨ x.otherParticipation = .established))) ∧
      ((x.safeProducts = .established ∨ x.safeServices = .established) ∧
        x.meetsSpecificNeeds = .established) := by
  simp only [supportedProject, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem project_excluded (x : Contribution) :
    supportedProject.expected x = .negated ↔
      ((x.socialActor = .negated ∨ x.lawful = .negated) ∨
        ((x.donation = .negated ∧ x.funding = .negated) ∧
          (x.volunteering = .negated ∧ x.otherParticipation = .negated))) ∨
      ((x.safeProducts = .negated ∧ x.safeServices = .negated) ∨
        x.meetsSpecificNeeds = .negated) := by
  simp only [supportedProject, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure ExamCycle where
  employer : FactStatus
  femaleEmployeeOfUnit : FactStatus
  due : FactStatus
  gynecologicalArranged : FactStatus
  breastArranged : FactStatus
  otherRequired : FactStatus
  allOtherArranged : FactStatus
  deriving Repr, DecidableEq

/-- 按已经到期的检查安排查缺项，不以职工是否实际到检推断单位是否安排。 -/
@[legal_model] def examGap : LegalModel (ExamCycle → FactStatus) :=
  ⟨{ source := employerClause.reading.source
     methods := [.literal]
     conclusion := "用人单位对本单位女职工本期已到期的检查安排有缺口。"
     scopeNote := "逐人逐期核实应安排的项目。外部核定适用周期，不能由一项常规体检推断所有项目齐全。"
     externalFacts := ["用人单位身份、所查女职工是否属于该单位、按适用规范本期安排是否已到期。",
       "本期是否按要求安排妇科疾病、乳腺疾病检查，是否另有妇女特殊需要的其他检查，是否全部按要求安排。"] },
    fun x => ((x.employer.and x.femaleEmployeeOfUnit).and x.due).and
      ((x.gynecologicalArranged.and x.breastArranged).not.or
        (x.otherRequired.and x.allOtherArranged.not))⟩

theorem exam_gap_iff (x : ExamCycle) :
    examGap.expected x = .established ↔
      ((x.employer = .established ∧ x.femaleEmployeeOfUnit = .established) ∧
        x.due = .established) ∧
      ((x.gynecologicalArranged = .negated ∨ x.breastArranged = .negated) ∨
        (x.otherRequired = .established ∧ x.allOtherArranged = .negated)) := by
  simp only [examGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem exam_gap_excluded (x : ExamCycle) :
    examGap.expected x = .negated ↔
      ((x.employer = .negated ∨ x.femaleEmployeeOfUnit = .negated) ∨ x.due = .negated) ∨
      ((x.gynecologicalArranged = .established ∧ x.breastArranged = .established) ∧
        (x.otherRequired = .negated ∨ x.allOtherArranged = .established)) := by
  simp only [examGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem no_extra_item (x : ExamCycle) (h : x.otherRequired = .negated) (z : FactStatus) :
    examGap.expected { x with allOtherArranged := z } = examGap.expected x := by
  cases x with
  | mk a b c d e f g =>
    change f = .negated at h
    subst f
    rfl

theorem services_do_not_replace_exams :
    let l : LocalWork := ⟨.established, .established, .established, .established, .established⟩
    let x : ExamCycle :=
      ⟨.established, .established, .established, .established, .established, .negated, .undetermined⟩
    localGap.expected l = .negated ∧
    localGap.expected { l with commonDiseaseControl := .negated } = .established ∧
    examGap.expected x = .negated ∧
    examGap.expected { x with breastArranged := .negated } = .established ∧
    examGap.expected { x with due := .undetermined, breastArranged := .negated } = .undetermined ∧
    examGap.expected { x with otherRequired := .established, allOtherArranged := .negated } =
      .established ∧
    examGap.expected { x with otherRequired := .undetermined } = .undetermined := by decide

theorem volunteering_without_donation :
    let c : Contribution :=
      ⟨.established, .established, .negated, .negated, .established,
        .negated, .negated, .established, .established⟩
    supportedProject.expected c = .established ∧
    supportedProject.expected { c with safeServices := .undetermined } = .undetermined ∧
    supportedProject.expected { c with lawful := .negated } = .negated := by decide

theorem provision_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_007", "2022-10-30", ArticleId.ordinary 31, p⟩
    [localClause.reading, participationClause.reading, employerClause.reading].map
      (·.source.provision) = [ref "1", ref "2", ref "3"] := rfl

end CnLaw.Semantics.Social.WomenPersonalRights.HealthServicesAndExaminations
