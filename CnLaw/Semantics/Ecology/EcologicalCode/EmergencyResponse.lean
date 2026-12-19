import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国生态环境法典》突发生态环境事件应对（第120–126条）

2026-03-12 通过，2026-08-15 施行（`cn_07_001`）。本模块所引文字逐字核对
固定镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
（`法律/生态环境法典/第0120条.md` 至 `第0126条.md`），并对照生态环境部公布文本
<https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html>。
第118条的分级标准、第119条的责任体系作为理解背景，不在本条段模型内。

第120条查部门协同与信息共享；第121条逐项核对生产经营者的风险防控、隐患排查、
应急准备与事故响应义务；第122条查自然灾害、事故灾难、公共卫生事件处置中避免或
减少生态环境危害的措施；第123至126条分别核对预案、监测预警、跨区域通报与
处置后评估。每次只判断同一主体、同一事件或同一阶段。

本章对公权力主体逐项列出职责与权限依据，按“法无授权不可为”保留“其他法律另有
授权”这一外部依据；对私人主体只设积极义务而未设禁止规范，按“法无禁止皆可为”
保留“其他法律另有禁止”这一外部限制。上述两项是审查口径，不是本章明文条文。
对“避免或者减少”“按照规定备案”“依法发布预警”“有关人民政府”等存在两种
可支持读法的表述，以 `Interpretation.Candidate` 并列保留，均标为未核验，
不擅自择一作为现行规则，也不据此认定立法缺陷。三值事实未核时保持未定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EmergencyResponse
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "展开三值析取的成立条件"]
theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第120条：部门协同、信息共享与协调联动 -/

@[legal_model, legal_non_action] inductive CoordinationDepartment where
  | ecology | emergency | other
  deriving DecidableEq, Repr

@[legal_model] def coordinationDepartments :
    LegalModel (List CoordinationDepartment) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 120 "1"
       "生态环境、应急管理等有关部门应当密切配合，加强信息共享、协调联动，共同做好突发生态环境事件应对工作。"
     methods := [.literal]
     conclusion := "生态环境、应急管理为明示部门；等有关部门保留开放范围。"
     scopeNote := "仅识别第120条协同主体，其他部门是否属于等有关部门由外部事实核定。" },
   [.ecology, .emergency, .other]⟩

@[legal_model] def coordinationDepartmentTerms :
    LegalModel.EnumerationMapping coordinationDepartments :=
  { entries := [("生态环境", [.ecology]), ("应急管理", [.emergency]),
                ("等有关部门", [.other])] }

@[legal_model] structure CoordinationFacts where
  closeCooperation : FactStatus
  informationSharing : FactStatus
  coordinatedLinkage : FactStatus
  jointResponse : FactStatus

@[legal_model] def coordination :
    LegalModel (CoordinationDepartment → FactStatus → CoordinationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 120 "1"
       "生态环境、应急管理等有关部门应当密切配合，加强信息共享、协调联动，共同做好突发生态环境事件应对工作。"
     methods := [.literal]
     conclusion := "四项协同事项均须落实；等有关部门须先以外部事实证明其属于相关部门。"
     scopeNote := "只核第120条协同职责的履行状态，不授予单独指挥、处罚或许可权限。"
     externalFacts := ["其他部门是否属于等有关部门，以及配合、共享、联动和共同应对的事实。"] },
   fun who otherRelevant f =>
     let scope := if who = .other then otherRelevant else .established
     scope.and (FactStatus.all [f.closeCooperation, f.informationSharing,
       f.coordinatedLinkage, f.jointResponse])⟩

theorem coordination_iff (who : CoordinationDepartment) (otherRelevant : FactStatus)
    (f : CoordinationFacts) :
    coordination.expected who otherRelevant f = .established ↔
      (who ≠ .other ∨ otherRelevant = .established) ∧
      f.closeCooperation = .established ∧ f.informationSharing = .established ∧
      f.coordinatedLinkage = .established ∧ f.jointResponse = .established := by
  cases who with
  | ecology =>
    simp [coordination, FactStatus.all_eq_established_iff,
      FactStatus.and_eq_established_iff]
  | emergency =>
    simp [coordination, FactStatus.all_eq_established_iff,
      FactStatus.and_eq_established_iff]
  | other =>
    cases otherRelevant <;>
      simp [coordination, FactStatus.all_eq_established_iff,
        FactStatus.and_eq_established_iff]

/-! ## 第121条：企业事业单位和其他生产经营者的风险防控与应急义务 -/

@[legal_model, legal_non_action] inductive PrivateOperator where
  | enterprise | institution | otherOperator
  deriving DecidableEq, Repr

@[legal_model] def privateOperators :
    LegalModel (List PrivateOperator) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "1"
       "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。"
     methods := [.literal]
     conclusion := "企业、事业单位和其他生产经营者均属本章私人义务主体。"
     scopeNote := "仅列第121至123条反复出现的私人主体类别，不把个人一概纳入生产经营者。" },
   [.enterprise, .institution, .otherOperator]⟩

@[legal_model] def privateOperatorTerms :
    LegalModel.EnumerationMapping privateOperators :=
  { entries := [("企业事业单位", [.enterprise, .institution]),
                ("其他生产经营者", [.otherOperator])] }

@[legal_model, legal_non_action] inductive RiskPreventionDuty where
  | improve | investigate | eliminate
  deriving DecidableEq, Repr

@[legal_model] def riskPreventionDuties :
    LegalModel (List RiskPreventionDuty) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "1"
       "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。"
     methods := [.literal]
     conclusion := "第1款分列完善风险防控措施、开展隐患排查、及时消除隐患三项。"
     scopeNote := "三项均针对突发生态环境事件风险；依法实施的具体标准另核。" },
   [.improve, .investigate, .eliminate]⟩

@[legal_model] def riskPreventionDutyTerms :
    LegalModel.EnumerationMapping riskPreventionDuties :=
  { entries := [("完善突发生态环境事件风险防控措施", [.improve]),
                ("开展隐患排查", [.investigate]),
                ("及时消除隐患", [.eliminate])] }

@[legal_model] def riskPrevention :
    LegalModel (PrivateOperator → (RiskPreventionDuty → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "1"
       "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。"
     methods := [.literal]
     conclusion := "企业事业单位和其他生产经营者应同时落实三项风险防控义务。"
     scopeNote := "只核第121条第1款的三项积极义务；未履行不直接推出处罚，依法标准由其他规定核定。"
     externalFacts := ["主体类别、风险防控措施、隐患排查和隐患消除的履行事实。"] },
   fun _ duty => FactStatus.all (riskPreventionDuties.expected.map duty)⟩

theorem riskPrevention_iff (who : PrivateOperator)
    (d : RiskPreventionDuty → FactStatus) :
    riskPrevention.expected who d = .established ↔
      d .improve = .established ∧ d .investigate = .established ∧
        d .eliminate = .established := by
  simp [riskPrevention, riskPreventionDuties, FactStatus.all_eq_established_iff]

@[legal_model, legal_non_action] inductive EmergencyPreparationDuty where
  | reserve | drill | prepare
  deriving DecidableEq, Repr

@[legal_model] def emergencyPreparationDuties :
    LegalModel (List EmergencyPreparationDuty) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "2"
       "企业事业单位和其他生产经营者应当按照国家规定储备必要的生态环境应急物资和装备，定期开展应急演练，做好应急准备。在发生或者可能发生突发生态环境事件时，企业事业单位和其他生产经营者应当立即采取措施处理，切断或者控制污染源，防止危害扩大，及时通报可能受到危害者，并向生态环境、应急管理等有关部门报告，接受调查处理。"
     methods := [.literal]
     conclusion := "第2款前段列储备物资装备、定期演练、做好应急准备三项。"
     scopeNote := "三项均按国家规定核定；定期不折算为固定周期。" },
   [.reserve, .drill, .prepare]⟩

@[legal_model] def emergencyPreparationDutyTerms :
    LegalModel.EnumerationMapping emergencyPreparationDuties :=
  { entries := [("储备必要的生态环境应急物资和装备", [.reserve]),
                ("定期开展应急演练", [.drill]),
                ("做好应急准备", [.prepare])] }

@[legal_model] def emergencyPreparation :
    LegalModel (PrivateOperator → (EmergencyPreparationDuty → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "2"
       "企业事业单位和其他生产经营者应当按照国家规定储备必要的生态环境应急物资和装备，定期开展应急演练，做好应急准备。在发生或者可能发生突发生态环境事件时，企业事业单位和其他生产经营者应当立即采取措施处理，切断或者控制污染源，防止危害扩大，及时通报可能受到危害者，并向生态环境、应急管理等有关部门报告，接受调查处理。"
     methods := [.literal]
     conclusion := "企业事业单位和其他生产经营者应同时完成储备、定期演练和应急准备三项。"
     scopeNote := "只核第121条第2款前段应急准备义务，不设物资数量或演练频次。" },
   fun _ duty => FactStatus.all (emergencyPreparationDuties.expected.map duty)⟩

theorem emergencyPreparation_iff (who : PrivateOperator)
    (d : EmergencyPreparationDuty → FactStatus) :
    emergencyPreparation.expected who d = .established ↔
      d .reserve = .established ∧ d .drill = .established ∧
        d .prepare = .established := by
  simp [emergencyPreparation, emergencyPreparationDuties,
    FactStatus.all_eq_established_iff]

@[legal_model, legal_non_action] inductive IncidentResponseDuty where
  | takeMeasures | cutSource | preventSpread | notifyHarmed | reportDepartments
  | acceptInvestigation
  deriving DecidableEq, Repr

@[legal_model] def incidentResponseDuties :
    LegalModel (List IncidentResponseDuty) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "2"
       "企业事业单位和其他生产经营者应当按照国家规定储备必要的生态环境应急物资和装备，定期开展应急演练，做好应急准备。在发生或者可能发生突发生态环境事件时，企业事业单位和其他生产经营者应当立即采取措施处理，切断或者控制污染源，防止危害扩大，及时通报可能受到危害者，并向生态环境、应急管理等有关部门报告，接受调查处理。"
     methods := [.literal]
     conclusion := "第2款后段列立即处理、切断或控制污染源、防止危害扩大、通报可能受害者、向有关部门报告、接受调查处理六项。"
     scopeNote := "六项均为事件响应义务；向生态环境、应急管理等有关部门报告为开放部门列举。" },
   [.takeMeasures, .cutSource, .preventSpread, .notifyHarmed, .reportDepartments,
     .acceptInvestigation]⟩

@[legal_model] def incidentResponseDutyTerms :
    LegalModel.EnumerationMapping incidentResponseDuties :=
  { entries := [("立即采取措施处理", [.takeMeasures]),
                ("切断或者控制污染源", [.cutSource]),
                ("防止危害扩大", [.preventSpread]),
                ("及时通报可能受到危害者", [.notifyHarmed]),
                ("向生态环境、应急管理等有关部门报告", [.reportDepartments]),
                ("接受调查处理", [.acceptInvestigation])] }

@[legal_model] def incidentResponse :
    LegalModel (PrivateOperator → FactStatus → FactStatus →
      (IncidentResponseDuty → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "2"
       "企业事业单位和其他生产经营者应当按照国家规定储备必要的生态环境应急物资和装备，定期开展应急演练，做好应急准备。在发生或者可能发生突发生态环境事件时，企业事业单位和其他生产经营者应当立即采取措施处理，切断或者控制污染源，防止危害扩大，及时通报可能受到危害者，并向生态环境、应急管理等有关部门报告，接受调查处理。"
     methods := [.literal]
     conclusion := "发生或者可能发生突发生态环境事件时，六项响应义务同时触发，可能发生与已经发生择一即可。"
     scopeNote := "立即、及时不折算成固定时限；不判断事故责任、处罚或赔偿。" },
   fun _ occurred mayOccur duty =>
     let trigger := occurred.or mayOccur
     (trigger, trigger.and (FactStatus.all (incidentResponseDuties.expected.map duty)))⟩

theorem incidentResponse_iff (who : PrivateOperator) (occurred mayOccur : FactStatus)
    (d : IncidentResponseDuty → FactStatus) :
    let r := incidentResponse.expected who occurred mayOccur d
    (r.1 = .established ↔ occurred = .established ∨ mayOccur = .established) ∧
    (r.2 = .established ↔
      (occurred = .established ∨ mayOccur = .established) ∧
      d .takeMeasures = .established ∧ d .cutSource = .established ∧
      d .preventSpread = .established ∧ d .notifyHarmed = .established ∧
      d .reportDepartments = .established ∧ d .acceptInvestigation = .established) := by
  simp [incidentResponse, incidentResponseDuties, FactStatus.all_eq_established_iff,
    FactStatus.and_eq_established_iff, or_established_iff]

theorem possible_incident_triggers (who : PrivateOperator)
    (d : IncidentResponseDuty → FactStatus) :
    (incidentResponse.expected who .negated .established d).1 = .established ∧
    (incidentResponse.expected who .negated .negated d).1 = .negated := by
  constructor <;> rfl

/-! ## 第122条：其他突发事件应急处置中避免或减少生态环境危害 -/

@[legal_model, legal_non_action] inductive EmergencyType where
  | naturalDisaster | accidentDisaster | publicHealth
  deriving DecidableEq, Repr

@[legal_model] def emergencyTypes :
    LegalModel (List EmergencyType) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
       "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。"
     methods := [.literal]
     conclusion := "自然灾害、事故灾难、公共卫生事件三类应急处置过程均适用。"
     scopeNote := "三类事件任一处于应急处置过程即可触发；不限于突发生态环境事件本身。" },
   [.naturalDisaster, .accidentDisaster, .publicHealth]⟩

@[legal_model] def emergencyTypeTerms :
    LegalModel.EnumerationMapping emergencyTypes :=
  { entries := [("自然灾害", [.naturalDisaster]),
                ("事故灾难", [.accidentDisaster]),
                ("公共卫生事件", [.publicHealth])] }

@[legal_model, legal_non_action] inductive HarmActor where
  | government | department | enterprise | institution | otherOperator
  deriving DecidableEq, Repr

@[legal_model] def harmActors :
    LegalModel (List HarmActor) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
       "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。"
     methods := [.literal]
     conclusion := "政府及其有关部门、企业事业单位和其他生产经营者均负避免或减少危害义务。"
     scopeNote := "公权力主体与私人主体分别按各自职责承担该义务。" },
   [.government, .department, .enterprise, .institution, .otherOperator]⟩

@[legal_model] def harmActorTerms : LegalModel.EnumerationMapping harmActors :=
  { entries := [("各级人民政府", [.government]), ("有关部门", [.department]),
                ("企业事业单位", [.enterprise, .institution]),
                ("其他生产经营者", [.otherOperator])] }

@[legal_model] structure HarmReductionFacts where
  who : HarmActor
  context : EmergencyType → FactStatus
  inResponse : FactStatus
  avoid : FactStatus
  reduce : FactStatus
  avoidFeasible : FactStatus

@[legal_model] def harmReduction :
    LegalModel (HarmReductionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
       "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。"
     methods := [.literal]
     conclusion := "三类事件应急处置过程中，公私主体均应采取必要措施，避免或者减少对生态环境造成的危害。"
     scopeNote := "按文义将避免或者减少作为可选结果；触发不限于生态环境事件。避免优先的候选读法另行并列，均待复核。"
     externalFacts := ["主体身份、处于三类事件之一的处置过程、处于应急处置过程中以及避免或减少措施的事实。"] },
   fun f =>
     let context := ((f.context .naturalDisaster).or (f.context .accidentDisaster)).or
       (f.context .publicHealth)
     let trigger := context.and f.inResponse
     (trigger, trigger.and (f.avoid.or f.reduce))⟩

theorem harmReduction_iff (f : HarmReductionFacts) :
    let r := harmReduction.expected f
    (r.1 = .established ↔
      ((f.context .naturalDisaster = .established ∨
        f.context .accidentDisaster = .established) ∨
        f.context .publicHealth = .established) ∧ f.inResponse = .established) ∧
    (r.2 = .established ↔
      ((f.context .naturalDisaster = .established ∨
        f.context .accidentDisaster = .established) ∨
        f.context .publicHealth = .established) ∧ f.inResponse = .established ∧
      (f.avoid = .established ∨ f.reduce = .established)) := by
  simp [harmReduction, or_established_iff, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第123条：国家、地方与企业事业单位应急预案 -/

@[legal_model, legal_non_action] inductive PlanSubject where
  | stateCouncil | localGovernment | enterprise | institution | otherOperator
  deriving DecidableEq, Repr

@[legal_model] def planSubjects :
    LegalModel (List PlanSubject) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "1"
       "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "2"
         "企业事业单位和其他生产经营者应当按照国家规定制定突发生态环境事件应急预案，报生态环境等有关部门备案。",
         .relatedProvision, "第2款企业事业单位和其他生产经营者的预案义务。"⟩]
     conclusion := "国务院、县级以上地方人民政府、企业事业单位和其他生产经营者分别为预案义务主体。"
     scopeNote := "只识别第123条预案主体，私人主体与公权力主体义务分别建模。" },
   [.stateCouncil, .localGovernment, .enterprise, .institution, .otherOperator]⟩

@[legal_model] def planSubjectTerms :
    LegalModel.EnumerationMapping planSubjects :=
  { entries := [("国务院", [.stateCouncil]),
                ("县级以上地方人民政府", [.localGovernment]),
                ("企业事业单位", [.enterprise, .institution]),
                ("其他生产经营者", [.otherOperator])] }

@[legal_model, legal_organization_use] def planSubjectRefs :
    OrganizationReferences planSubjectTerms :=
  ⟨fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .localGovernment => some (.organizationType localGovernmentType)
    | _ => none⟩

theorem planSubjectRefs_resolve :
    planSubjectRefs.referent .stateCouncil = some (.organization stateCouncilOrgId) ∧
    planSubjectRefs.referent .localGovernment =
      some (.organizationType localGovernmentType) := by
  constructor <;> rfl

theorem planSubjects_complete (s : PlanSubject) : s ∈ planSubjects.expected := by
  cases s <;> decide

@[legal_model] def nationalPlan :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "1"
       "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。"
     methods := [.literal]
     conclusion := "国务院组织制定并组织实施国家突发生态环境事件应急预案，两项均须落实。"
     scopeNote := "只核国务院两项职责，不将地方或企业预案义务混入。" },
   fun formulate implement => formulate.and implement⟩

theorem nationalPlan_iff (formulate implement : FactStatus) :
    nationalPlan.expected formulate implement = .established ↔
      formulate = .established ∧ implement = .established := by
  simp [nationalPlan, FactStatus.and_eq_established_iff]

@[legal_model] structure LocalPlanFacts where
  formulated : FactStatus
  filedWithHigherGovernment : FactStatus
  filedWithEcologyDepartment : FactStatus

@[legal_model] structure LocalPlanStatus where
  formulated : FactStatus
  filedHigher : FactStatus
  filedEcology : FactStatus

@[legal_model] def localPlan :
    LegalModel (LocalPlanFacts → LocalPlanStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "1"
       "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府应制定本行政区域应急预案并按照规定备案；条文未明示备案接收机关。"
     scopeNote := "分别保留制定与向上级政府、生态环境部门备案的事实；不将任一机关默认为法定备案机关。"
     externalFacts := ["是否制定本行政区域预案、是否向上一级人民政府或生态环境主管部门备案。"] },
   fun f => ⟨f.formulated, f.filedWithHigherGovernment, f.filedWithEcologyDepartment⟩⟩

theorem localPlan_iff (f : LocalPlanFacts) :
    localPlan.expected f =
      ⟨f.formulated, f.filedWithHigherGovernment, f.filedWithEcologyDepartment⟩ := by
  rfl

@[legal_model] def enterprisePlan :
    LegalModel (PrivateOperator → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "2"
       "企业事业单位和其他生产经营者应当按照国家规定制定突发生态环境事件应急预案，报生态环境等有关部门备案。"
     methods := [.literal]
     conclusion := "企业事业单位和其他生产经营者应按国家规定制定预案，并向生态环境等有关部门备案。"
     scopeNote := "国家规定的预案内容与备案机关具体范围另核；未制定与未备案分别保留。"
     externalFacts := ["主体类别、是否按国家规定制定预案、是否向生态环境等有关部门备案。"] },
   fun _ formulated filed rulesCompliant =>
     formulated.and (filed.and rulesCompliant)⟩

theorem enterprisePlan_iff (who : PrivateOperator) (formulated filed rulesCompliant : FactStatus) :
    enterprisePlan.expected who formulated filed rulesCompliant = .established ↔
      formulated = .established ∧ filed = .established ∧
        rulesCompliant = .established := by
  simp [enterprisePlan, FactStatus.and_eq_established_iff]

/-! ## 第124条：监测预警机制、预警方案与风险信息研判 -/

@[legal_model, legal_non_action] inductive WarningActor where
  | countyGovernment | ecologyDepartment | sameLevelGovernment
  deriving DecidableEq, Repr

@[legal_model] def warningActors :
    LegalModel (List WarningActor) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "1"
       "县级以上人民政府应当建立健全突发生态环境事件监测预警机制，组织制定预警方案；生态环境受到损害，可能影响公众健康和生态安全时，依法及时发布预警信息，启动应急措施。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "2"
         "生态环境主管部门应当加强对可能导致突发生态环境事件的风险信息的收集、分析和研判，经研判可能发生突发生态环境事件时，及时向本级人民政府提出预警信息发布建议。",
         .relatedProvision, "第2款生态环境主管部门与本级人民政府的职责分配。"⟩]
     conclusion := "县级以上人民政府是监测预警与发布预警的责任主体；生态环境主管部门负风险信息研判与建议职责。"
     scopeNote := "本级人民政府在本条第2款中指与生态环境主管部门同级的人民政府。" },
   [.countyGovernment, .ecologyDepartment, .sameLevelGovernment]⟩

@[legal_model] def warningActorTerms :
    LegalModel.EnumerationMapping warningActors :=
  { entries := [("县级以上人民政府", [.countyGovernment]),
                ("生态环境主管部门", [.ecologyDepartment]),
                ("本级人民政府", [.sameLevelGovernment])] }

@[legal_model] structure MonitoringWarningFacts where
  mechanismEstablished : FactStatus
  warningPlanPrepared : FactStatus
  ecologicalDamage : FactStatus
  mayAffectPublicHealthOrSafety : FactStatus
  warningIssued : FactStatus
  emergencyMeasuresActivated : FactStatus

@[legal_model] structure MonitoringWarningResult where
  standingDuties : FactStatus
  triggerCondition : FactStatus
  contingentCompliance : FactStatus

@[legal_model] def monitoringWarning :
    LegalModel (MonitoringWarningFacts → MonitoringWarningResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "1"
       "县级以上人民政府应当建立健全突发生态环境事件监测预警机制，组织制定预警方案；生态环境受到损害，可能影响公众健康和生态安全时，依法及时发布预警信息，启动应急措施。"
     methods := [.literal]
     conclusion := "县级以上人民政府应建立监测预警机制、制定预警方案；生态环境受到损害且可能影响公众健康和生态安全时，依法及时发布预警信息并启动应急措施。"
     scopeNote := "触发条件按受损害与可能影响两项并列；依法发布预警的权限依据另以候选读法并列；及时不折算固定时限。"
     externalFacts := ["机制、预警方案、生态损害、可能影响公众健康和生态安全、发布预警与启动措施的事实。"] },
   fun f =>
     let standing := f.mechanismEstablished.and f.warningPlanPrepared
     let trigger := f.ecologicalDamage.and f.mayAffectPublicHealthOrSafety
     ⟨standing, trigger, trigger.and (f.warningIssued.and f.emergencyMeasuresActivated)⟩⟩

theorem monitoringWarning_iff (f : MonitoringWarningFacts) :
    let r := monitoringWarning.expected f
    (r.standingDuties = .established ↔
      f.mechanismEstablished = .established ∧ f.warningPlanPrepared = .established) ∧
    (r.triggerCondition = .established ↔
      f.ecologicalDamage = .established ∧ f.mayAffectPublicHealthOrSafety = .established) ∧
    (r.contingentCompliance = .established ↔
      f.ecologicalDamage = .established ∧ f.mayAffectPublicHealthOrSafety = .established ∧
      f.warningIssued = .established ∧ f.emergencyMeasuresActivated = .established) := by
  simp [monitoringWarning, FactStatus.and_eq_established_iff, and_assoc]

@[legal_model] structure RiskJudgmentFacts where
  collected : FactStatus
  analyzed : FactStatus
  judged : FactStatus
  possibleIncident : FactStatus
  suggestionMade : FactStatus

@[legal_model] structure RiskJudgmentResult where
  riskAnalysis : FactStatus
  warningSuggestion : FactStatus

@[legal_model] def riskJudgment :
    LegalModel (RiskJudgmentFacts → RiskJudgmentResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "2"
       "生态环境主管部门应当加强对可能导致突发生态环境事件的风险信息的收集、分析和研判，经研判可能发生突发生态环境事件时，及时向本级人民政府提出预警信息发布建议。"
     methods := [.literal]
     conclusion := "生态环境主管部门应收集、分析和研判风险信息；经研判可能发生时，及时向本级人民政府提出预警信息发布建议。"
     scopeNote := "只核收集、分析、研判和建议职责；主管部门不因此取得直接发布预警的权限，其他法律另有授权的以公开法源另核。"
     externalFacts := ["风险信息收集、分析、研判与可能发生事件的事实，以及是否提出建议。"] },
   fun f =>
     let risk := f.collected.and (f.analyzed.and f.judged)
     let suggestion := (risk.and f.possibleIncident).and f.suggestionMade
     ⟨risk, suggestion⟩⟩

theorem riskJudgment_iff (f : RiskJudgmentFacts) :
    let r := riskJudgment.expected f
    (r.riskAnalysis = .established ↔
      f.collected = .established ∧ f.analyzed = .established ∧
      f.judged = .established) ∧
    (r.warningSuggestion = .established ↔
      f.collected = .established ∧ f.analyzed = .established ∧
      f.judged = .established ∧ f.possibleIncident = .established ∧
      f.suggestionMade = .established) := by
  simp [riskJudgment, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第125条：跨行政区域通报与应急联动 -/

@[legal_model, legal_non_action] inductive CrossBorderRelation where
  | involves | mayInvolve
  deriving DecidableEq, Repr

@[legal_model] def crossBorderRelations :
    LegalModel (List CrossBorderRelation) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "1"
       "突发生态环境事件涉及或者可能涉及相邻行政区域的，事发地人民政府及其生态环境主管部门应当及时通报相邻行政区域同级人民政府及其生态环境主管部门。"
     methods := [.literal]
     conclusion := "涉及与可能涉及相邻行政区域分别列明，任一成立即触发通报。"
     scopeNote := "涉及与可能涉及均为独立事实，可能涉及不要求已经发生跨界影响。" },
   [.involves, .mayInvolve]⟩

@[legal_model] def crossBorderRelationTerms :
    LegalModel.EnumerationMapping crossBorderRelations :=
  { entries := [("涉及", [.involves]), ("可能涉及", [.mayInvolve])] }

@[legal_model] def crossBorderScope :
    LegalModel ((CrossBorderRelation → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "1"
       "突发生态环境事件涉及或者可能涉及相邻行政区域的，事发地人民政府及其生态环境主管部门应当及时通报相邻行政区域同级人民政府及其生态环境主管部门。"
     methods := [.literal]
     conclusion := "涉及或者可能涉及相邻行政区域时，触发跨区域通报职责。"
     scopeNote := "只核触发关系，不判断相邻行政区域范围或实际通知送达。" },
   fun relation => (relation .involves).or (relation .mayInvolve)⟩

theorem crossBorderScope_iff (r : CrossBorderRelation → FactStatus) :
    crossBorderScope.expected r = .established ↔
      r .involves = .established ∨ r .mayInvolve = .established := by
  simp [crossBorderScope, or_established_iff]

@[legal_model] structure CrossBorderNoticeFacts where
  relation : CrossBorderRelation → FactStatus
  governmentNotified : FactStatus
  ecologyDepartmentNotified : FactStatus

@[legal_model] def crossBorderNotice :
    LegalModel (CrossBorderNoticeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "1"
       "突发生态环境事件涉及或者可能涉及相邻行政区域的，事发地人民政府及其生态环境主管部门应当及时通报相邻行政区域同级人民政府及其生态环境主管部门。"
     methods := [.literal]
     conclusion := "事发地人民政府及其生态环境主管部门应及时向相邻行政区域同级人民政府及其生态环境主管部门通报。"
     scopeNote := "触发为涉及或可能涉及；两条通报对象均须覆盖；同级关系由外部事实核定。" },
   fun f =>
     let trigger := (f.relation .involves).or (f.relation .mayInvolve)
     (trigger, trigger.and (f.governmentNotified.and f.ecologyDepartmentNotified))⟩

theorem crossBorderNotice_iff (f : CrossBorderNoticeFacts) :
    let r := crossBorderNotice.expected f
    (r.1 = .established ↔
      f.relation .involves = .established ∨ f.relation .mayInvolve = .established) ∧
    (r.2 = .established ↔
      (f.relation .involves = .established ∨ f.relation .mayInvolve = .established) ∧
      f.governmentNotified = .established ∧ f.ecologyDepartmentNotified = .established) := by
  simp [crossBorderNotice, or_established_iff, FactStatus.and_eq_established_iff]

@[legal_model] structure ReceivingResponseFacts where
  isReceivingGovernment : FactStatus
  receivedNotice : FactStatus
  perNationalRules : FactStatus
  responseStarted : FactStatus
  linkageMeasuresTaken : FactStatus

@[legal_model] def receivingResponse :
    LegalModel (ReceivingResponseFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "2"
       "接到通报的人民政府应当按照国家规定，及时启动应急响应，采取应急联动措施。"
     methods := [.literal]
     conclusion := "接到通报的人民政府应按国家规定及时启动应急响应并采取应急联动措施。"
     scopeNote := "通过通报收到通知的政府为触发前提；按照国家规定与及时不折算固定时限。"
     externalFacts := ["是否接到通报、是否符合国家规定、是否启动响应并采取联动措施。"] },
   fun f =>
     let trigger := f.isReceivingGovernment.and f.receivedNotice
     (trigger, trigger.and (f.perNationalRules.and
       (f.responseStarted.and f.linkageMeasuresTaken)))⟩

theorem receivingResponse_iff (f : ReceivingResponseFacts) :
    let r := receivingResponse.expected f
    (r.1 = .established ↔
      f.isReceivingGovernment = .established ∧ f.receivedNotice = .established) ∧
    (r.2 = .established ↔
      f.isReceivingGovernment = .established ∧ f.receivedNotice = .established ∧
      f.perNationalRules = .established ∧ f.responseStarted = .established ∧
      f.linkageMeasuresTaken = .established) := by
  simp [receivingResponse, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第126条：处置结束后的生态环境影响与损失评估、公布及用途 -/

@[legal_model, legal_non_action] inductive AssessmentElement where
  | impact | loss
  deriving DecidableEq, Repr

@[legal_model] def assessmentElements :
    LegalModel (List AssessmentElement) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "1"
       "突发生态环境事件应急处置工作结束后，有关人民政府应当立即组织评估事件造成的生态环境影响和损失，并及时公布评估结果。"
     methods := [.literal]
     conclusion := "评估对象分生态环境影响与损失两项。"
     scopeNote := "两项分别核实；影响与损失不得互相替代。" },
   [.impact, .loss]⟩

@[legal_model] def assessmentElementTerms :
    LegalModel.EnumerationMapping assessmentElements :=
  { entries := [("生态环境影响", [.impact]), ("损失", [.loss])] }

@[legal_model] structure AssessmentFacts where
  isRelevantGovernment : FactStatus
  responseEnded : FactStatus
  organized : FactStatus
  impact : FactStatus
  loss : FactStatus
  published : FactStatus

@[legal_model] structure PostEventAssessmentResult where
  trigger : FactStatus
  assessmentComplete : FactStatus
  publicationComplete : FactStatus

@[legal_model] def postEventAssessment :
    LegalModel (AssessmentFacts → PostEventAssessmentResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "1"
       "突发生态环境事件应急处置工作结束后，有关人民政府应当立即组织评估事件造成的生态环境影响和损失，并及时公布评估结果。"
     methods := [.literal]
     conclusion := "应急处置结束后，有关人民政府应立即组织评估生态环境影响和损失，并及时公布评估结果。"
     scopeNote := "有关人民政府范围按候选读法并列，均待复核；立即、及时不折算固定时限。"
     externalFacts := ["是否属于有关人民政府、应急处置是否结束、是否组织评估影响与损失并公布结果。"] },
   fun f =>
     let trigger := f.isRelevantGovernment.and f.responseEnded
     let assessed := f.organized.and (f.impact.and f.loss)
     ⟨trigger, trigger.and assessed, trigger.and (assessed.and f.published)⟩⟩

theorem postEventAssessment_iff (f : AssessmentFacts) :
    let r := postEventAssessment.expected f
    (r.trigger = .established ↔
      f.isRelevantGovernment = .established ∧ f.responseEnded = .established) ∧
    (r.assessmentComplete = .established ↔
      f.isRelevantGovernment = .established ∧ f.responseEnded = .established ∧
      f.organized = .established ∧ f.impact = .established ∧ f.loss = .established) ∧
    (r.publicationComplete = .established ↔
      f.isRelevantGovernment = .established ∧ f.responseEnded = .established ∧
      f.organized = .established ∧ f.impact = .established ∧ f.loss = .established ∧
      f.published = .established) := by
  simp [postEventAssessment, FactStatus.and_eq_established_iff, and_assoc]

@[legal_model, legal_non_action] inductive AssessmentUse where
  | investigation | compensation | restoration | other
  deriving DecidableEq, Repr

@[legal_model] def assessmentUses :
    LegalModel (List AssessmentUse) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "2"
       "评估结果应当作为突发生态环境事件调查处理、损害赔偿、生态修复等的重要依据。"
     methods := [.literal]
     conclusion := "评估结果应作为调查处理、损害赔偿、生态修复等的重要依据。"
     scopeNote := "等为开放列举，其他用途由外部核定；不据此直接确定赔偿数额或修复方案。" },
   [.investigation, .compensation, .restoration, .other]⟩

@[legal_model] def assessmentUseTerms :
    LegalModel.EnumerationMapping assessmentUses :=
  { entries := [("调查处理", [.investigation]), ("损害赔偿", [.compensation]),
                ("生态修复", [.restoration]), ("等", [.other])] }

@[legal_model] def assessmentUse :
    LegalModel ((AssessmentUse → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "2"
       "评估结果应当作为突发生态环境事件调查处理、损害赔偿、生态修复等的重要依据。"
     methods := [.literal]
     conclusion := "明列调查处理、损害赔偿、生态修复以及等所指其他用途均须以评估结果为重要依据。"
     scopeNote := "只核评估结果作为重要依据的用途范围；不评价评估结论实体正确性。" },
   fun basis => FactStatus.all (assessmentUses.expected.map basis)⟩

theorem assessmentUse_iff (b : AssessmentUse → FactStatus) :
    assessmentUse.expected b = .established ↔
      b .investigation = .established ∧ b .compensation = .established ∧
      b .restoration = .established ∧ b .other = .established := by
  simp [assessmentUse, assessmentUses, FactStatus.all_eq_established_iff]

/-! ## 第120–126条公权力授权边界与私人行为自由边界 -/

@[legal_model, legal_non_action] inductive ChapterActor where
  | stateCouncil
  | localGovernment
  | allGovernments
  | ecologyDepartment
  | emergencyDepartment
  | otherDepartment
  | incidentGovernment
  | adjacentGovernment
  | receivingGovernment
  | relevantGovernment
  | privateOperator
  deriving DecidableEq, Repr

@[legal_model] def chapterActors :
    LegalModel (List ChapterActor) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 120 "1"
       "生态环境、应急管理等有关部门应当密切配合，加强信息共享、协调联动，共同做好突发生态环境事件应对工作。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "1"
         "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。",
         .relatedProvision, "第121条私人义务主体。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
         "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。",
         .relatedProvision, "第122条各级人民政府及其有关部门与私人主体。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "1"
         "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。",
         .relatedProvision, "第123条第1款国务院与县级以上地方人民政府。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "2"
         "企业事业单位和其他生产经营者应当按照国家规定制定突发生态环境事件应急预案，报生态环境等有关部门备案。",
         .relatedProvision, "第123条第2款企业事业单位和其他生产经营者。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "1"
         "县级以上人民政府应当建立健全突发生态环境事件监测预警机制，组织制定预警方案；生态环境受到损害，可能影响公众健康和生态安全时，依法及时发布预警信息，启动应急措施。",
         .relatedProvision, "第124条第1款县级以上人民政府监测预警职责。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "2"
         "生态环境主管部门应当加强对可能导致突发生态环境事件的风险信息的收集、分析和研判，经研判可能发生突发生态环境事件时，及时向本级人民政府提出预警信息发布建议。",
         .relatedProvision, "第124条第2款生态环境主管部门。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "1"
         "突发生态环境事件涉及或者可能涉及相邻行政区域的，事发地人民政府及其生态环境主管部门应当及时通报相邻行政区域同级人民政府及其生态环境主管部门。",
         .relatedProvision, "第125条第1款事发地、相邻同级人民政府及其生态环境主管部门。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 125 "2"
         "接到通报的人民政府应当按照国家规定，及时启动应急响应，采取应急联动措施。",
         .relatedProvision, "第125条第2款接到通报的人民政府。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "1"
         "突发生态环境事件应急处置工作结束后，有关人民政府应当立即组织评估事件造成的生态环境影响和损失，并及时公布评估结果。",
         .relatedProvision, "第126条第1款有关人民政府。"⟩]
     conclusion := "本章涉及国务院、地方各级人民政府及其部门、事发地与相邻同级人民政府、接到通报的人民政府、有关人民政府，以及企业事业单位和其他生产经营者。"
     scopeNote := "本章角色用于授权表与义务表，不把某个角色等同于具体现实机关；同级、有关等范围另核。" },
   [.stateCouncil, .localGovernment, .allGovernments, .ecologyDepartment,
     .emergencyDepartment, .otherDepartment, .incidentGovernment,
     .adjacentGovernment, .receivingGovernment, .relevantGovernment,
     .privateOperator]⟩

@[legal_model] def chapterActorTerms :
    LegalModel.EnumerationMapping chapterActors :=
  { entries := [("国务院", [.stateCouncil]),
                ("县级以上地方人民政府", [.localGovernment]),
                ("各级人民政府", [.allGovernments]),
                ("生态环境主管部门", [.ecologyDepartment]),
                ("应急管理", [.emergencyDepartment]),
                ("等有关部门", [.otherDepartment]),
                ("事发地人民政府", [.incidentGovernment]),
                ("相邻行政区域同级人民政府", [.adjacentGovernment]),
                ("接到通报的人民政府", [.receivingGovernment]),
                ("有关人民政府", [.relevantGovernment]),
                ("企业事业单位和其他生产经营者", [.privateOperator])] }

@[legal_model, legal_organization_use] def chapterActorRefs :
    OrganizationReferences chapterActorTerms :=
  ⟨fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .localGovernment => some (.organizationType localGovernmentType)
    | _ => none⟩

theorem chapterActorRefs_resolve :
    chapterActorRefs.referent .stateCouncil = some (.organization stateCouncilOrgId) ∧
    chapterActorRefs.referent .localGovernment =
      some (.organizationType localGovernmentType) := by
  constructor <;> rfl

@[legal_model, legal_action] inductive PublicAct where
  | closeCooperation | informationSharing | coordinatedLinkage | jointResponse
  | nationalPlanMake | nationalPlanImplement
  | localPlanMake | planFiling
  | establishMonitoring | makeWarningPlan | issueWarning | activateEmergencyMeasures
  | collectRiskInfo | analyzeRiskInfo | judgeRiskInfo | proposeWarning
  | notifyAdjacent | startEmergencyResponse | takeLinkageMeasures
  | organizeAssessment | publishAssessment | takeHarmReductionMeasures
  deriving DecidableEq, Repr

@[legal_model] def publicActs :
    LegalModel (List PublicAct) :=
  ⟨{ chapterActors.reading with
     methods := [.literal, .systematic]
     conclusion := "第120–126条明列协同、预案、监测预警、风险研判、跨区域通报、应急联动、处置后评估与评估公布等公权力职责和权限事项。"
     scopeNote := "本表只列本章明示事项；不把某个行为自动扩及所有机关，也不排除其他法律另行授权。" },
   [.closeCooperation, .informationSharing, .coordinatedLinkage, .jointResponse,
     .nationalPlanMake, .nationalPlanImplement, .localPlanMake, .planFiling,
     .establishMonitoring, .makeWarningPlan, .issueWarning, .activateEmergencyMeasures,
     .collectRiskInfo, .analyzeRiskInfo, .judgeRiskInfo, .proposeWarning,
     .notifyAdjacent, .startEmergencyResponse, .takeLinkageMeasures,
     .organizeAssessment, .publishAssessment, .takeHarmReductionMeasures]⟩

@[legal_model] def publicActTerms :
    LegalModel.EnumerationMapping publicActs :=
  { entries := [("密切配合", [.closeCooperation]),
                ("加强信息共享", [.informationSharing]),
                ("协调联动", [.coordinatedLinkage]),
                ("共同做好突发生态环境事件应对工作", [.jointResponse]),
                ("组织制定国家突发生态环境事件应急预案", [.nationalPlanMake]),
                ("并组织实施", [.nationalPlanImplement]),
                ("制定本行政区域的突发生态环境事件应急预案", [.localPlanMake]),
                ("备案", [.planFiling]),
                ("建立健全突发生态环境事件监测预警机制", [.establishMonitoring]),
                ("组织制定预警方案", [.makeWarningPlan]),
                ("发布预警信息", [.issueWarning]),
                ("启动应急措施", [.activateEmergencyMeasures]),
                ("收集、分析和研判", [.collectRiskInfo, .analyzeRiskInfo, .judgeRiskInfo]),
                ("提出预警信息发布建议", [.proposeWarning]),
                ("通报相邻行政区域同级人民政府及其生态环境主管部门", [.notifyAdjacent]),
                ("启动应急响应", [.startEmergencyResponse]),
                ("采取应急联动措施", [.takeLinkageMeasures]),
                ("组织评估事件造成的生态环境影响和损失", [.organizeAssessment]),
                ("公布评估结果", [.publishAssessment]),
                ("采取必要措施，避免或者减少对生态环境造成的危害",
                  [.takeHarmReductionMeasures])] }

@[legal_model] def publicActVocabulary :
    LegalModel (PublicAct → List Action) :=
  ⟨{ publicActs.reading with
     methods := [.literal]
     conclusion := "各公权力事项只映射共享的上位行为概念，具体主体、对象与条件仍由本章模型限定。"
     scopeNote := "共享词汇不扩大或限缩法定职责、权限或程序。" },
   fun
     | .closeCooperation => [.cooperate]
     | .informationSharing => [.report]
     | .coordinatedLinkage => [.cooperate, .manage]
     | .jointResponse => [.cooperate, .takeMeasure]
     | .nationalPlanMake => [.prepare, .organize]
     | .nationalPlanImplement => [.implement]
     | .localPlanMake => [.prepare, .organize]
     | .planFiling => [.file]
     | .establishMonitoring => [.establish, .supervise]
     | .makeWarningPlan => [.prepare]
     | .issueWarning => [.publish]
     | .activateEmergencyMeasures => [.takeMeasure]
     | .collectRiskInfo => [.report]
     | .analyzeRiskInfo => [.research]
     | .judgeRiskInfo => [.assess]
     | .proposeWarning => [.submit]
     | .notifyAdjacent => [.dispatch]
     | .startEmergencyResponse => [.takeMeasure]
     | .takeLinkageMeasures => [.cooperate, .takeMeasure]
     | .organizeAssessment => [.organize, .assess]
     | .publishAssessment => [.publish]
     | .takeHarmReductionMeasures => [.takeMeasure, .protect]⟩

@[legal_model] def chapterBasis :
    LegalModel (ChapterActor → PublicAct → Bool) :=
  ⟨{ publicActs.reading with
     methods := [.literal, .systematic]
     conclusion := "按第120–126条逐项列出本章明示的主体—事项对应；未列举组合不在本章取得公权力依据。"
     scopeNote := "本表只反映本章明文，不排除其他法律另行授权；也不判断现实机关具体职权。" },
   fun actor act =>
     match actor with
     | .stateCouncil =>
       decide (act = .nationalPlanMake) || decide (act = .nationalPlanImplement)
     | .localGovernment =>
       decide (act = .localPlanMake) || decide (act = .planFiling) ||
         decide (act = .establishMonitoring) || decide (act = .makeWarningPlan) ||
         decide (act = .issueWarning) || decide (act = .activateEmergencyMeasures)
     | .allGovernments => decide (act = .takeHarmReductionMeasures)
     | .ecologyDepartment =>
       decide (act = .closeCooperation) || decide (act = .informationSharing) ||
         decide (act = .coordinatedLinkage) || decide (act = .jointResponse) ||
         decide (act = .collectRiskInfo) || decide (act = .analyzeRiskInfo) ||
         decide (act = .judgeRiskInfo) || decide (act = .proposeWarning) ||
         decide (act = .notifyAdjacent) || decide (act = .takeHarmReductionMeasures)
     | .emergencyDepartment =>
       decide (act = .closeCooperation) || decide (act = .informationSharing) ||
         decide (act = .coordinatedLinkage) || decide (act = .jointResponse) ||
         decide (act = .takeHarmReductionMeasures)
     | .otherDepartment =>
       decide (act = .closeCooperation) || decide (act = .informationSharing) ||
         decide (act = .coordinatedLinkage) || decide (act = .jointResponse) ||
         decide (act = .takeHarmReductionMeasures)
     | .incidentGovernment => decide (act = .notifyAdjacent)
     | .adjacentGovernment => false
     | .receivingGovernment =>
       decide (act = .startEmergencyResponse) || decide (act = .takeLinkageMeasures)
     | .relevantGovernment =>
       decide (act = .organizeAssessment) || decide (act = .publishAssessment)
     | .privateOperator => false⟩

theorem chapterBasis_grants :
    [(.stateCouncil, .nationalPlanMake), (.stateCouncil, .nationalPlanImplement),
     (.localGovernment, .localPlanMake), (.localGovernment, .planFiling),
     (.localGovernment, .establishMonitoring), (.localGovernment, .makeWarningPlan),
     (.localGovernment, .issueWarning), (.localGovernment, .activateEmergencyMeasures),
     (.allGovernments, .takeHarmReductionMeasures),
     (.ecologyDepartment, .closeCooperation), (.ecologyDepartment, .informationSharing),
     (.ecologyDepartment, .coordinatedLinkage), (.ecologyDepartment, .jointResponse),
     (.ecologyDepartment, .collectRiskInfo), (.ecologyDepartment, .analyzeRiskInfo),
     (.ecologyDepartment, .judgeRiskInfo), (.ecologyDepartment, .proposeWarning),
     (.ecologyDepartment, .notifyAdjacent),
     (.ecologyDepartment, .takeHarmReductionMeasures),
     (.emergencyDepartment, .closeCooperation), (.emergencyDepartment, .informationSharing),
     (.emergencyDepartment, .coordinatedLinkage),
     (.emergencyDepartment, .jointResponse),
     (.emergencyDepartment, .takeHarmReductionMeasures),
     (.otherDepartment, .closeCooperation), (.otherDepartment, .informationSharing),
     (.otherDepartment, .coordinatedLinkage), (.otherDepartment, .jointResponse),
     (.otherDepartment, .takeHarmReductionMeasures),
     (.incidentGovernment, .notifyAdjacent),
     (.receivingGovernment, .startEmergencyResponse),
     (.receivingGovernment, .takeLinkageMeasures),
     (.relevantGovernment, .organizeAssessment),
     (.relevantGovernment, .publishAssessment)].all
       (fun p => chapterBasis.expected p.1 p.2) = true := by
  decide

theorem adjacent_government_no_chapter_power (act : PublicAct) :
    chapterBasis.expected .adjacentGovernment act = false := by
  cases act <;> rfl

@[legal_model] structure AuthorityRequest where
  actor : ChapterActor
  act : PublicAct
  otherLegalBasis : FactStatus

@[legal_model] def publicAuthority :
    LegalModel (AuthorityRequest → FactStatus) :=
  ⟨{ publicActs.reading with
     methods := [.literal, .systematic]
     conclusion := "公权力主体实施本章所列行为，以本章明示主体—事项对应或其他法律明文授权为限；未明示且无其他依据的，不得行使。"
     scopeNote := "体现公权力法无授权不可为的本章审查口径；不把所有未列举行为一概定为违法，其他法律授权与个案职权另核。"
     assumptions := ["将法无授权不可为作为审查本章授权表的建模口径；不是本章明文条文。"]
     externalFacts := ["其他法律是否另行授权该主体实施该行为。"] },
   fun r =>
     if chapterBasis.expected r.actor r.act then .established else r.otherLegalBasis⟩

theorem publicAuthority_iff (r : AuthorityRequest) :
    publicAuthority.expected r = .established ↔
      chapterBasis.expected r.actor r.act = true ∨
        r.otherLegalBasis = .established := by
  by_cases h : chapterBasis.expected r.actor r.act = true
  · simp [publicAuthority, h]
  · have hf : chapterBasis.expected r.actor r.act = false := by
      cases hb : chapterBasis.expected r.actor r.act <;> simp_all
    cases ho : r.otherLegalBasis <;> simp [publicAuthority, hf, ho]

theorem public_authority_requires_basis (r : AuthorityRequest)
    (h : chapterBasis.expected r.actor r.act = false)
    (ho : r.otherLegalBasis = .negated) :
    publicAuthority.expected r = .negated := by
  simp [publicAuthority, h, ho]

theorem private_no_public_power_by_chapter (act : PublicAct) :
    chapterBasis.expected .privateOperator act = false := by
  cases act <;> rfl

theorem private_public_power_requires_other_law (act : PublicAct) :
    publicAuthority.expected ⟨.privateOperator, act, .negated⟩ = .negated := by
  simp [publicAuthority, private_no_public_power_by_chapter]

theorem ecology_department_warning_boundary :
    chapterBasis.expected .ecologyDepartment .proposeWarning = true ∧
    chapterBasis.expected .ecologyDepartment .issueWarning = false := by
  decide

theorem local_government_warning_basis :
    chapterBasis.expected .localGovernment .issueWarning = true := by
  decide

@[legal_model] def privatePermitted :
    LegalModel (PrivateOperator → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 121 "1"
       "企业事业单位和其他生产经营者应当依法完善突发生态环境事件风险防控措施，开展隐患排查，及时消除隐患。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
         "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。",
         .relatedProvision, "第122条对私人主体亦为积极义务。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "2"
         "企业事业单位和其他生产经营者应当按照国家规定制定突发生态环境事件应急预案，报生态环境等有关部门备案。",
         .relatedProvision, "第123条第2款为预案制定与备案义务。"⟩]
     conclusion := "第120–126条对私人主体只设预防、准备、应急、协助和预案等积极义务，未设禁止规范；无其他法律禁止时，其行为不受本章禁止。"
     scopeNote := "仅就本章禁止规范而言，体现私人法无禁止皆可为；第121–123条积极义务不因本结论免除，其他法律禁止另核。"
     assumptions := ["将法无禁止皆可为作为审查本章私人规范边界的建模口径；不是本章明文条文。"]
     externalFacts := ["其他法律是否禁止该项行为。"] },
   fun _ otherProhibition => otherProhibition.not⟩

theorem privatePermitted_iff (who : PrivateOperator) (other : FactStatus) :
    privatePermitted.expected who other = other.not := by
  rfl

/-! ## 并列候选读法：不作默认选择 -/

@[legal_auxiliary "候选读法比较：避免可行时先避免、不可避免时减少的计算，不进入现行规则集"]
def priorityHarmCompliance (f : HarmReductionFacts) : FactStatus :=
  let trigger := (harmReduction.expected f).1
  trigger.and ((f.avoidFeasible.and f.avoid).or (f.avoidFeasible.not.and f.reduce))

@[legal_model] def literalHarmCandidate : Interpretation.Candidate HarmReductionFacts where
  id := "ecology-code-art122-avoid-or-reduce"
  provisionId := "cn_07_001:2026-08-15:122.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第122条"
             effectiveDate := some 20260815
             scopeNote := "按‘避免或者减少’为可就其一的选择关系理解；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => (harmReduction.expected f).2 = .established

@[legal_model] def priorityHarmCandidate : Interpretation.Candidate HarmReductionFacts where
  id := "ecology-code-art122-avoid-first-then-reduce"
  provisionId := "cn_07_001:2026-08-15:122.1"
  methods := [.purposive, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "第122条避免优先读法（候选）"
             effectiveDate := some 20260815
             scopeNote := "将避免或者减少理解为避免可行时须避免、避免不可行时以减少为限的候选解释；条文未明示先后，待复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f => priorityHarmCompliance f = .established

@[legal_model] def harmInterpretations (_ : HarmReductionFacts) :
    List (Interpretation.Candidate HarmReductionFacts) :=
  [literalHarmCandidate, priorityHarmCandidate]

@[legal_model] def harmInterpretationModel :
    LegalModel (HarmReductionFacts → List (Interpretation.Candidate HarmReductionFacts)) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 122 "1"
       "各级人民政府及其有关部门、企业事业单位和其他生产经营者，在自然灾害、事故灾难、公共卫生事件应急处置过程中，应当采取必要措施，避免或者减少对生态环境造成的危害。"
     methods := [.literal, .systematic]
     conclusion := "第122条避免或者减少义务存在选择关系与避免优先两项候选读法，均待法学复核。"
     scopeNote := "两项候选均未核验，均不进入现行规则集；模型不选择任一作为现行结论，不据此认定规范空白或缺陷。"
     externalFacts := ["具体事件类型、处置阶段与措施可行性。"] },
   harmInterpretations⟩

@[legal_auxiliary "合成比较用例：避免可行但仅采取减少措施"]
def avoidFeasibleButReduced : HarmReductionFacts :=
  { who := .enterprise
    context := fun t => match t with
      | .naturalDisaster => .established
      | .accidentDisaster => .negated
      | .publicHealth => .negated
    inResponse := .established
    avoid := .negated
    reduce := .established
    avoidFeasible := .established }

theorem harmCandidates_disagree_and_pending :
    harmInterpretationModel.expected avoidFeasibleButReduced =
      [literalHarmCandidate, priorityHarmCandidate] ∧
    Interpretation.DisagreeOn (fun _ : HarmReductionFacts => True)
      literalHarmCandidate.holds priorityHarmCandidate.holds ∧
    literalHarmCandidate.isCurrent = false ∧ priorityHarmCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨avoidFeasibleButReduced, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change (harmReduction.expected avoidFeasibleButReduced).2 = .established
    decide
  · intro h
    change priorityHarmCompliance avoidFeasibleButReduced = .established at h
    exact absurd h (by decide)

@[legal_auxiliary "合成比较用例：仅向上一级人民政府备案"]
def higherFiledOnly : LocalPlanFacts :=
  { formulated := .established, filedWithHigherGovernment := .established,
    filedWithEcologyDepartment := .negated }

@[legal_model] def higherFilingCandidate : Interpretation.Candidate LocalPlanFacts where
  id := "ecology-code-art123-local-plan-file-higher-government"
  provisionId := "cn_07_001:2026-08-15:123.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第123条第1款"
             effectiveDate := some 20260815
             scopeNote := "将按照规定备案理解为向上一级人民政府备案的候选解释；具体规定待复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f =>
    let r := localPlan.expected f
    r.formulated = .established ∧ r.filedHigher = .established

@[legal_model] def ecologyFilingCandidate : Interpretation.Candidate LocalPlanFacts where
  id := "ecology-code-art123-local-plan-file-ecology-department"
  provisionId := "cn_07_001:2026-08-15:123.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "第123条第1款备案机关（候选）"
             effectiveDate := some 20260815
             scopeNote := "将按照规定备案理解为向生态环境主管部门备案的候选解释；具体规定待复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f =>
    let r := localPlan.expected f
    r.formulated = .established ∧ r.filedEcology = .established

@[legal_model] def localPlanInterpretations (_ : LocalPlanFacts) :
    List (Interpretation.Candidate LocalPlanFacts) :=
  [higherFilingCandidate, ecologyFilingCandidate]

@[legal_model] def localPlanInterpretationModel :
    LegalModel (LocalPlanFacts → List (Interpretation.Candidate LocalPlanFacts)) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 123 "1"
       "国务院组织制定国家突发生态环境事件应急预案并组织实施。县级以上地方人民政府应当制定本行政区域的突发生态环境事件应急预案并按照规定备案。"
     methods := [.literal, .systematic]
     conclusion := "第123条第1款按照规定备案的接收机关存在向上级人民政府或生态环境主管部门备案两种候选读法，均待法学复核。"
     scopeNote := "两项候选均未核验，均不进入现行规则集；不擅自指定默认备案机关，不认定规范空白或缺陷。"
     externalFacts := ["国家规定对地方人民政府应急预案备案机关的具体要求。"] },
   localPlanInterpretations⟩

theorem localPlanCandidates_disagree_and_pending :
    localPlanInterpretationModel.expected higherFiledOnly =
      [higherFilingCandidate, ecologyFilingCandidate] ∧
    Interpretation.DisagreeOn (fun _ : LocalPlanFacts => True)
      higherFilingCandidate.holds ecologyFilingCandidate.holds ∧
    higherFilingCandidate.isCurrent = false ∧ ecologyFilingCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨higherFiledOnly, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change (localPlan.expected higherFiledOnly).formulated = .established ∧
      (localPlan.expected higherFiledOnly).filedHigher = .established
    decide
  · intro h
    change (localPlan.expected higherFiledOnly).formulated = .established ∧
      (localPlan.expected higherFiledOnly).filedEcology = .established at h
    exact absurd h (by decide)

@[legal_model] structure PublicPowerCase where
  actor : ChapterActor
  otherLegalBasis : FactStatus

@[legal_model] def selfBasisWarningCandidate :
    Interpretation.Candidate PublicPowerCase where
  id := "ecology-code-art124-warning-article-self-basis"
  provisionId := "cn_07_001:2026-08-15:124.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第124条第1款"
             effectiveDate := some 20260815
             scopeNote := "将依法及时发布预警理解为第124条本身即提供发布依据的候选解释；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    publicAuthority.expected ⟨c.actor, .issueWarning, c.otherLegalBasis⟩ = .established

@[legal_model] def separateLawWarningCandidate :
    Interpretation.Candidate PublicPowerCase where
  id := "ecology-code-art124-warning-other-law-basis"
  provisionId := "cn_07_001:2026-08-15:124.1"
  methods := [.systematic, .purposive]
  basis := { kind := .statutoryText
             sourceTitle := "第124条第1款依法发布预警的限缩读法（候选）"
             effectiveDate := some 20260815
             scopeNote := "将依法解释为发布预警须另有其他法律授权，第124条本身不单独提供发布权限的候选解释；待复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    let r := publicAuthority.expected ⟨c.actor, .issueWarning, c.otherLegalBasis⟩
    r = .established ∧ c.otherLegalBasis = .established

@[legal_model] def warningBasisInterpretations (_ : PublicPowerCase) :
    List (Interpretation.Candidate PublicPowerCase) :=
  [selfBasisWarningCandidate, separateLawWarningCandidate]

@[legal_model] def warningBasisInterpretationModel :
    LegalModel (PublicPowerCase → List (Interpretation.Candidate PublicPowerCase)) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 124 "1"
       "县级以上人民政府应当建立健全突发生态环境事件监测预警机制，组织制定预警方案；生态环境受到损害，可能影响公众健康和生态安全时，依法及时发布预警信息，启动应急措施。"
     methods := [.literal, .systematic]
     conclusion := "第124条依法发布预警信息的权限依据存在本章自身授权与另需其他法律授权两项候选读法，均待法学复核。"
     scopeNote := "两项候选均未核验；不据此认定立法缺陷，也不以无权为由否定依法启动应急措施。"
     externalFacts := ["其他法律是否就预警信息发布作出授权规定。"] },
   warningBasisInterpretations⟩

@[legal_auxiliary "合成比较用例：地方人民政府无其他法律授权时发布预警"]
def localGovernmentWarningCase : PublicPowerCase :=
  { actor := .localGovernment, otherLegalBasis := .negated }

theorem warningBasisCandidates_disagree_and_pending :
    warningBasisInterpretationModel.expected localGovernmentWarningCase =
      [selfBasisWarningCandidate, separateLawWarningCandidate] ∧
    Interpretation.DisagreeOn (fun _ : PublicPowerCase => True)
      selfBasisWarningCandidate.holds separateLawWarningCandidate.holds ∧
    selfBasisWarningCandidate.isCurrent = false ∧
    separateLawWarningCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨localGovernmentWarningCase, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change publicAuthority.expected ⟨ChapterActor.localGovernment, PublicAct.issueWarning,
      FactStatus.negated⟩ = .established
    decide
  · intro h
    change (publicAuthority.expected ⟨ChapterActor.localGovernment, PublicAct.issueWarning,
        FactStatus.negated⟩ = .established ∧
      (FactStatus.negated : FactStatus) = .established) at h
    exact absurd h (by decide)

@[legal_model] structure RelevanceCase where
  isIncidentGovernment : FactStatus
  isOtherRelevantGovernment : FactStatus
  responseEnded : FactStatus
  organized : FactStatus
  impact : FactStatus
  loss : FactStatus
  published : FactStatus

@[legal_model] def incidentOnlyAssessmentCandidate :
    Interpretation.Candidate RelevanceCase where
  id := "ecology-code-art126-assessment-incident-government-only"
  provisionId := "cn_07_001:2026-08-15:126.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第126条第1款"
             effectiveDate := some 20260815
             scopeNote := "将有关人民政府限定为第125条语境下的事发地人民政府的候选解释；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    let f : AssessmentFacts :=
      { isRelevantGovernment := c.isIncidentGovernment
        responseEnded := c.responseEnded
        organized := c.organized
        impact := c.impact
        loss := c.loss
        published := c.published }
    (postEventAssessment.expected f).publicationComplete = .established

@[legal_model] def anyRelevantAssessmentCandidate :
    Interpretation.Candidate RelevanceCase where
  id := "ecology-code-art126-assessment-any-relevant-government"
  provisionId := "cn_07_001:2026-08-15:126.1"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "第126条第1款有关人民政府（候选）"
             effectiveDate := some 20260815
             scopeNote := "将有关人民政府理解为依法负有评估职责的政府（含事发地以外其他有关政府）的候选解释；待复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    let f : AssessmentFacts :=
      { isRelevantGovernment := c.isIncidentGovernment.or c.isOtherRelevantGovernment
        responseEnded := c.responseEnded
        organized := c.organized
        impact := c.impact
        loss := c.loss
        published := c.published }
    (postEventAssessment.expected f).publicationComplete = .established

@[legal_model] def assessmentInterpretations (_ : RelevanceCase) :
    List (Interpretation.Candidate RelevanceCase) :=
  [incidentOnlyAssessmentCandidate, anyRelevantAssessmentCandidate]

@[legal_model] def assessmentInterpretationModel :
    LegalModel (RelevanceCase → List (Interpretation.Candidate RelevanceCase)) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 126 "1"
       "突发生态环境事件应急处置工作结束后，有关人民政府应当立即组织评估事件造成的生态环境影响和损失，并及时公布评估结果。"
     methods := [.literal, .systematic]
     conclusion := "第126条有关人民政府的范围存在仅限事发地人民政府与包括其他有关人民政府两项候选读法，均待法学复核。"
     scopeNote := "两项候选均未核验；不擅自将有关限缩或扩张为某一级政府，不据此认定立法缺陷。"
     externalFacts := ["具体事件中何级、何地人民政府属于有关人民政府。"] },
   assessmentInterpretations⟩

@[legal_auxiliary "合成比较用例：非事发地但依法负有评估职责的政府"]
def otherRelevantGovernmentCase : RelevanceCase :=
  { isIncidentGovernment := .negated
    isOtherRelevantGovernment := .established
    responseEnded := .established
    organized := .established
    impact := .established
    loss := .established
    published := .established }

theorem assessmentCandidates_disagree_and_pending :
    assessmentInterpretationModel.expected otherRelevantGovernmentCase =
      [incidentOnlyAssessmentCandidate, anyRelevantAssessmentCandidate] ∧
    Interpretation.DisagreeOn (fun _ : RelevanceCase => True)
      incidentOnlyAssessmentCandidate.holds anyRelevantAssessmentCandidate.holds ∧
    incidentOnlyAssessmentCandidate.isCurrent = false ∧
    anyRelevantAssessmentCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨otherRelevantGovernmentCase, trivial, Or.inr ⟨?_, ?_⟩⟩
  · change (postEventAssessment.expected
      { isRelevantGovernment := FactStatus.negated.or FactStatus.established
        responseEnded := FactStatus.established
        organized := FactStatus.established
        impact := FactStatus.established
        loss := FactStatus.established
        published := FactStatus.established }).publicationComplete = .established
    decide
  · intro h
    change (postEventAssessment.expected
      { isRelevantGovernment := FactStatus.negated
        responseEnded := FactStatus.established
        organized := FactStatus.established
        impact := FactStatus.established
        loss := FactStatus.established
        published := FactStatus.established }).publicationComplete = .established at h
    exact absurd h (by decide)

theorem candidateMetadata :
    literalHarmCandidate.basis.effectiveDate = some 20260815 ∧
    priorityHarmCandidate.basis.effectiveDate = some 20260815 ∧
    higherFilingCandidate.basis.effectiveDate = some 20260815 ∧
    ecologyFilingCandidate.basis.effectiveDate = some 20260815 ∧
    selfBasisWarningCandidate.basis.effectiveDate = some 20260815 ∧
    separateLawWarningCandidate.basis.effectiveDate = some 20260815 ∧
    incidentOnlyAssessmentCandidate.basis.effectiveDate = some 20260815 ∧
    anyRelevantAssessmentCandidate.basis.effectiveDate = some 20260815 := by
  decide

theorem source_article_anchors :
    [coordinationDepartments.provision.article, coordination.provision.article,
     privateOperators.provision.article, riskPreventionDuties.provision.article,
     riskPrevention.provision.article, emergencyPreparationDuties.provision.article,
     emergencyPreparation.provision.article, incidentResponseDuties.provision.article,
     incidentResponse.provision.article, emergencyTypes.provision.article,
     harmActors.provision.article, harmReduction.provision.article,
     planSubjects.provision.article, nationalPlan.provision.article,
     localPlan.provision.article, enterprisePlan.provision.article,
     warningActors.provision.article, monitoringWarning.provision.article,
     riskJudgment.provision.article, crossBorderRelations.provision.article,
     crossBorderScope.provision.article, crossBorderNotice.provision.article,
     receivingResponse.provision.article, assessmentElements.provision.article,
     postEventAssessment.provision.article, assessmentUses.provision.article,
     assessmentUse.provision.article, chapterActors.provision.article,
     publicActs.provision.article, publicActVocabulary.provision.article,
     chapterBasis.provision.article, publicAuthority.provision.article,
     privatePermitted.provision.article, harmInterpretationModel.provision.article,
     localPlanInterpretationModel.provision.article,
     warningBasisInterpretationModel.provision.article,
     assessmentInterpretationModel.provision.article] =
    [120, 120, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122,
     123, 123, 123, 123, 124, 124, 124, 125, 125, 125, 125, 126, 126, 126, 126,
     120, 120, 120, 120, 120, 121, 122, 123, 124, 126] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.EmergencyResponse
