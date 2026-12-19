import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》绿色低碳发展：清洁生产与企业义务

《中华人民共和国生态环境法典》自 2026-08-15 施行，全国法律目录标识 `cn_07_001`
（`CnLawNational.S.Ecology.S001`）。条文逐字取自仓库锚点
`lexifina/china-law@8cfb75cfc5`（`法律/生态环境法典/第0XXX条.md`）。

本模块建模第 965 条技术改造清洁生产措施、第 966 条资源消耗与废弃物监测及清洁生产
审核、第 967 条强制性清洁生产审核的触发与报告公开及监督检查、第 968 条自愿协议与
部门公布义务、第 969 条产品主体构件材料成分标准牌号标注义务。第 938–964 条与第
970 条以国家政策、规划、财政、标准、目录、支持服务体系及“鼓励”“支持”“倡导”
为主，未作为可判定的私人义务或禁令建模；第 949 条公共机构、企业与公民的绿色低碳
倡导性要求亦未强行转为具体可判定义务。详见双语映射文档。

模型口径：所有输入事实使用三值 `FactStatus`（`.established` 证实、`.negated` 否定、
`.undetermined` 未核定），强 Kleene 联结词保持未定。未核定事实不推定为合规，也不
推定为违反。第 967 条第 3 款“但涉及商业秘密的除外”的适用范围存在两种合法读法，
分别建模并保留未核验候选解释；两读法冲突或未定时，共识结果保持未定。国家规定、
技术规范、有毒有害、必要、便于公众知晓、指定产品、商业秘密及机关职责范围均由外部
核定，不发明阈值、名录或具体机关。各条“不满足”仅指本条义务未获满足，不直接等同
于行政处罚或其他法律责任成立。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.CircularGreenDevelopment
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑否定为证实的等价变换，供义务不满足与定义条件证明复用"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的等价变换，供义务适用与履行证明复用"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定当且仅当至少一项为否定"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为证实当且仅当至少一项为证实"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为否定当且仅当两项均为否定"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "两候选读法一致时取共同三值结果，冲突或未定时保持未定"]
private def consensusStatus : FactStatus → FactStatus → FactStatus
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "共识函数对相同输入返回该输入本身，供读法一致证明复用"]
private theorem consensusStatus_self (a : FactStatus) : consensusStatus a a = a := by
  cases a <;> rfl

/-! ## 第965条：企业技术改造过程中的清洁生产措施 -/

/-- 同一企业在本次技术改造中的事实。四项措施分别取证，不以一项满足替代其余各项；
“无毒无害或者低毒低害”“资源利用率高、污染物和温室气体产生量少”“能够达到排放标准
和总量控制指标”等开放判断交由外部核定。 -/
@[legal_model] structure TransformationFacts where
  /-- 主体为企业。 -/
  enterprise : FactStatus := .undetermined
  /-- 正在实施技术改造。 -/
  technicalTransformation : FactStatus := .undetermined
  /-- 第（一）项：采用无毒无害或者低毒低害的原料，替代毒性大、危害严重的原料。 -/
  cleanInputSubstitution : FactStatus := .undetermined
  /-- 第（二）项：采用资源利用率高、污染物和温室气体产生量少的工艺和设备，替代旧工艺设备。 -/
  efficientProcessSubstitution : FactStatus := .undetermined
  /-- 第（三）项：对生产过程中产生的废弃物进行综合利用。 -/
  wasteUtilization : FactStatus := .undetermined
  /-- 第（四）项：采用能够达到排放标准和重点污染物排放总量控制指标的污染防治技术。 -/
  pollutionControlTechnology : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure TransformationResult where
  /-- 第965条的适用前提是否成立。 -/
  applies : FactStatus
  /-- 在第965条适用前提成立时，是否至少有一项清洁生产措施未获满足。 -/
  violation : FactStatus
  deriving DecidableEq

/-- 第965条：企业在技术改造过程中应同时落实四项清洁生产措施。本模型将四项措施并列表述，
任一项被否定即成立本条义务不满足；未核定措施不推定违反，未进行技术改造或非企业不适用。 -/
@[legal_model] def cleanProductionMeasures :
    LegalModel (TransformationFacts → TransformationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 965, "1"⟩,
        "企业在进行技术改造过程中，应当采取以下清洁生产措施：\n（一）采用无毒无害或者低毒低害的原料，替代毒性大、危害严重的原料；\n（二）采用资源利用率高、污染物和温室气体产生量少的工艺和设备，替代资源利用率低、污染物和温室气体产生量多的工艺和设备；\n（三）对生产过程中产生的废弃物进行综合利用；\n（四）采用能够达到国家或者地方规定的污染物排放标准和污染物排放总量控制指标的污染防治技术。"⟩
     methods := [.literal]
     conclusion := "企业在进行技术改造过程中，应当采取本条列举的四项清洁生产措施；四项措施并列，任一项未获满足即成立本条义务不满足。"
     scopeNote := "仅判断第965条技术改造过程中的清洁生产措施义务。主体限于企业且以正在进行技术改造为前提；未进行技术改造或非企业不适用。各项替代或利用要求的具体技术适用性、原料或工艺的毒害与资源效率比较、废弃物综合利用方式、污染防治技术能否达标并满足总量控制指标，均由外部核定。本条不规定处罚，也不判断技术改造项目审批或其他法律责任。"
     externalFacts := ["是否为企业、是否正在进行技术改造、四项清洁生产措施各自是否落实，包括是否使用需替代的毒性大或危害严重原料、低资源利用率工艺设备，以及污染物排放标准与重点污染物排放总量控制指标。"] },
   fun f =>
     let applies := f.enterprise.and f.technicalTransformation
     let measures := f.cleanInputSubstitution.and
       (f.efficientProcessSubstitution.and
         (f.wasteUtilization.and f.pollutionControlTechnology))
     { applies := applies
       violation := applies.and measures.not }⟩

/-- 第965条的适用前提与义务不满足边界：四项措施均被证实才排除不满足；任一项被否定即
成立不满足；适用前提被否定时不适用且不成立不满足；任一要件未核定且无否定要件时，
不满足保持未定。 -/
theorem cleanProductionMeasures_iff (f : TransformationFacts) :
    ((cleanProductionMeasures.expected f).applies = .established ↔
      f.enterprise = .established ∧ f.technicalTransformation = .established) ∧
    ((cleanProductionMeasures.expected f).violation = .established ↔
      f.enterprise = .established ∧ f.technicalTransformation = .established ∧
        (f.cleanInputSubstitution = .negated ∨ f.efficientProcessSubstitution = .negated ∨
         f.wasteUtilization = .negated ∨ f.pollutionControlTechnology = .negated)) ∧
    ((cleanProductionMeasures.expected f).violation = .negated ↔
      f.enterprise = .negated ∨ f.technicalTransformation = .negated ∨
        (f.cleanInputSubstitution = .established ∧
         f.efficientProcessSubstitution = .established ∧
         f.wasteUtilization = .established ∧
         f.pollutionControlTechnology = .established)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cleanProductionMeasures, FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, not_negated_iff, and_assoc, or_assoc]

-- 非企业或未进行技术改造不适用；四项措施均已满足时不成立不满足；任一项否定支配另一项
-- 未核定仍成立不满足；一项未核定而其余满足时保持未定。
example :
    let active : TransformationFacts :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    let pending : TransformationFacts :=
      ⟨.established, .established, .established, .established, .established, .undetermined⟩
    let missing : TransformationFacts :=
      ⟨.established, .established, .negated, .undetermined, .established, .established⟩
    let outside : TransformationFacts :=
      ⟨.established, .negated, .negated, .negated, .negated, .negated⟩
    (cleanProductionMeasures.expected active).violation = .negated ∧
    (cleanProductionMeasures.expected pending).violation = .undetermined ∧
    (cleanProductionMeasures.expected missing).violation = .established ∧
    (cleanProductionMeasures.expected outside).applies = .negated ∧
    (cleanProductionMeasures.expected outside).violation = .negated := by
  decide

/-! ## 第966条：企业监测与清洁生产审核 -/

/-- 同一企业对生产和服务过程的监测与清洁生产审核事实。资源消耗监测与废弃物产生监测
分别取证；“根据需要”是否需要审核由外部核定。 -/
@[legal_model] structure MonitoringFacts where
  /-- 主体为企业。 -/
  enterprise : FactStatus := .undetermined
  /-- 已对生产和服务过程中的资源消耗情况进行监测。 -/
  resourceConsumptionMonitored : FactStatus := .undetermined
  /-- 已对生产和服务过程中废弃物的产生情况进行监测。 -/
  wasteGenerationMonitored : FactStatus := .undetermined
  /-- 经核定需要实施清洁生产审核。 -/
  needAudit : FactStatus := .undetermined
  /-- 已对生产和服务实施清洁生产审核。 -/
  auditImplemented : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure MonitoringResult where
  /-- 第966条第1款项下监测义务是否适用。 -/
  monitoringApplies : FactStatus
  /-- 监测义务是否未获满足。 -/
  monitoringViolation : FactStatus
  /-- 第966条第1款项下清洁生产审核义务是否适用。 -/
  auditApplies : FactStatus
  /-- 清洁生产审核义务是否未获满足。 -/
  auditViolation : FactStatus
  deriving DecidableEq

/-- 第966条第1款：企业应监测生产和服务过程中的资源消耗以及废弃物产生情况，并根据需要
对生产和服务实施清洁生产审核。监测与审核分别判断；“根据需要”未核定时不成立审核义务
违反。第2、3款关于加强结果应用及制定具体办法由国务院部门负责，本模型不将其转为
企业义务。 -/
@[legal_model] def monitoring :
    LegalModel (MonitoringFacts → MonitoringResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 966, "1"⟩,
        "企业应当对生产和服务过程中的资源消耗以及废弃物的产生情况进行监测，并根据需要对生产和服务实施清洁生产审核。"⟩
     methods := [.literal, .systematic]
     conclusion := "企业对生产和服务过程中的资源消耗与废弃物产生情况均负监测义务；清洁生产审核义务以经核定“需要”为前提，监测与审核两项义务分别判断。"
     scopeNote := "仅判断第966条第1款企业监测与清洁生产审核义务。资源消耗与废弃物产生两项监测并列，缺一即不满足该监测义务；“需要”清洁生产审核的具体判断标准与审核内容由外部核定，未核定需要时不成立审核义务违反。审核具体办法依第3款另行制定，本模型不代为规定。本条不直接规定处罚。"
     externalFacts := ["是否为企业、是否分别监测资源消耗与废弃物产生情况、是否经核定需要实施清洁生产审核、是否实际实施审核。"] },
   fun f =>
     let monitored := f.resourceConsumptionMonitored.and f.wasteGenerationMonitored
     let auditDuty := f.enterprise.and f.needAudit
     { monitoringApplies := f.enterprise
       monitoringViolation := f.enterprise.and monitored.not
       auditApplies := auditDuty
       auditViolation := auditDuty.and f.auditImplemented.not }⟩

/-- 第966条第1款的履行边界：两项监测须同时满足；任一被否定即监测义务不满足；未核定
或否定监测义务仅在有否定项时成立；审核义务以“需要”证实为前提，未核定时不成立违反，
监测与审核互不替代。 -/
theorem monitoring_iff (f : MonitoringFacts) :
    ((monitoring.expected f).monitoringApplies = .established ↔
      f.enterprise = .established) ∧
    ((monitoring.expected f).monitoringViolation = .established ↔
      f.enterprise = .established ∧
        (f.resourceConsumptionMonitored = .negated ∨
         f.wasteGenerationMonitored = .negated)) ∧
    ((monitoring.expected f).monitoringViolation = .negated ↔
      f.enterprise = .negated ∨
        (f.resourceConsumptionMonitored = .established ∧
         f.wasteGenerationMonitored = .established)) ∧
    ((monitoring.expected f).auditApplies = .established ↔
      f.enterprise = .established ∧ f.needAudit = .established) ∧
    ((monitoring.expected f).auditViolation = .established ↔
      f.enterprise = .established ∧ f.needAudit = .established ∧
        f.auditImplemented = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [monitoring, FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, not_negated_iff, and_assoc]

-- “根据需要”未核定时审核义务与违反均未定；审核已实施不能免除监测义务。
example :
    let pending : MonitoringFacts :=
      ⟨.established, .negated, .established, .undetermined, .negated⟩
    let auditDone : MonitoringFacts :=
      ⟨.established, .negated, .established, .established, .established⟩
    let noNeed : MonitoringFacts :=
      ⟨.established, .established, .established, .negated, .negated⟩
    (monitoring.expected pending).auditApplies = .undetermined ∧
    (monitoring.expected pending).auditViolation = .undetermined ∧
    (monitoring.expected auditDone).monitoringViolation = .established ∧
    (monitoring.expected auditDone).auditViolation = .negated ∧
    (monitoring.expected noNeed).auditApplies = .negated ∧
    (monitoring.expected noNeed).auditViolation = .negated := by
  decide

/-! ## 第967条第1款：强制性清洁生产审核的触发 -/

/-- 同一企业触发强制性清洁生产审核的事实。排放标准超标、重点污染物总量控制指标超标、
使用有毒有害原料、生产中排放有毒有害物质及国家规定的其他情形分别取证；“有毒有害”
与“国家规定的其他情形”由外部核定并转致相应规定。 -/
@[legal_model] structure MandatoryAuditFacts where
  /-- 主体为企业。 -/
  enterprise : FactStatus := .undetermined
  /-- 污染物排放超过国家或者地方规定的排放标准。 -/
  exceedsEmissionStandard : FactStatus := .undetermined
  /-- 超过重点污染物排放总量控制指标。 -/
  exceedsTotalControlTarget : FactStatus := .undetermined
  /-- 使用有毒有害原料进行生产。 -/
  usesToxicRawMaterials : FactStatus := .undetermined
  /-- 在生产中排放有毒有害物质。 -/
  emitsToxicSubstances : FactStatus := .undetermined
  /-- 国家规定应当实施强制性清洁生产审核的其他情形。 -/
  otherStateCircumstance : FactStatus := .undetermined
  /-- 已实施强制性清洁生产审核。 -/
  auditImplemented : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure MandatoryAuditResult where
  /-- 是否触发强制性清洁生产审核义务。 -/
  triggered : FactStatus
  /-- 触发后是否未实施强制性清洁生产审核。 -/
  violation : FactStatus
  deriving DecidableEq

/-- 第967条第1款：有下列情形之一的企业应实施强制性清洁生产审核。第（一）项按原文保留
“超标，或者虽未超标但超过重点污染物总量控制指标”两分支；第（二）项有毒有害原料生产
与排放有毒有害物质择一；第（三）项转致国家规定。第2款法律责任另按本法规定处理，本模型
不代替其作出实体判断。 -/
@[legal_model] def mandatoryAudit :
    LegalModel (MandatoryAuditFacts → MandatoryAuditResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "1"⟩,
        "有下列情形之一的企业，应当实施强制性清洁生产审核：\n（一）污染物排放超过国家或者地方规定的排放标准，或者虽未超过国家或者地方规定的排放标准，但超过重点污染物排放总量控制指标的；\n（二）使用有毒有害原料进行生产或者在生产中排放有毒有害物质的；\n（三）国家规定应当实施强制性清洁生产审核的其他情形。"⟩
     methods := [.literal, .systematic]
     conclusion := "企业具备第（一）至（三）项任一情形即应实施强制性清洁生产审核。第（一）项分“超过排放标准”与“虽未超过排放标准但超过重点污染物排放总量控制指标”两分支；第（二）项使用有毒有害原料生产或生产中排放有毒有害物质择一；第（三）项为国家规定的其他情形。"
     scopeNote := "仅判断第967条第1款强制性清洁生产审核的触发与实施。第（一）项第二分支以未超过排放标准为条件，排放标准事实未核定时不直接按总量控制指标超标认定触发；一旦排放标准核定，无论超标或不超标均可能依相应分支触发。第（二）项“有毒有害”范围由外部核定；第（三）项转致国家规定，不代替被转致规定确定具体情形。第2款“按照本法的规定承担法律责任”不作实体判断；第3、4款另见本模块相应模型。本条不直接规定具体处罚。"
     externalFacts := ["是否为企业、污染物排放是否超过国家或地方排放标准、是否超过重点污染物总量控制指标、是否使用有毒有害原料进行生产、是否在生产中排放有毒有害物质、是否属于国家规定的其他情形、是否实际实施强制性清洁生产审核。"] },
   fun f =>
     let pollutantBranch := f.exceedsEmissionStandard.or
       (f.exceedsEmissionStandard.not.and f.exceedsTotalControlTarget)
     let toxicBranch := f.usesToxicRawMaterials.or f.emitsToxicSubstances
     let triggered := f.enterprise.and
       (pollutantBranch.or (toxicBranch.or f.otherStateCircumstance))
     { triggered := triggered
       violation := triggered.and f.auditImplemented.not }⟩

/-- 第967条第1款的触发与实施边界：五类事实路径任一成立即触发；排放标准未核定而仅
总量控制指标超标时，严格按原文字面两分支保留未定，排放标准一经核定（超标或不超标）
即触发；触发后未实施审核成立义务不满足。 -/
theorem mandatoryAudit_iff (f : MandatoryAuditFacts) :
    ((mandatoryAudit.expected f).triggered = .established ↔
      f.enterprise = .established ∧
        (f.exceedsEmissionStandard = .established ∨
         (f.exceedsEmissionStandard = .negated ∧
          f.exceedsTotalControlTarget = .established) ∨
         f.usesToxicRawMaterials = .established ∨
         f.emitsToxicSubstances = .established ∨
         f.otherStateCircumstance = .established)) ∧
    ((mandatoryAudit.expected f).violation = .established ↔
      (mandatoryAudit.expected f).triggered = .established ∧
        f.auditImplemented = .negated) := by
  constructor
  · simp [mandatoryAudit, FactStatus.and_eq_established_iff, or_established_iff,
      not_established_iff, or_assoc]
  · simp [mandatoryAudit, FactStatus.and_eq_established_iff, not_established_iff]

-- 总量控制超标但排放标准未核定时严格保留未定；标准否定或证实均触发；仅使用有毒有害
-- 原料或仅排放有毒有害物质均触发；所有情形否定时不触发。
example :
    let pending : MandatoryAuditFacts :=
      ⟨.established, .undetermined, .established, .negated, .negated, .negated, .negated⟩
    let notOverStandard : MandatoryAuditFacts :=
      ⟨.established, .negated, .established, .negated, .negated, .negated, .negated⟩
    let overStandard : MandatoryAuditFacts :=
      ⟨.established, .established, .undetermined, .negated, .negated, .negated, .negated⟩
    let toxicRaw : MandatoryAuditFacts :=
      ⟨.established, .negated, .negated, .established, .negated, .negated, .negated⟩
    let toxicEmit : MandatoryAuditFacts :=
      ⟨.established, .negated, .negated, .negated, .established, .negated, .negated⟩
    let none : MandatoryAuditFacts :=
      ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated⟩
    (mandatoryAudit.expected pending).triggered = .undetermined ∧
    (mandatoryAudit.expected notOverStandard).triggered = .established ∧
    (mandatoryAudit.expected overStandard).triggered = .established ∧
    (mandatoryAudit.expected toxicRaw).triggered = .established ∧
    (mandatoryAudit.expected toxicEmit).triggered = .established ∧
    (mandatoryAudit.expected none).triggered = .negated := by
  decide

/-! ## 第967条第3款：审核结果报告、公开与商业秘密例外 -/

/-- 实施强制性清洁生产审核的企业报告、公开及商业秘密事实。向所在地县级以上地方人民
政府发展改革部门、生态环境部门报告分别取证；公开行为与便于公众知晓方式分别取证。 -/
@[legal_model] structure ReportingFacts where
  /-- 企业属于实施强制性清洁生产审核的企业（可由第967条第1款触发结果填入）。 -/
  mandatoryAuditEnterprise : FactStatus := .undetermined
  /-- 已向所在地县级以上地方人民政府发展改革部门报告审核结果。 -/
  reportedToDevelopmentReform : FactStatus := .undetermined
  /-- 已向所在地县级以上地方人民政府生态环境部门报告审核结果。 -/
  reportedToEcologyEnvironment : FactStatus := .undetermined
  /-- 已公开审核结果。 -/
  publicDisclosure : FactStatus := .undetermined
  /-- 公开方式便于公众知晓。 -/
  convenientMeans : FactStatus := .undetermined
  /-- 审核结果涉及商业秘密。 -/
  tradeSecret : FactStatus := .undetermined
  deriving DecidableEq

@[legal_auxiliary "两条并列部门报告是否均已履行的三值合取，仅合并事实，不承载法条判断"]
private def reportedBoth (f : ReportingFacts) : FactStatus :=
  f.reportedToDevelopmentReform.and f.reportedToEcologyEnvironment

@[legal_auxiliary "公开行为与便于公众知晓方式是否同时具备的三值合取，仅合并事实"]
private def disclosedAsRequired (f : ReportingFacts) : FactStatus :=
  f.publicDisclosure.and f.convenientMeans

@[legal_model] structure ReportingResult where
  /-- 报告义务是否适用。 -/
  reportApplies : FactStatus
  /-- 报告义务是否未获满足。 -/
  reportViolation : FactStatus
  /-- 公开义务是否适用。 -/
  disclosureApplies : FactStatus
  /-- 公开义务是否未获满足。 -/
  disclosureViolation : FactStatus
  deriving DecidableEq

/-- 第967条第3款读法A：句末“但涉及商业秘密的除外”仅限缩面向公众的公开与公众监督，
向发展改革、生态环境部门报告审核结果的义务不受商业秘密例外影响。两部门均在列，报告
须分别核实。列为未核验候选解释，不单独选定。 -/
@[legal_model] def reportingReadingA :
    LegalModel (ReportingFacts → ReportingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "3"⟩,
        "实施强制性清洁生产审核的企业，应当将审核结果向所在地县级以上地方人民政府发展改革、生态环境部门报告，并采取便于公众知晓的方式公开，接受公众监督，但涉及商业秘密的除外。"⟩
     methods := [.literal, .systematic]
     conclusion := "读法A将商业秘密除外限缩于公开与公众监督环节：企业仍须向发展改革、生态环境部门报告审核结果，但涉及商业秘密时可不向公众公开。"
     scopeNote := "第967条第3款并列候选读法之一，status 为 unverified，不作现行唯一规则。报告对象为所在地县级以上地方人民政府发展改革、生态环境部门，两部门分别核实；公开须实际公开且采取便于公众知晓的方式。"
     externalFacts := ["企业是否属于实施强制性清洁生产审核的企业、是否分别向发展改革部门和生态环境部门报告审核结果、是否公开审核结果、公开方式是否便于公众知晓、审核结果是否涉及商业秘密。"] },
   fun f =>
     let reportApplies := f.mandatoryAuditEnterprise
     let disclosureApplies := f.mandatoryAuditEnterprise.and f.tradeSecret.not
     { reportApplies := reportApplies
       reportViolation := reportApplies.and (reportedBoth f).not
       disclosureApplies := disclosureApplies
       disclosureViolation := disclosureApplies.and (disclosedAsRequired f).not }⟩

/-- 第967条第3款读法B：句末“但涉及商业秘密的除外”及于整句，涉及商业秘密时报告与公开
两项义务均除外。列为未核验候选解释，不单独选定。 -/
@[legal_model] def reportingReadingB :
    LegalModel (ReportingFacts → ReportingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "3"⟩,
        "实施强制性清洁生产审核的企业，应当将审核结果向所在地县级以上地方人民政府发展改革、生态环境部门报告，并采取便于公众知晓的方式公开，接受公众监督，但涉及商业秘密的除外。"⟩
     methods := [.literal]
     conclusion := "读法B将商业秘密除外及于整句：涉及商业秘密时，报告与公开两项义务均除外。"
     scopeNote := "第967条第3款并列候选读法之一，status 为 unverified，不作现行唯一规则。本读法不表示企业可以任意不报告；仅在审核结果涉及商业秘密经核实时发生除外效果。两部门报告与公开的具体履行事实仍分别核实。"
     externalFacts := ["企业是否属于实施强制性清洁生产审核的企业、审核结果是否涉及商业秘密、是否分别向发展改革部门和生态环境部门报告审核结果、是否公开审核结果、公开方式是否便于公众知晓。"] },
   fun f =>
     let reportApplies := f.mandatoryAuditEnterprise.and f.tradeSecret.not
     let disclosureApplies := f.mandatoryAuditEnterprise.and f.tradeSecret.not
     { reportApplies := reportApplies
       reportViolation := reportApplies.and (reportedBoth f).not
       disclosureApplies := disclosureApplies
       disclosureViolation := disclosureApplies.and (disclosedAsRequired f).not }⟩

@[legal_auxiliary "第967条第3款商业秘密除外范围两种候选读法的未核验候选解释投影"]
private def reportingCandidate (id : String)
    (reading : LegalModel (ReportingFacts → ReportingResult))
    (methods : List Interpretation.Method) (scope : String) :
    Interpretation.Candidate ReportingFacts where
  id := id
  provisionId := "cn_07_001:2026-08-15:967.3"
  methods := methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第九百六十七条第三款",
             effectiveDate := some 20260815, scopeNote := scope }
  status := .unverified
  applies := fun _ => True
  holds := fun f => (reading.expected f).reportViolation = .established

/-- 两种读法并列作为未核验候选解释，不选定其中任何一种为现行唯一规则。 -/
@[legal_model] def reportingCandidates :
    LegalModel (Interpretation.Candidate ReportingFacts ×
      Interpretation.Candidate ReportingFacts) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "3"⟩,
        "实施强制性清洁生产审核的企业，应当将审核结果向所在地县级以上地方人民政府发展改革、生态环境部门报告，并采取便于公众知晓的方式公开，接受公众监督，但涉及商业秘密的除外。"⟩
     methods := [.literal, .systematic]
     conclusion := "第967条第3款“但涉及商业秘密的除外”的适用范围存在两种并列候选读法：读法A限缩于公开环节，读法B及于报告与公开整句；两者均未经有权解释确认，不单独选定。"
     scopeNote := "仅列读法A与读法B，二者 status 均为 unverified；两读法一致时由共识模型取共同结果，冲突或未定时保持未定。商业秘密范围、报告对象及公开方式由外部核定。"
     externalFacts := ["企业是否属于实施强制性清洁生产审核的企业、审核结果是否涉及商业秘密、是否向发展改革部门和生态环境部门报告、是否公开及方式是否便于公众知晓。"] },
   (reportingCandidate "967.3.exception-disclosure-only" reportingReadingA
      [.literal, .systematic] "商业秘密除外仅适用于面向公众的公开与公众监督，不适用于向主管部门报告。",
    reportingCandidate "967.3.exception-whole-sentence" reportingReadingB
      [.literal] "商业秘密除外及于报告与公开整句，涉及商业秘密时两项义务均除外。")⟩

/-- 共识模型：两读法一致时取共同三值结果，冲突或未定时保持未定。 -/
@[legal_model] def reportingConsensus :
    LegalModel (ReportingFacts → ReportingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "3"⟩,
        "实施强制性清洁生产审核的企业，应当将审核结果向所在地县级以上地方人民政府发展改革、生态环境部门报告，并采取便于公众知晓的方式公开，接受公众监督，但涉及商业秘密的除外。"⟩
     methods := [.literal, .systematic]
     conclusion := "两候选读法并列且均未核验时，只有两读法共同成立的结果才成立；涉及商业秘密且未报告时两读法就报告义务是否违反发生分歧，共识结果保持未定。"
     scopeNote := "共享结论取两候选读法的共同三值结果，不选定任一读法为唯一现行规则，不将例外范围争点定性为立法缺陷。不涉及商业秘密时两读法一致；公开义务在商业秘密核实时两读法均不适用。"
     externalFacts := ["企业是否属于实施强制性清洁生产审核的企业、审核结果是否涉及商业秘密、是否向发展改革部门和生态环境部门报告、是否公开及方式是否便于公众知晓。"] },
   fun f =>
     let a := reportingReadingA.expected f
     let b := reportingReadingB.expected f
     { reportApplies := consensusStatus a.reportApplies b.reportApplies
       reportViolation := consensusStatus a.reportViolation b.reportViolation
       disclosureApplies := consensusStatus a.disclosureApplies b.disclosureApplies
       disclosureViolation := consensusStatus a.disclosureViolation b.disclosureViolation }⟩

/-- 第967条第3款的报告与公开边界：读法A下报告须同时向两个列名部门履行，任一部门被
否定即报告不满足；公开须实际公开且方式便于公众知晓；不涉及商业秘密时两读法与共识
一致；读法B下报告义务同样以不涉及商业秘密为条件。 -/
theorem reporting_iff (f : ReportingFacts) :
    ((reportingReadingA.expected f).reportApplies =
      f.mandatoryAuditEnterprise) ∧
    ((reportingReadingA.expected f).reportViolation = .established ↔
      f.mandatoryAuditEnterprise = .established ∧
        (f.reportedToDevelopmentReform = .negated ∨
         f.reportedToEcologyEnvironment = .negated)) ∧
    ((reportingReadingA.expected f).disclosureApplies =
      f.mandatoryAuditEnterprise.and f.tradeSecret.not) ∧
    ((reportingReadingA.expected f).disclosureViolation = .established ↔
      f.mandatoryAuditEnterprise = .established ∧ f.tradeSecret = .negated ∧
        (f.publicDisclosure = .negated ∨ f.convenientMeans = .negated)) ∧
    ((reportingReadingB.expected f).reportApplies =
      f.mandatoryAuditEnterprise.and f.tradeSecret.not) ∧
    (f.tradeSecret = .negated →
      reportingConsensus.expected f = reportingReadingA.expected f ∧
      reportingReadingA.expected f = reportingReadingB.expected f) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · simp [reportingReadingA, reportedBoth, FactStatus.and_eq_established_iff,
      and_negated_iff, not_established_iff]
  · simp [reportingReadingA, disclosedAsRequired, FactStatus.and_eq_established_iff,
      and_negated_iff, not_established_iff, and_assoc]
  · intro ht
    have hAB : reportingReadingA.expected f = reportingReadingB.expected f := by
      simp [reportingReadingA, reportingReadingB, ht, FactStatus.not,
        FactStatus.and_established, reportedBoth, disclosedAsRequired]
    constructor
    · simp [reportingConsensus, reportingReadingA, reportingReadingB, ht,
        FactStatus.not, FactStatus.and_established, consensusStatus_self,
        reportedBoth, disclosedAsRequired]
    · exact hAB

/-- 商业秘密例外两读法分歧：企业属强制性审核企业、审核结果涉及商业秘密且未向两部门
报告时，读法A仍认定报告义务违反，读法B因除外不认定违反；两候选解释均未核验，共识
就报告违反保持未定，但两读法均不认定公开义务违反。 -/
theorem reporting_readings_disagree :
    Interpretation.DisagreeOn
      (fun f : ReportingFacts =>
        f.mandatoryAuditEnterprise = .established ∧ f.tradeSecret = .established ∧
        f.reportedToDevelopmentReform = .negated ∧
        f.reportedToEcologyEnvironment = .negated ∧
        f.publicDisclosure = .negated ∧ f.convenientMeans = .negated)
      reportingCandidates.expected.1.holds
      reportingCandidates.expected.2.holds ∧
    reportingCandidates.expected.1.status = .unverified ∧
    reportingCandidates.expected.2.status = .unverified ∧
    reportingCandidates.expected.1.isCurrent = false ∧
    reportingCandidates.expected.2.isCurrent = false ∧
    (reportingConsensus.expected
      ⟨.established, .negated, .negated, .negated, .negated, .established⟩).reportViolation =
        .undetermined ∧
    (reportingConsensus.expected
      ⟨.established, .negated, .negated, .negated, .negated, .established⟩).disclosureViolation =
        .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨.established, .negated, .negated, .negated, .negated, .established⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
    · decide
    · simp [reportingCandidates, reportingCandidate, reportingReadingA,
        reportedBoth, FactStatus.and, FactStatus.not]
    · intro h
      simp [reportingCandidates, reportingCandidate, reportingReadingB,
        reportedBoth, FactStatus.and, FactStatus.not] at h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## 第967条第4款：监督检查、评估验收与禁止收费 -/

/-- 县级以上地方人民政府有关部门对强制性清洁生产审核的监督、必要时评估验收、预算与
收费事实。评估验收“必要时可以组织”属于授权而非义务；费用纳入预算及禁止收费分别取证。 -/
@[legal_model] structure SupervisionFacts where
  /-- 主体为县级以上地方人民政府有关部门。 -/
  localDepartment : FactStatus := .undetermined
  /-- 已对企业实施强制性清洁生产审核的情况进行监督。 -/
  supervisionPerformed : FactStatus := .undetermined
  /-- 经核定必要时可以组织评估验收。 -/
  necessaryForEvaluation : FactStatus := .undetermined
  /-- 已组织对企业实施清洁生产的效果进行评估验收。 -/
  evaluationOrganized : FactStatus := .undetermined
  /-- 所需费用已纳入同级政府预算。 -/
  costsIncludedInBudget : FactStatus := .undetermined
  /-- 承担评估验收工作的部门或者单位向被评估验收企业收取费用。 -/
  evaluatorChargedFee : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure SupervisionResult where
  /-- 监督义务是否适用。 -/
  supervisionApplies : FactStatus
  /-- 监督义务是否未获满足。 -/
  supervisionViolation : FactStatus
  /-- 必要时组织评估验收是否属于授权（不是必须组织的义务）。 -/
  evaluationPermitted : FactStatus
  /-- 已组织评估验收时费用未纳入同级政府预算。 -/
  budgetViolation : FactStatus
  /-- 禁止收费义务是否被违反。 -/
  feeProhibitionViolation : FactStatus
  deriving DecidableEq

/-- 第967条第4款：县级以上地方人民政府有关部门应对企业实施强制性清洁生产审核情况
进行监督；必要时“可以”组织评估验收，属授权而非义务；评估验收所需费用纳入同级政府
预算；承担评估验收工作的部门或者单位不得向被评估验收企业收取费用。 -/
@[legal_model] def supervision :
    LegalModel (SupervisionFacts → SupervisionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 967, "4"⟩,
        "县级以上地方人民政府有关部门应当对企业实施强制性清洁生产审核的情况进行监督，必要时可以组织对企业实施清洁生产的效果进行评估验收，所需费用纳入同级政府预算。承担评估验收工作的部门或者单位不得向被评估验收企业收取费用。"⟩
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府有关部门负有监督强制性清洁生产审核情况的义务；必要时可以组织评估验收，该“可以”为授权而非强制义务；组织评估验收时费用纳入同级政府预算；承担评估验收工作的部门或者单位不得向被评估验收企业收费。"
     scopeNote := "仅判断第967条第4款监督、评估验收授权、预算与禁止收费。主体为县级以上地方人民政府有关部门，“有关部门”的具体范围由外部核定；“必要时”由外部核定。未组织评估验收不成立违反；未核定必要时组织评估验收授权仍成立但不得据此认定必须组织。收费禁止仅针对承担评估验收工作的部门或者单位向被评估验收企业收费，不禁止其他合法收费。"
     externalFacts := ["主体是否为县级以上地方人民政府有关部门、是否实施监督、是否必要组织评估验收、是否实际组织评估验收、所需费用是否纳入同级政府预算、承担评估验收工作的部门或者单位是否向被评估验收企业收取费用。"] },
   fun f =>
     let evaluationActive := f.localDepartment.and f.evaluationOrganized
     { supervisionApplies := f.localDepartment
       supervisionViolation := f.localDepartment.and f.supervisionPerformed.not
       evaluationPermitted := f.localDepartment.and f.necessaryForEvaluation
       budgetViolation := evaluationActive.and f.costsIncludedInBudget.not
       feeProhibitionViolation := evaluationActive.and f.evaluatorChargedFee }⟩

/-- 第967条第4款的监督、授权与禁令边界：监督未履行成立违反；评估验收须以主体适格
及必要为前提，属于授权而非义务；已组织评估验收时费用未纳入预算成立预算违反；承担
评估验收工作的部门或者单位向企业收费即成立收费禁止违反。 -/
theorem supervision_iff (f : SupervisionFacts) :
    ((supervision.expected f).supervisionApplies = .established ↔
      f.localDepartment = .established) ∧
    ((supervision.expected f).supervisionViolation = .established ↔
      f.localDepartment = .established ∧ f.supervisionPerformed = .negated) ∧
    ((supervision.expected f).evaluationPermitted = .established ↔
      f.localDepartment = .established ∧ f.necessaryForEvaluation = .established) ∧
    ((supervision.expected f).budgetViolation = .established ↔
      f.localDepartment = .established ∧ f.evaluationOrganized = .established ∧
        f.costsIncludedInBudget = .negated) ∧
    ((supervision.expected f).feeProhibitionViolation = .established ↔
      f.localDepartment = .established ∧ f.evaluationOrganized = .established ∧
        f.evaluatorChargedFee = .established) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [supervision, FactStatus.and_eq_established_iff, not_established_iff,
      and_assoc]

-- “必要时可以组织”不是必须组织：必要且未组织时不成立预算或收费违反；已组织评估
-- 验收且收费即成立收费禁止违反；未核实时保持未定。
example :
    let notOrganized : SupervisionFacts :=
      ⟨.established, .established, .established, .negated, .negated, .established⟩
    let charged : SupervisionFacts :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    (supervision.expected notOrganized).evaluationPermitted = .established ∧
    (supervision.expected notOrganized).budgetViolation = .negated ∧
    (supervision.expected notOrganized).feeProhibitionViolation = .negated ∧
    (supervision.expected charged).budgetViolation = .negated ∧
    (supervision.expected charged).feeProhibitionViolation = .established := by
  decide

/-! ## 第968条：第967条第1款以外企业的自愿协议与部门公布义务 -/

/-- 第967条第1款规定以外的企业自愿签订协议的事实。第967条第1款情形是否成立由外部
核定或取该款触发结果；按国家规定与自愿签订分别核实。 -/
@[legal_model] structure AgreementFacts where
  /-- 主体为企业。 -/
  enterprise : FactStatus := .undetermined
  /-- 企业属于第967条第1款规定情形的企业。 -/
  subjectToMandatoryAudit : FactStatus := .undetermined
  /-- 符合国家规定的条件与程序。 -/
  stateRulesSatisfied : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure AgreementResult where
  /-- 是否属于第967条第1款规定以外的企业。 -/
  eligible : FactStatus
  /-- 是否享有第968条规定的自愿签订协议资格。 -/
  statutoryPermission : FactStatus
  deriving DecidableEq

/-- 第968条第1款：本法第967条第1款规定以外的企业可以按照国家规定，自愿与发展改革、
生态环境、工业和信息化部门签订节约资源、减少污染物排放的协议。“可以”为授权而非
义务；不签订不产生本条义务违反。第967条第1款情形的企业不享有本条规定的自愿协议
资格，但这不等于禁止其依其他规定签订协议。 -/
@[legal_model] def voluntaryAgreement :
    LegalModel (AgreementFacts → AgreementResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 968, "1"⟩,
        "本法第九百六十七条第一款规定以外的企业可以按照国家规定，自愿与发展改革、生态环境、工业和信息化部门签订节约资源、减少污染物排放的协议。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨mandatoryAudit.reading.source, .relatedProvision, "第967条第1款界定本条排除的企业范围。"⟩]
     conclusion := "第967条第1款规定以外的企业可以按照国家规定自愿与指定部门签订节约资源、减少污染物排放的协议；该规定为授权而非强制义务。"
     scopeNote := "仅判断第968条第1款自愿协议资格。属于第967条第1款规定情形的企业不享有本条规定的自愿协议资格；本条不包含禁止该类企业签订其他协议的规定。企业不签订本条协议不产生义务违反。国家规定、自愿性及具体签订条件由外部核定，部门范围限于发展改革、生态环境、工业和信息化部门。"
     externalFacts := ["是否为企业、是否属于第967条第1款规定情形、是否符合国家规定的条件与程序。"] },
   fun f =>
     let eligible := f.enterprise.and f.subjectToMandatoryAudit.not
     { eligible := eligible
       statutoryPermission := eligible.and f.stateRulesSatisfied }⟩

/-- 第968条第1款第二句部门公布事实。企业签订协议后，发展改革、生态环境、工业和信息化部门
应采取便于公众知晓的方式公布企业名称和节约资源、防治污染的成果。 -/
@[legal_model] structure PublicationFacts where
  /-- 负有公布职责的发展改革、生态环境、工业和信息化部门。 -/
  department : FactStatus := .undetermined
  /-- 企业已签订第968条第1款协议。 -/
  agreementSigned : FactStatus := .undetermined
  /-- 已公布企业名称。 -/
  namePublished : FactStatus := .undetermined
  /-- 已公布节约资源、防治污染的成果。 -/
  resultsPublished : FactStatus := .undetermined
  /-- 公布方式便于公众知晓。 -/
  convenientMeans : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure PublicationResult where
  /-- 公布义务是否适用。 -/
  dutyApplies : FactStatus
  /-- 公布义务是否未获满足。 -/
  violation : FactStatus
  deriving DecidableEq

/-- 第968条第1款第二句：发展改革、生态环境、工业和信息化部门应当采取便于公众知晓的方式，
公布签订协议企业的名称和节约资源、防治污染的成果。公布名称、公布成果与便于公众
知晓的方式三项并列。 -/
@[legal_model] def publication :
    LegalModel (PublicationFacts → PublicationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 968, "1"⟩,
        "发展改革、生态环境、工业和信息化部门应当采取便于公众知晓的方式，公布企业的名称和节约资源、防治污染的成果。"⟩
     methods := [.literal]
     supporting := [⟨voluntaryAgreement.reading.source, .relatedProvision, "第968条第1款界定签订自愿协议的企业；本款公布对象与该协议企业相连。"⟩]
     conclusion := "发展改革、生态环境、工业和信息化部门对签订第968条第1款协议的企业，应当采取便于公众知晓的方式公布企业名称和节约资源、防治污染的成果；三项要求并列。"
     scopeNote := "仅判断第968条第1款第二句部门公布义务。公布企业名称、公布成果与便于公众知晓方式三项均须满足；具体负责部门、公布渠道与范围由外部核定。本款不以企业申请或发生违法为前提，内容限于与自愿协议相关的企业名称和节约资源、防治污染成果。"
     externalFacts := ["负责公布的发展改革、生态环境、工业和信息化部门、企业是否签订协议、是否已公布企业名称、是否已公布节约资源防治污染成果、公布方式是否便于公众知晓。"] },
   fun f =>
     let duty := f.department.and f.agreementSigned
     let published := f.namePublished.and (f.resultsPublished.and f.convenientMeans)
     { dutyApplies := duty
       violation := duty.and published.not }⟩

/-- 第968条自愿协议与公布义务边界：自愿协议资格以企业属于第967条第1款规定以外为
条件，第967条第1款情形成立时本条资格被否定；资格是授权而非签订义务；部门公布义务
以协议已签订为前提，名称、成果与方式任一未满足即成立义务不满足。 -/
theorem voluntaryAgreementAndPublication_iff
    (a : AgreementFacts) (p : PublicationFacts) :
    ((voluntaryAgreement.expected a).eligible = .established ↔
      a.enterprise = .established ∧ a.subjectToMandatoryAudit = .negated) ∧
    ((voluntaryAgreement.expected a).statutoryPermission = .established ↔
      a.enterprise = .established ∧ a.subjectToMandatoryAudit = .negated ∧
        a.stateRulesSatisfied = .established) ∧
    ((publication.expected p).dutyApplies = .established ↔
      p.department = .established ∧ p.agreementSigned = .established) ∧
    ((publication.expected p).violation = .established ↔
      p.department = .established ∧ p.agreementSigned = .established ∧
        (p.namePublished = .negated ∨ p.resultsPublished = .negated ∨
         p.convenientMeans = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [voluntaryAgreement, publication, FactStatus.and_eq_established_iff,
      and_negated_iff, not_established_iff, and_assoc]

-- 第967条第1款情形成立的企业不享有第968条自愿协议资格；资格成立也不意味着必须
-- 签订；未签协议时部门公布义务不适用；已签协议但未公布成果即成立公布义务不满足。
example :
    let inScope : AgreementFacts := ⟨.established, .established, .established⟩
    let eligible : AgreementFacts := ⟨.established, .negated, .established⟩
    let signed : PublicationFacts :=
      ⟨.established, .established, .established, .negated, .established⟩
    let unsigned : PublicationFacts :=
      ⟨.established, .negated, .negated, .negated, .negated⟩
    (voluntaryAgreement.expected inScope).eligible = .negated ∧
    (voluntaryAgreement.expected inScope).statutoryPermission = .negated ∧
    (voluntaryAgreement.expected eligible).statutoryPermission = .established ∧
    (publication.expected signed).violation = .established ∧
    (publication.expected unsigned).dutyApplies = .negated ∧
    (publication.expected unsigned).violation = .negated := by
  decide

/-! ## 第969条：产品主体构件材料成分标准牌号标注 -/

/-- 同一企业生产产品的类别与标注事实。大型机电设备、机动运输工具与国务院工业和信息化
主管部门指定的其他产品分别取证；其他产品为开放指定类别，须外部核定。 -/
@[legal_model] structure MarkingFacts where
  /-- 主体为生产企业。 -/
  enterprise : FactStatus := .undetermined
  /-- 产品为大型机电设备。 -/
  largeElectromechanical : FactStatus := .undetermined
  /-- 产品为机动运输工具。 -/
  motorTransport : FactStatus := .undetermined
  /-- 产品为国务院工业和信息化主管部门指定的其他产品。 -/
  designatedOtherProduct : FactStatus := .undetermined
  /-- 已按照国务院标准化主管部门或者其授权机构制定的技术规范办理。 -/
  technicalSpecFollowed : FactStatus := .undetermined
  /-- 已在产品的主体构件上标注。 -/
  markedOnMainComponent : FactStatus := .undetermined
  /-- 已注明材料成分的标准牌号。 -/
  standardGradeMarked : FactStatus := .undetermined
  deriving DecidableEq

@[legal_model] structure MarkingResult where
  /-- 产品是否属于第969条规定的产品范围。 -/
  covered : FactStatus
  /-- 是否未满足第969条标注义务。 -/
  violation : FactStatus
  deriving DecidableEq

/-- 第969条：生产大型机电设备、机动运输工具以及国务院工业和信息化主管部门指定的其他
产品的企业，应当按照国务院标准化主管部门或者其授权机构制定的技术规范，在产品的主体
构件上注明材料成分的标准牌号。指定其他产品为开放类别，不封闭为明列两类。 -/
@[legal_model] def marking :
    LegalModel (MarkingFacts → MarkingResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 969, "1"⟩,
        "生产大型机电设备、机动运输工具以及国务院工业和信息化主管部门指定的其他产品的企业，应当按照国务院标准化主管部门或者其授权机构制定的技术规范，在产品的主体构件上注明材料成分的标准牌号。"⟩
     methods := [.literal, .systematic]
     conclusion := "生产大型机电设备、机动运输工具或者国务院工业和信息化主管部门指定的其他产品的企业，应当按照规定技术规范在产品主体构件上注明材料成分的标准牌号；三类产品任一类即属适用范围，第三类为开放指定类别。"
     scopeNote := "仅判断第969条产品范围与标注义务。产品范围须核对企业身份及产品属于大型机电设备、机动运输工具或国务院工业和信息化主管部门指定的其他产品；第三类指定范围由外部核定，不封闭为前两类。按技术规范、在主体构件上标注、注明材料成分的标准牌号三项并列；仅在其他位置标注、缺少标准牌号或未按技术规范均可导致不满足。技术规范内容、标准牌号及授权机构由外部核定。本条不直接规定处罚。"
     externalFacts := ["是否为企业、产品是否为大型机电设备、机动运输工具或国务院工业和信息化主管部门指定的其他产品、是否按照国务院标准化主管部门或其授权机构制定的技术规范、是否在产品主体构件上标注、是否注明材料成分的标准牌号。"] },
   fun f =>
     let productIncluded := f.largeElectromechanical.or
       (f.motorTransport.or f.designatedOtherProduct)
     let covered := f.enterprise.and productIncluded
     let markings := f.technicalSpecFollowed.and
       (f.markedOnMainComponent.and f.standardGradeMarked)
     { covered := covered
       violation := covered.and markings.not }⟩

/-- 第969条的产品范围与标注义务边界：三类产品任一类成立即纳入；指定其他产品未核定时
产品范围保持未定；非企业或三类产品均否定时不适用且不成立违反；按技术规范、主体构件
标注与注明标准牌号任一项被否定即成立义务不满足。 -/
theorem marking_iff (f : MarkingFacts) :
    ((marking.expected f).covered = .established ↔
      f.enterprise = .established ∧
        (f.largeElectromechanical = .established ∨
         f.motorTransport = .established ∨
         f.designatedOtherProduct = .established)) ∧
    ((marking.expected f).violation = .established ↔
      f.enterprise = .established ∧
        (f.largeElectromechanical = .established ∨
         f.motorTransport = .established ∨
         f.designatedOtherProduct = .established) ∧
        (f.technicalSpecFollowed = .negated ∨ f.markedOnMainComponent = .negated ∨
         f.standardGradeMarked = .negated)) := by
  constructor
  · simp [marking, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [marking, FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, or_established_iff, and_assoc]

-- 指定其他产品未核定时范围与违反均未定；仅机动运输工具即适用；非企业不适用；
-- 仅在非主体构件标注或漏注标准牌号即成立义务不满足。
example :
    let pending : MarkingFacts :=
      ⟨.established, .negated, .negated, .undetermined, .negated, .negated, .negated⟩
    let motor : MarkingFacts :=
      ⟨.established, .negated, .established, .negated, .established, .established, .established⟩
    let outside : MarkingFacts :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    let wrongPlace : MarkingFacts :=
      ⟨.established, .established, .negated, .negated, .established, .negated, .established⟩
    (marking.expected pending).covered = .undetermined ∧
    (marking.expected pending).violation = .undetermined ∧
    (marking.expected motor).violation = .negated ∧
    (marking.expected outside).covered = .negated ∧
    (marking.expected outside).violation = .negated ∧
    (marking.expected wrongPlace).violation = .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.CircularGreenDevelopment
