import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国生态环境法典》排污许可管理核心规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（现行有效），法律标识
`cn_07_001`。本模块只处理第 175 至 186 条中可判定的核心规则：第176条
（应当取得排污许可证的主体范围）、第180条（颁发排污许可证的条件）、
第182条（五年有效期与重新取得事由）、第183条（自行监测、管理台账与
五年最低保存期限）、第184条（重点管理自动监测设备安装联网、异常报告
与主管部门调查职责）、第185条（污染物排放信息公开与社会监督）。

引文逐字取自 `lexifina/china-law@8cfb75cfc5` 锚点的逐条正文，并与仓内
`CnLawNational/S/Ecology/S001`、`CnLawNational/N/Ecology/S001` 的结构
定位和全国人大现行有效法律目录对应。仅建模现行施行版，不追溯已废止的
单行法。

共用计算口径：
- 第175条的分类管理名录、第186条的排污登记表名录均由国务院生态环境
  主管部门拟订/制定并公布，属于外部配套规范；本模块不把名录制定或主管
  部门职责转换成私人禁止，也不自行补写名录外延。
- 第182条“五年”有效期与第183条“不得少于五年”最低保存期限均按公历
  五年计算（`CnLaw.Kernel.TimePeriod` 的 `.years 5`），不静默折算成
  1825 日等固定日数；起算日、具体到期日和外部事实保留未定。
- 三值事实 `FactStatus` 只回答各款所问：未核明的事实保持未定，不将
  未证实等同于否定；计数与期限采用精确整数和公历日期。

本模块不建立第177条主管机关日常监督管理职责、第178条申请受理机关
层级、第179条一般遵守义务、第181条许可证记载事项、第186条小型主体
登记表等条款的实体模型，分别由组织法、配套规范或专门专题处理；这些
条款与本模块的关系在双语映射文档中说明。本模块也不是对条文的独立
法学复核结论。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.PollutantDischargePermit
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 共用三值逻辑引理 -/

@[legal_auxiliary "三值逻辑析取确证条件，供并列事实的证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定确证条件，供义务履行与违反的证明复用"]
private theorem denied (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定后确认为否定，供最低义务违反的证明复用"]
private theorem denied_negated (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取否定条件，供必需条件清单的违反证明复用"]
private theorem both (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "布尔判定转三值事实的确证条件"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑合取确证条件（等式反向形式）"]
private theorem established_and_iff (a b : FactStatus) :
    FactStatus.established = a.and b ↔
      FactStatus.established = a ∧ FactStatus.established = b := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定项被否定时原项确立（等式反向形式）"]
private theorem negated_not_iff (a : FactStatus) :
    FactStatus.negated = a.not ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "有限事实清单中任一项被否定即确认合取不成立"]
private theorem all_negated_iff : ∀ (l : List FactStatus),
    FactStatus.all l = .negated ↔ ∃ v ∈ l, v = .negated := by
  intro l
  induction l with
  | nil => simp [FactStatus.all]
  | cons a l ih =>
    rw [FactStatus.all, both, ih]
    constructor
    · rintro (h | ⟨v, hv, hv'⟩)
      · exact ⟨a, by simp, h⟩
      · exact ⟨v, by simp [hv], hv'⟩
    · rintro ⟨v, hv, h⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl h
      · exact Or.inr ⟨v, hv', h⟩

@[legal_auxiliary "有限事实清单中存在成立项时确认析取整体成立"]
private theorem any_established_iff : ∀ (l : List FactStatus),
    (FactStatus.all (l.map FactStatus.not)).not = .established ↔
      ∃ v ∈ l, v = .established := by
  intro l
  rw [denied, all_negated_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨a, ha, hv'⟩ := List.mem_map.mp hv
    exact ⟨a, ha, (denied_negated a).mp (hv'.trans h)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨FactStatus.not .established, List.mem_map.mpr ⟨.established, ha, rfl⟩, rfl⟩

/-! ## 第176条 应当取得排污许可证的主体范围 -/

/-- 第176条明列主体类别。第（一）项分列两类单位，第（八）项分列
一类与二类电磁辐射设施运行单位；第（九）项为转致法律、行政法规的
开放兜底。 -/
@[legal_model, legal_non_action] inductive SubjectCategory where
  | industrialAir -- 排放工业废气或者有毒有害大气污染物的企业事业单位
  | centralHeatingCoal -- 集中供热设施的燃煤热源生产运营单位
  | waterDischarge -- 直接或者间接向水体排放工业废水、医疗污水的企业事业单位和其他生产经营者
  | urbanSewageOperator -- 城镇污水集中处理设施的运营单位
  | seaDischarge -- 直接向海洋排放工业废水、医疗污水的海岸工程和海洋工程单位
  | industrialSolidWaste -- 产生工业固体废物的单位
  | industrialNoise -- 排放工业噪声的企业事业单位和其他生产经营者
  | radioactiveMine -- 排放放射性废液或者产生放射性固体废物的伴生放射性矿开发利用单位
  | class1Electromagnetic -- 运行一类电磁辐射设施的企业事业单位
  | class2Electromagnetic -- 依法实行排污许可管理的运行二类电磁辐射设施的企业事业单位
  | otherByLaw -- 其他依照法律、行政法规规定实行排污许可管理的企业事业单位和其他生产经营者
  deriving DecidableEq

@[legal_model] def listedSubjects : LegalModel (List SubjectCategory) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1"
        "下列企业事业单位和其他生产经营者应当取得排污许可证："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.1"
          "（一）排放工业废气或者有毒有害大气污染物的企业事业单位和集中供热设施的燃煤热源生产运营单位；",
        .relatedProvision, "第（一）项含两类主体，分别核定。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.2"
          "（二）直接或者间接向水体排放工业废水、医疗污水的企业事业单位和其他生产经营者；",
        .relatedProvision, "第（二）项水体排放主体。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.3"
          "（三）城镇污水集中处理设施的运营单位；",
        .relatedProvision, "第（三）项城镇污水集中处理设施运营单位。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.4"
          "（四）直接向海洋排放工业废水、医疗污水的海岸工程和海洋工程单位；",
        .relatedProvision, "第（四）项海岸工程和海洋工程单位。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.5"
          "（五）产生工业固体废物的单位；",
        .relatedProvision, "第（五）项产生工业固体废物的单位。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.6"
          "（六）排放工业噪声的企业事业单位和其他生产经营者；",
        .relatedProvision, "第（六）项工业噪声排放主体。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.7"
          "（七）排放放射性废液或者产生放射性固体废物的伴生放射性矿开发利用单位；",
        .relatedProvision, "第（七）项伴生放射性矿开发利用单位。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.8"
          "（八）运行一类电磁辐射设施的企业事业单位和依法实行排污许可管理的运行二类电磁辐射设施的企业事业单位；",
        .relatedProvision, "第（八）项分列一类与依法实行排污许可管理的二类设施运行单位。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 176 "1.9"
          "（九）其他依照法律、行政法规规定实行排污许可管理的企业事业单位和其他生产经营者。",
        .relatedProvision, "第（九）项为转致法律、行政法规的开放兜底。"⟩]
     conclusion := "第（一）至（八）项为明列应当取得排污许可证的主体；第（一）项与第（八）项各含两类主体，第（九）项由法律、行政法规另行规定。"
     scopeNote := "仅列明应当取得排污许可证的主体范围，不自行确定重点/简化管理类别，也不推导分类管理名录外延；名录依第175条另行公布。" },
   [.industrialAir, .centralHeatingCoal, .waterDischarge, .urbanSewageOperator,
    .seaDischarge, .industrialSolidWaste, .industrialNoise, .radioactiveMine,
    .class1Electromagnetic, .class2Electromagnetic, .otherByLaw]⟩

@[legal_model] def subjectMapping : LegalModel.EnumerationMapping listedSubjects :=
  { entries := [
      ("排放工业废气或者有毒有害大气污染物的企业事业单位", [.industrialAir]),
      ("集中供热设施的燃煤热源生产运营单位", [.centralHeatingCoal]),
      ("直接或者间接向水体排放工业废水、医疗污水的企业事业单位和其他生产经营者", [.waterDischarge]),
      ("城镇污水集中处理设施的运营单位", [.urbanSewageOperator]),
      ("直接向海洋排放工业废水、医疗污水的海岸工程和海洋工程单位", [.seaDischarge]),
      ("产生工业固体废物的单位", [.industrialSolidWaste]),
      ("排放工业噪声的企业事业单位和其他生产经营者", [.industrialNoise]),
      ("排放放射性废液或者产生放射性固体废物的伴生放射性矿开发利用单位", [.radioactiveMine]),
      ("运行一类电磁辐射设施的企业事业单位", [.class1Electromagnetic]),
      ("运行二类电磁辐射设施的企业事业单位", [.class2Electromagnetic]),
      ("其他依照法律、行政法规规定实行排污许可管理的企业事业单位和其他生产经营者", [.otherByLaw])] }

/-- 同一主体各类别归属分别核定；第（八）项后段另须核实依法实行
排污许可管理；第（九）项须依法律、行政法规核实。 -/
@[legal_model] structure PermitSubjectFacts where
  industrialAir : FactStatus
  centralHeatingCoal : FactStatus
  waterDischarge : FactStatus
  urbanSewageOperator : FactStatus
  seaDischarge : FactStatus
  industrialSolidWaste : FactStatus
  industrialNoise : FactStatus
  radioactiveMine : FactStatus
  class1Electromagnetic : FactStatus
  class2Facility : FactStatus
  lawfullyPermitManaged : FactStatus
  otherByLaw : FactStatus

@[legal_model] def permitDuty : LegalModel (PermitSubjectFacts → FactStatus) :=
  ⟨{ source := listedSubjects.reading.source
     methods := [.literal, .systematic]
     conclusion := "任一明列主体类别成立即触发取得排污许可证的义务；第（八）项后段二类电磁辐射设施须依法实行排污许可管理；第（九）项由法律、行政法规的外部规定核定。"
     scopeNote := "只判断是否属于应当取得排污许可证的主体因而产生义务，不判断申请、审批、持证或违反后的行政责任。"
     externalFacts := ["各主体类别归属事实；二类电磁辐射设施是否依法实行排污许可管理；第（九）项其他主体是否依法律、行政法规实行排污许可管理。"] },
   fun x =>
     let conditions := listedSubjects.expected.map fun
       | .industrialAir => x.industrialAir
       | .centralHeatingCoal => x.centralHeatingCoal
       | .waterDischarge => x.waterDischarge
       | .urbanSewageOperator => x.urbanSewageOperator
       | .seaDischarge => x.seaDischarge
       | .industrialSolidWaste => x.industrialSolidWaste
       | .industrialNoise => x.industrialNoise
       | .radioactiveMine => x.radioactiveMine
       | .class1Electromagnetic => x.class1Electromagnetic
       | .class2Electromagnetic => x.class2Facility.and x.lawfullyPermitManaged
       | .otherByLaw => x.otherByLaw
     (FactStatus.all (conditions.map FactStatus.not)).not⟩

/-- 10类明列主体任一成立，即确认取得排污许可证的义务成立；
第（八）项二类电磁辐射设施须同时满足“依法实行排污许可管理”。 -/
theorem permitDuty_iff (x : PermitSubjectFacts) :
    permitDuty.expected x = .established ↔
      x.industrialAir = .established ∨
      x.centralHeatingCoal = .established ∨
      x.waterDischarge = .established ∨
      x.urbanSewageOperator = .established ∨
      x.seaDischarge = .established ∨
      x.industrialSolidWaste = .established ∨
      x.industrialNoise = .established ∨
      x.radioactiveMine = .established ∨
      x.class1Electromagnetic = .established ∨
      (x.class2Facility = .established ∧ x.lawfullyPermitManaged = .established) ∨
      x.otherByLaw = .established := by
  simp only [permitDuty, listedSubjects, any_established_iff]
  simp [eq_comm, established_and_iff]

/-- 仅属第（八）项二类电磁辐射设施时，义务状态等于“设施运行且依法
实行排污许可管理”的事实状态；仅属第（九）项时，义务状态等于外部
核定的法律、行政法规规定状态。 -/
theorem class2_and_residual_boundaries (s : FactStatus) :
    permitDuty.expected
      { industrialAir := .negated, centralHeatingCoal := .negated, waterDischarge := .negated,
        urbanSewageOperator := .negated, seaDischarge := .negated, industrialSolidWaste := .negated,
        industrialNoise := .negated, radioactiveMine := .negated, class1Electromagnetic := .negated,
        class2Facility := .established, lawfullyPermitManaged := s, otherByLaw := .negated } = s ∧
    permitDuty.expected
      { industrialAir := .negated, centralHeatingCoal := .negated, waterDischarge := .negated,
        urbanSewageOperator := .negated, seaDischarge := .negated, industrialSolidWaste := .negated,
        industrialNoise := .negated, radioactiveMine := .negated, class1Electromagnetic := .negated,
        class2Facility := .negated, lawfullyPermitManaged := .negated, otherByLaw := s } = s := by
  constructor <;> cases s <;> rfl

/-! ## 第180条 颁发排污许可证的条件 -/

/-- 第180条明列条件类别。第五项为法律、行政法规规定的其他条件的
开放转致。 -/
@[legal_model, legal_non_action] inductive IssuanceCondition where
  | environmentalImpactAssessment -- 已依法取得环评批准文件或已办理登记表备案
  | dischargeRequirements -- 污染物排放、重点污染物、技术规范、批准文件与总量控制指标等要求
  | pollutionFacility -- 污染防治设施可达浓度等要求或符合可行技术
  | selfMonitoringPlan -- 自行监测方案符合国家自行监测规范
  | otherLegal -- 法律、行政法规规定的其他条件
  deriving DecidableEq

@[legal_model] def issuanceConditions : LegalModel (List IssuanceCondition) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1"
        "对具备下列条件的实行排污许可管理的企业事业单位和其他生产经营者，颁发排污许可证："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1.1"
          "（一）依法取得生态环境影响报告书、生态环境影响报告表批准文件，或者已经办理生态环境影响登记表备案手续；",
        .relatedProvision, "第（一）项：环评批准文件或登记表备案二者之一。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1.2"
          "（二）污染物排放符合污染物排放标准等要求，重点污染物排放符合排污许可证申请与核发技术规范和生态环境影响报告书、生态环境影响报告表批准文件以及重点污染物排放总量控制指标要求，实行排污许可管理的企业事业单位和其他生产经营者生产经营场所位于未达到国家生态环境质量标准区域、流域、海域的，还应当符合有关地方人民政府关于改善生态环境质量的特别要求；",
        .relatedProvision, "第（二）项：一般排放要求、重点污染物要求及未达标区域特别要求。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1.3"
          "（三）采用污染防治设施可以达到许可排放浓度等要求或者符合污染防治可行技术；",
        .relatedProvision, "第（三）项：设施达浓度等要求或可行技术。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1.4"
          "（四）自行监测方案的监测点位、指标、频次等符合国家自行监测规范；",
        .relatedProvision, "第（四）项：自行监测方案符合规范。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 180 "1.5"
          "（五）法律、行政法规规定的其他条件。",
        .relatedProvision, "第（五）项：开放转致其他法律、行政法规条件。"⟩]
     conclusion := "五项条件分别核定；第（二）项同时包含一般排放、重点污染物、总量控制及未达标区域地方特别要求；第（五）项由法律、行政法规外部补充。"
     scopeNote := "只列明颁发排污许可证须核实的条件，不自行设定排放标准、技术规范或总量指标的具体数值。" },
   [.environmentalImpactAssessment, .dischargeRequirements, .pollutionFacility,
    .selfMonitoringPlan, .otherLegal]⟩

@[legal_model] def issuanceConditionMapping : LegalModel.EnumerationMapping issuanceConditions :=
  { entries := [
      ("依法取得生态环境影响报告书、生态环境影响报告表批准文件", [.environmentalImpactAssessment]),
      ("污染物排放符合污染物排放标准等要求", [.dischargeRequirements]),
      ("采用污染防治设施可以达到许可排放浓度等要求或者符合污染防治可行技术", [.pollutionFacility]),
      ("自行监测方案的监测点位、指标、频次等符合国家自行监测规范", [.selfMonitoringPlan]),
      ("法律、行政法规规定的其他条件", [.otherLegal])] }

/-- 同一申请主体的条件事实分别核定。位于未达到国家生态环境质量标准
区域、流域、海域的，另触发地方人民政府改善生态环境质量的特别要求。 -/
@[legal_model] structure IssuanceFacts where
  permitManaged : FactStatus
  eiaApproval : FactStatus
  eiaFiling : FactStatus
  dischargeCompliant : FactStatus
  keyTech : FactStatus
  keyEia : FactStatus
  keyTotal : FactStatus
  inNonAttainment : FactStatus
  localSpecialCompliant : FactStatus
  facilityMeetsConcentration : FactStatus
  feasibleTech : FactStatus
  selfMonitoringPlanCompliant : FactStatus
  otherLegalConditions : FactStatus

@[legal_model] def issuanceReady : LegalModel (IssuanceFacts → FactStatus) :=
  ⟨{ source := issuanceConditions.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨issuanceConditions.reading.source.atPosition 180 "1.2"
          "（二）污染物排放符合污染物排放标准等要求，重点污染物排放符合排污许可证申请与核发技术规范和生态环境影响报告书、生态环境影响报告表批准文件以及重点污染物排放总量控制指标要求，实行排污许可管理的企业事业单位和其他生产经营者生产经营场所位于未达到国家生态环境质量标准区域、流域、海域的，还应当符合有关地方人民政府关于改善生态环境质量的特别要求；",
        .relatedProvision, "第（二）项内部含重点污染物、总量控制与未达标区域特别要求。"⟩,
       ⟨issuanceConditions.reading.source.atPosition 180 "1.5"
          "（五）法律、行政法规规定的其他条件。",
        .relatedProvision, "第（五）项为开放转致条件。"⟩]
     conclusion := "取得排污许可证须属于实行排污许可管理的主体并同时具备五项条件；第（二）项在未达标区域、流域、海域另触发地方特别要求；第（五）项由法律、行政法规外部核定。"
     scopeNote := "只判断颁发排污许可证的法定条件是否具备，不判断审批程序、期限或主管机关裁量，也不把主管机关职责转为私人禁止。"
     externalFacts := ["是否属于实行排污许可管理的主体；排放标准、技术规范、总量控制指标、地方特别要求、自行监测规范及法律、行政法规其他条件是否满足；生产经营场所是否位于未达到国家生态环境标准区域、流域、海域。"] },
   fun x =>
     let eia := x.eiaApproval.or x.eiaFiling
     let discharge := x.dischargeCompliant.and
       (x.keyTech.and (x.keyEia.and (x.keyTotal.and
         (x.inNonAttainment.not.or x.localSpecialCompliant))))
     let facility := x.facilityMeetsConcentration.or x.feasibleTech
     let listed := issuanceConditions.expected.map fun
       | .environmentalImpactAssessment => eia
       | .dischargeRequirements => discharge
       | .pollutionFacility => facility
       | .selfMonitoringPlan => x.selfMonitoringPlanCompliant
       | .otherLegal => x.otherLegalConditions
     x.permitManaged.and (FactStatus.all listed)⟩

/-- 颁发许可证条件成立须属于实行排污许可管理的主体，且五项条件
全部成立；未达标区域、流域、海域的地方特别要求以“位于该区域且
符合特别要求”为条件性要求。 -/
theorem issuance_iff (x : IssuanceFacts) :
    issuanceReady.expected x = .established ↔
      x.permitManaged = .established ∧
      (x.eiaApproval = .established ∨ x.eiaFiling = .established) ∧
      (x.dischargeCompliant = .established ∧ x.keyTech = .established ∧
        x.keyEia = .established ∧ x.keyTotal = .established ∧
        (x.inNonAttainment = .negated ∨ x.localSpecialCompliant = .established)) ∧
      (x.facilityMeetsConcentration = .established ∨ x.feasibleTech = .established) ∧
      x.selfMonitoringPlanCompliant = .established ∧
      x.otherLegalConditions = .established := by
  simp only [issuanceReady, issuanceConditions, FactStatus.all, List.map,
    FactStatus.and_eq_established_iff, FactStatus.and_established, either, denied]

/-- 其他条件齐备时，生产经营场所位于未达标区域才触发地方特别要求：
位于未达标区域时条件状态等于地方特别要求的满足状态，不位于该区域
时即使未核地方特别要求也不影响颁发条件成立。 -/
theorem local_special_boundary (s : FactStatus) :
    let outside : IssuanceFacts :=
      { permitManaged := .established, eiaApproval := .established, eiaFiling := .negated,
        dischargeCompliant := .established, keyTech := .established, keyEia := .established,
        keyTotal := .established, inNonAttainment := .negated, localSpecialCompliant := s,
        facilityMeetsConcentration := .established, feasibleTech := .negated,
        selfMonitoringPlanCompliant := .established, otherLegalConditions := .established }
    issuanceReady.expected outside = .established ∧
      issuanceReady.expected { outside with inNonAttainment := .established } = s := by
  constructor <;> cases s <;> rfl

/-- 第（五）项法律、行政法规规定的其他条件并非自动满足：其余条件
齐备时，颁发条件状态随该项外部核定结果变化。 -/
theorem residual_condition_boundary (s : FactStatus) :
    issuanceReady.expected
      { permitManaged := .established, eiaApproval := .established, eiaFiling := .negated,
        dischargeCompliant := .established, keyTech := .established, keyEia := .established,
        keyTotal := .established, inNonAttainment := .established, localSpecialCompliant := .established,
        facilityMeetsConcentration := .established, feasibleTech := .negated,
        selfMonitoringPlanCompliant := .established, otherLegalConditions := s } = s := by
  cases s <;> rfl

/-! ## 第182条 排污许可证有效期与重新取得事由 -/

/-- 第182条明列应当重新取得排污许可证的情形。第（四）项为法律、
行政法规规定的其他情形的开放转致。 -/
@[legal_model, legal_non_action] inductive RenewalTrigger where
  | projectChange -- 新建、改建、扩建排放污染物的项目
  | premisesOrOutflowChange -- 生产经营场所、排污口位置或者污染物排放方式、排放去向发生变化
  | outletOrPollutantIncrease -- 排污口数量或者污染物排放种类、排放浓度、排放量增加
  | otherByLaw -- 法律、行政法规规定的其他情形
  deriving DecidableEq

@[legal_model] def renewalTriggers : LegalModel (List RenewalTrigger) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 182 "1"
        "排污许可证有效期为五年。在排污许可证有效期内，实行排污许可管理的企业事业单位和其他生产经营者有下列情形之一的，应当重新取得排污许可证："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 182 "1.1"
          "（一）新建、改建、扩建排放污染物的项目；",
        .relatedProvision, "第（一）项新建、改建、扩建项目。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 182 "1.2"
          "（二）生产经营场所、排污口位置或者污染物排放方式、排放去向发生变化；",
        .relatedProvision, "第（二）项场所、排污口位置、排放方式或去向变化。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 182 "1.3"
          "（三）排污口数量或者污染物排放种类、排放浓度、排放量增加；",
        .relatedProvision, "第（三）项排污口数量或污染物种类、浓度、排放量增加。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 182 "1.4"
          "（四）法律、行政法规规定的其他情形。",
        .relatedProvision, "第（四）项为转致法律、行政法规的开放兜底。"⟩]
     conclusion := "排污许可证有效期内出现第（一）至（四）项任一情形即应重新取得排污许可证；第（四）项由法律、行政法规外部补充。"
     scopeNote := "仅列重新取得许可证的法定情形，不自行决定申请材料、审批结果或逾期后果。" },
   [.projectChange, .premisesOrOutflowChange, .outletOrPollutantIncrease, .otherByLaw]⟩

@[legal_model] def renewalTriggerMapping : LegalModel.EnumerationMapping renewalTriggers :=
  { entries := [
      ("新建、改建、扩建排放污染物的项目", [.projectChange]),
      ("生产经营场所、排污口位置或者污染物排放方式、排放去向发生变化", [.premisesOrOutflowChange]),
      ("排污口数量或者污染物排放种类、排放浓度、排放量增加", [.outletOrPollutantIncrease]),
      ("法律、行政法规规定的其他情形", [.otherByLaw])] }

/-- 第182条五年有效期按公历五年计算。起算日及证书另载起止日期
由外部核定；按对应日规则计算期末日，不以固定日数折算。 -/
@[legal_model] def permitValidity : LegalModel (Ymd → DaySchedule → TimeOutcome Ymd) :=
  ⟨{ source := renewalTriggers.reading.source
     methods := [.literal, .systematic]
     conclusion := "本款第一句规定排污许可证有效期为五年，按公历五年对应日确定期满日。"
     scopeNote := "只计算五年有效期期末日的候选值；发证日、起算日规则及证书载明期限须外部核定。"
     assumptions := ["以起算日为基准按公历五年对应日计算，不把五年折算成固定天数。"]
     externalFacts := ["发证日、起算日期规则及排污许可证载明的起止日期。"] },
   fun start cal => computePeriodEnd start (.years 5) .excludeStartDay .noRollover cal⟩

/-- 第182条重新取得义务事实。是否发生在有效期内与是否发生任一
法定情形分别核定；第（四）项由法律、行政法规外部核定。 -/
@[legal_model] structure RenewalFacts where
  projectChange : FactStatus
  premisesOrOutflowChange : FactStatus
  outletOrPollutantIncrease : FactStatus
  otherByLaw : FactStatus
  withinValidity : FactStatus

@[legal_model] def renewalDuty : LegalModel (RenewalFacts → FactStatus) :=
  ⟨{ source := renewalTriggers.reading.source
     methods := [.literal, .systematic]
     conclusion := "在排污许可证有效期内出现第（一）至（四）项任一情形，即产生重新取得排污许可证的义务；第（四）项由法律、行政法规外部核定。"
     scopeNote := "只判断重新取得许可证的义务是否触发，不判断申请、审批或逾期责任。"
     externalFacts := ["许可证是否仍在有效期内；第（一）至（三）项情形是否发生；第（四）项法律、行政法规规定的其他情形是否存在。"] },
   fun x =>
     let triggers := renewalTriggers.expected.map fun
       | .projectChange => x.projectChange
       | .premisesOrOutflowChange => x.premisesOrOutflowChange
       | .outletOrPollutantIncrease => x.outletOrPollutantIncrease
       | .otherByLaw => x.otherByLaw
     x.withinValidity.and ((FactStatus.all (triggers.map FactStatus.not)).not)⟩

/-- 重新取得许可证的义务成立，须发生在许可证有效期内且出现任一
法定情形；有效期内为前提，不以某情形成立替代有效期要件。 -/
theorem renewal_iff (x : RenewalFacts) :
    renewalDuty.expected x = .established ↔
      x.withinValidity = .established ∧
        (x.projectChange = .established ∨
          x.premisesOrOutflowChange = .established ∨
          x.outletOrPollutantIncrease = .established ∨
          x.otherByLaw = .established) := by
  simp only [renewalDuty, renewalTriggers, any_established_iff,
    FactStatus.and_eq_established_iff]
  simp [eq_comm]

/-- 有效期外不产生本款重新取得义务；有效期内仅第（四）项由外部
核定时，义务状态等于该项外部核定结果。 -/
theorem renewal_boundaries (s : FactStatus) :
    renewalDuty.expected
      { projectChange := .established, premisesOrOutflowChange := .established,
        outletOrPollutantIncrease := .established, otherByLaw := .established,
        withinValidity := .negated } = .negated ∧
    renewalDuty.expected
      { projectChange := .negated, premisesOrOutflowChange := .negated,
        outletOrPollutantIncrease := .negated, otherByLaw := s,
        withinValidity := .established } = s := by
  constructor <;> cases s <;> rfl

/-- 五年有效期按公历五年计算：从有效起始日加五年并处理月末对应
日（如闰日）。输出为精确期末日，非法起算日保持未定。 -/
theorem validity_exact (start : Ymd) (cal : DaySchedule) (h : start.valid = true) :
    permitValidity.expected start cal =
      .determined ⟨start.year + 5, start.month,
        Nat.min start.day (daysInMonth (start.year + 5) start.month)⟩ := by
  change computePeriodEnd start (.years 5) .excludeStartDay .noRollover cal = _
  simp [computePeriodEnd, computeRawPeriodEnd, Ymd.addYearsClamped?, h]

/-! ## 第183条 自行监测、管理台账与五年最低保存期限 -/

/-- 第183条第二句原始监测记录和管理台账最低保存期限为公历五年。
起算日及具体届满日期由外部核定，不折算为固定天数。 -/
@[legal_model] def retentionMinimumPeriod : LegalModel (Ymd → DaySchedule → TimeOutcome Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 183 "1"
        "实行排污许可管理的企业事业单位和其他生产经营者应当按照排污许可证的要求和有关标准规范，依法开展自行监测，建立管理台账，并保存原始监测记录和管理台账。原始监测记录和管理台账保存期限不得少于五年。"
     methods := [.literal, .systematic]
     conclusion := "原始监测记录和管理台账的最低保存期限为公历五年，以形成日或起算日按对应日确定届满日。"
     scopeNote := "只计算五年最低保存期届满日的候选值；形成日、起算日及日期合法性须外部核定。"
     assumptions := ["以形成日或外部核定的起算日为基准，按公历五年对应日计算最低保存期届满日，不折算为固定天数。"]
     externalFacts := ["原始监测记录、管理台账的形成日与起算日。"] },
   fun start cal => computePeriodEnd start (.years 5) .excludeStartDay .noRollover cal⟩

/-- 第183条第二句规定原始监测记录和管理台账保存期限不得少于五年。
以形成日/起算日为基准按公历五年计算最低保存期届满日，判断是否在
届满日前停止保存；未发生停止保存或日期不明时保留未定/不确认违反。 -/
@[legal_model] def retentionViolation :
    LegalModel (Ymd → Ymd → DaySchedule → FactStatus → FactStatus) :=
  ⟨{ source := retentionMinimumPeriod.reading.source
     methods := [.literal, .systematic]
     conclusion := "原始监测记录和管理台账的最低保存期限为公历五年；在五年届满日前销毁或停止保存即未满足最低期限。"
     scopeNote := "只判断已发生停止保存时是否早于五年最低期限；起算日、实际销毁日、是否已停止保存及日期有效性均须外部核定。"
     assumptions := ["以形成日或外部核定的起算日为基准，按公历五年对应日计算最低保存期届满日，不折算为固定天数。"]
     externalFacts := ["原始监测记录、管理台账的形成日与起算日；实际销毁或停止保存之日；是否已停止保存；日期是否合法。"] },
   fun formed disposedOn cal disposed =>
     match disposed with
     | .negated => .negated
     | .undetermined => .undetermined
     | .established =>
       match retentionMinimumPeriod.expected formed cal with
       | .unknown _ => .undetermined
       | .determined endDate =>
         if !formed.valid || !disposedOn.valid || disposedOn.toOrdinal < formed.toOrdinal then
           .undetermined
         else FactStatus.ofBool (decide (disposedOn.toOrdinal < endDate.toOrdinal))⟩

/-- 第183条主体义务事实。五项成分分别核定：是否属于实行排污许可
管理的主体、自行监测、管理台账、保存记录和台账、是否已在五年届满
日前停止保存。 -/
@[legal_model] structure MonitoringFacts where
  permitManaged : FactStatus
  selfMonitoring : FactStatus
  ledger : FactStatus
  preservation : FactStatus
  formed : Ymd
  disposedOn : Ymd
  disposed : FactStatus

@[legal_model] def monitoringBreach : LegalModel (MonitoringFacts → DaySchedule → FactStatus) :=
  ⟨{ source := retentionViolation.reading.source
     methods := [.literal, .systematic]
     conclusion := "实行排污许可管理的主体应依法开展自行监测、建立管理台账、保存原始监测记录和管理台账，且保存期限不得少于五年；未履行任一项即构成该款义务违反。"
     scopeNote := "只判断本款义务是否被违反；‘按照排污许可证的要求和有关标准规范’的具体内容、五年期起算日与是否已停止保存均由外部核定。"
     externalFacts := ["是否属于实行排污许可管理的主体；是否按许可证要求和有关标准规范依法开展自行监测；是否建立管理台账；是否保存原始监测记录和管理台账；形成日、停止保存日及五年最低期限届满情况。"] },
   fun x cal =>
     x.permitManaged.and
       (FactStatus.all [x.selfMonitoring, x.ledger, x.preservation,
         (retentionViolation.expected x.formed x.disposedOn cal x.disposed).not]).not⟩

/-- 第183条义务违反成立，须属于实行排污许可管理的主体，且自行
监测、管理台账、保存或五年最低保存期限中至少一项未达标。 -/
theorem monitoring_breach_iff (x : MonitoringFacts) (cal : DaySchedule) :
    monitoringBreach.expected x cal = .established ↔
      x.permitManaged = .established ∧
        (x.selfMonitoring = .negated ∨ x.ledger = .negated ∨
          x.preservation = .negated ∨
          retentionViolation.expected x.formed x.disposedOn cal x.disposed = .established) := by
  simp only [monitoringBreach, FactStatus.and_eq_established_iff, denied,
    all_negated_iff, List.mem_cons, List.not_mem_nil, or_false]
  simp [eq_comm, negated_not_iff]

/-- 最低保存期限为公历五年：届满日由起算日加五年并处理月末对应日
确定，不以固定日数折算。 -/
theorem retention_exact (start : Ymd) (cal : DaySchedule) (h : start.valid = true) :
    retentionMinimumPeriod.expected start cal =
      .determined ⟨start.year + 5, start.month,
        Nat.min start.day (daysInMonth (start.year + 5) start.month)⟩ := by
  change computePeriodEnd start (.years 5) .excludeStartDay .noRollover cal = _
  simp [computePeriodEnd, computeRawPeriodEnd, Ymd.addYearsClamped?, h]

/-- 已确认在五年届满日前停止保存原始监测记录或管理台账，才确认
违反最低保存期限；实际停止保存日未核实时结论未定。 -/
theorem premature_disposal_iff (formed disposedOn : Ymd) (cal : DaySchedule)
    (disposed : FactStatus) (endDate : Ymd)
    (h : retentionMinimumPeriod.expected formed cal = .determined endDate) :
    retentionViolation.expected formed disposedOn cal disposed = .established ↔
      disposed = .established ∧ formed.valid = true ∧ disposedOn.valid = true ∧
        formed.toOrdinal ≤ disposedOn.toOrdinal ∧
        disposedOn.toOrdinal < endDate.toOrdinal := by
  cases disposed with
  | negated => simp [retentionViolation]
  | undetermined => simp [retentionViolation]
  | established =>
    simp only [retentionViolation, h]
    by_cases hbad : (!formed.valid || !disposedOn.valid ||
        disposedOn.toOrdinal < formed.toOrdinal) = true
    · simp [hbad]
      intro hvf hvd hle
      have hnot : ¬ disposedOn.toOrdinal < formed.toOrdinal := Nat.not_lt.mpr hle
      have hbadFalse : (!formed.valid || !disposedOn.valid ||
          disposedOn.toOrdinal < formed.toOrdinal) = false := by
        simp [hvf, hvd, hnot]
      rw [hbadFalse] at hbad
      exact absurd hbad (by decide)
    · have hbad' : (!formed.valid || !disposedOn.valid ||
          disposedOn.toOrdinal < formed.toOrdinal) = false := by
        simpa using hbad
      have hsplit := Bool.or_eq_false_iff.mp hbad'
      have hleft := Bool.or_eq_false_iff.mp hsplit.1
      have hvf : formed.valid = true := by simpa using hleft.1
      have hvd : disposedOn.valid = true := by simpa using hleft.2
      have hge : ¬ disposedOn.toOrdinal < formed.toOrdinal := by simpa using hsplit.2
      simp only [hbad', Bool.false_eq_true, ↓reduceIte, ofBool_established,
        decide_eq_true_eq, true_and]
      constructor
      · intro hlt
        exact ⟨hvf, hvd, Nat.le_of_not_gt hge, hlt⟩
      · rintro ⟨_, _, _, hlt⟩
        exact hlt

/-! ## 第184条 重点管理自动监测设备安装联网与异常报告 -/

/-- 第184条第一款义务事实。是否属于重点管理主体与各项履行事实分别
核定；“按照国家规定”的具体规范由外部核定。 -/
@[legal_model] structure AutomaticMonitoringFacts where
  keyManagement : FactStatus
  installUseMaintain : FactStatus
  monitorAndAutoMonitor : FactStatus
  networked : FactStatus
  normalOperation : FactStatus
  recordsPreserved : FactStatus

@[legal_model] def automaticMonitoringBreach : LegalModel (AutomaticMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 184 "1"
        "实行排污许可重点管理的企业事业单位和其他生产经营者，应当按照国家规定安装、使用、维护污染物排放自动监测设备，开展监控、自动监测，并与生态环境主管部门的监控设备联网，保证自动监测设备正常运行，保存原始监测记录。监测的具体办法由国务院生态环境主管部门制定。"
     methods := [.literal]
     conclusion := "实行排污许可重点管理的主体应按国家规定安装、使用、维护自动监测设备，开展监控、自动监测，与主管部门监控设备联网，保证正常运行并保存原始记录；任一项未履行即违反本款私人义务。"
     scopeNote := "只判断第1款私人主体义务是否违反；‘按照国家规定’及国务院生态环境主管部门制定监测具体办法属外部规范，不转为私人禁止，也不判断‘及时’的具体日数。"
     externalFacts := ["是否属于实行排污许可重点管理的主体；是否按国家规定安装、使用、维护设备；是否开展监控、自动监测；是否与生态环境主管部门监控设备联网；设备是否正常运行；是否保存原始监测记录。"] },
   fun x =>
     x.keyManagement.and
       (FactStatus.all [x.installUseMaintain, x.monitorAndAutoMonitor,
         x.networked, x.normalOperation, x.recordsPreserved]).not⟩

/-- 第184条第一款义务违反成立，须属于重点管理主体且安装使用维护、
监控自动监测、联网、正常运行、保存原始记录中至少一项未履行。 -/
theorem automatic_monitoring_breach_iff (x : AutomaticMonitoringFacts) :
    automaticMonitoringBreach.expected x = .established ↔
      x.keyManagement = .established ∧
        (x.installUseMaintain = .negated ∨ x.monitorAndAutoMonitor = .negated ∨
          x.networked = .negated ∨ x.normalOperation = .negated ∨
          x.recordsPreserved = .negated) := by
  simp only [automaticMonitoringBreach, FactStatus.and_eq_established_iff, denied,
    all_negated_iff, List.mem_cons, List.not_mem_nil, or_false]
  simp [eq_comm]

/-- 第184条第二款事实。前五项用于判断重点管理主体的报告、检查修复
义务违反；后两项分别用于判断生态环境主管部门发现异常后的调查职责。 -/
@[legal_model] structure AnomalyFacts where
  keyManagement : FactStatus
  anomalyDiscovered : FactStatus
  reported : FactStatus
  inspectedAndRepaired : FactStatus
  deptDiscovered : FactStatus
  deptInvestigated : FactStatus

/-- 第184条第二款两项输出：第一项为重点管理主体发现传输数据异常后
未及时报告或未检查、修复的义务违反；第二项为生态环境主管部门发现
异常后未及时调查的职责未履行。两者主体与职责分离，不把机关职责
转成私人禁止。 -/
@[legal_model] def anomalyResponse : LegalModel (AnomalyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 184 "2"
        "实行排污许可重点管理的企业事业单位和其他生产经营者发现污染物排放自动监测设备传输数据异常，应当及时报告生态环境主管部门，并进行检查、修复。生态环境主管部门发现实行排污许可重点管理的企业事业单位和其他生产经营者的污染物排放自动监测设备传输数据异常，应当及时进行调查。"
     methods := [.literal, .systematic]
     conclusion := "重点管理主体发现传输数据异常时应及时报告并检查、修复；生态环境主管部门发现异常时应及时调查，两项义务分别按各自主体与发现事实判断。"
     scopeNote := "第一项只判断私人主体义务违反，第二项只判断主管机关调查职责未履行；不把机关职责转为私人禁止，不设定‘及时’的具体日数标准。"
     externalFacts := ["是否属于重点管理主体；是否发现传输数据异常；是否及时报告以及是否检查、修复；生态环境主管部门是否发现异常、是否及时调查。"] },
   fun x =>
     ((x.keyManagement.and x.anomalyDiscovered).and
       (x.reported.and x.inspectedAndRepaired).not,
      x.deptDiscovered.and x.deptInvestigated.not)⟩

/-- 第二款两项输出分别刻画：私人主体须在重点管理且发现异常时
报告并检查、修复；主管部门须在发现异常时调查。 -/
theorem anomaly_response_iff (x : AnomalyFacts) :
    ((anomalyResponse.expected x).1 = .established ↔
      x.keyManagement = .established ∧ x.anomalyDiscovered = .established ∧
        (x.reported = .negated ∨ x.inspectedAndRepaired = .negated)) ∧
    ((anomalyResponse.expected x).2 = .established ↔
      x.deptDiscovered = .established ∧ x.deptInvestigated = .negated) := by
  simp only [anomalyResponse, FactStatus.and_eq_established_iff, denied, both, and_assoc]
  simp

/-- 重点管理主体发现异常且已检查、修复时，第一项义务违反状态仅随
是否及时报告的核定变化：已报告为否定，未报告为成立，未核实时
保持未定。 -/
theorem anomaly_report_pending (r : FactStatus) :
    anomalyResponse.expected
      { keyManagement := .established, anomalyDiscovered := .established,
        reported := r, inspectedAndRepaired := .established,
        deptDiscovered := .negated, deptInvestigated := .negated } =
      (r.not, .negated) := by
  cases r <;> rfl

/-! ## 第185条 污染物排放信息公开与社会监督 -/

/-- 第185条明列的五项污染物排放信息。‘等污染物排放信息’保持开放，
五项不视为封闭全集。 -/
@[legal_model, legal_non_action] inductive DisclosureItem where
  | pollutantType -- 污染物排放种类
  | concentration -- 排放浓度
  | amount -- 排放量
  | facilityStatus -- 污染防治设施的建设运行情况
  | selfMonitoringData -- 自行监测数据
  deriving DecidableEq

@[legal_model] def disclosureItems : LegalModel (List DisclosureItem) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 185 "1"
        "实行排污许可管理的企业事业单位和其他生产经营者应当按照规定向社会公开污染物排放种类、排放浓度和排放量，以及污染防治设施的建设运行情况、自行监测数据等污染物排放信息，接受社会监督。"
     methods := [.literal]
     conclusion := "明列污染物排放种类、排放浓度、排放量、污染防治设施建设运行情况和自行监测数据五项；‘等污染物排放信息’保持开放。"
     scopeNote := "只列本款明示应公开的信息类别，不将‘等’解释为无限扩张或封闭列举；公开方式、范围依规定另核。" },
   [.pollutantType, .concentration, .amount, .facilityStatus, .selfMonitoringData]⟩

@[legal_model] def disclosureItemMapping : LegalModel.EnumerationMapping disclosureItems :=
  { entries := [
      ("污染物排放种类", [.pollutantType]),
      ("排放浓度", [.concentration]),
      ("排放量", [.amount]),
      ("污染防治设施的建设运行情况", [.facilityStatus]),
      ("自行监测数据", [.selfMonitoringData])] }

/-- 第185条主体义务事实。是否属于实行排污许可管理的主体、是否按
规定公开、五项明列信息、其他污染物排放信息以及接受社会监督分别
核定。 -/
@[legal_model] structure DisclosureFacts where
  permitManaged : FactStatus
  accordingToRules : FactStatus
  pollutantType : FactStatus
  concentration : FactStatus
  amount : FactStatus
  facilityStatus : FactStatus
  selfMonitoringData : FactStatus
  otherRequiredInfo : FactStatus
  acceptsPublicSupervision : FactStatus

@[legal_model] def disclosureBreach : LegalModel (DisclosureFacts → FactStatus) :=
  ⟨{ source := disclosureItems.reading.source
     methods := [.literal, .systematic]
     conclusion := "实行排污许可管理的主体应按规定向社会公开明列污染物排放信息及其他应公开信息并接受社会监督；未履行任一项即违反本款义务。"
     scopeNote := "只判断本款公开与社会监督义务是否违反；‘按照规定’的具体要求及‘等污染物排放信息’的外延由外部核定。"
     externalFacts := ["是否属于实行排污许可管理的主体；是否按规定公开；五项明列信息是否公开；其他依法应公开的污染物排放信息是否公开；是否接受社会监督。"] },
   fun x =>
     let listed := disclosureItems.expected.map fun
       | .pollutantType => x.pollutantType
       | .concentration => x.concentration
       | .amount => x.amount
       | .facilityStatus => x.facilityStatus
       | .selfMonitoringData => x.selfMonitoringData
     let performances := [x.accordingToRules] ++ listed ++
       [x.otherRequiredInfo, x.acceptsPublicSupervision]
     x.permitManaged.and (FactStatus.all performances).not⟩

/-- 第185条义务违反成立，须属于实行排污许可管理的主体，且按规定
公开、五项明列信息、其他应公开信息或接受社会监督中至少一项未履行。 -/
theorem disclosure_breach_iff (x : DisclosureFacts) :
    disclosureBreach.expected x = .established ↔
      x.permitManaged = .established ∧
        (x.accordingToRules = .negated ∨ x.pollutantType = .negated ∨
          x.concentration = .negated ∨ x.amount = .negated ∨
          x.facilityStatus = .negated ∨ x.selfMonitoringData = .negated ∨
          x.otherRequiredInfo = .negated ∨ x.acceptsPublicSupervision = .negated) := by
  simp only [disclosureBreach, disclosureItems, FactStatus.and_eq_established_iff, denied,
    all_negated_iff, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  simp [eq_comm, or_assoc]

/-- 其余义务均履行时，本款义务状态随‘等污染物排放信息’中其他应公开
信息的外部核定状态变化：其他信息未公开即违反，未核实时保持未定。 -/
theorem other_disclosure_boundary (s : FactStatus) :
    disclosureBreach.expected
      { permitManaged := .established, accordingToRules := .established,
        pollutantType := .established, concentration := .established, amount := .established,
        facilityStatus := .established, selfMonitoringData := .established,
        otherRequiredInfo := s, acceptsPublicSupervision := .established } = s.not := by
  cases s <;> rfl

end CnLaw.Semantics.Ecology.EcologicalCode.PollutantDischargePermit
