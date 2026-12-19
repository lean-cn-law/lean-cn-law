import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国疫苗管理法》疫苗质量与安全信息处置（第70—78条）

2019年6月29日通过，2019年12月1日施行，现行有效，`cn_04_069`。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/ （2026-12-15 核对）。
原文依据全国人大法律法规数据库公布的逐字条文（第70—78条），不引用商业数据库链接。

本模块依次建模：
- 第70条：药监、卫健各自职责、全过程监督、现场检查与延伸检查配合；
- 第71条：中央和省级两级职业化专业化检查员队伍、选派入驻持有人及检查员职责；
- 第72条：安全隐患责任约谈与限期整改、严重违反质量管理规范的暂停与恢复、信用记录与联合惩戒；
- 第73条：质量问题停售停配停用、停产、报告，召回通知与配合，责令停止，禁止瞒报等；
- 第74条：持有人信息公开制度与七类公开事项；
- 第75条：信息共享机制、交流沟通的原则与参与主体；
- 第76条：疫苗安全信息统一公布、授权发布、重大信息公布要求、误导信息核实与禁止编造散布虚假信息；
- 第77条：依法了解与建议权、举报权、及时核实处理、奖励与所在单位严重违法重奖；
- 第78条：政府应急预案、持有人处置方案、事件报告对象、处置指挥与补种费用、禁止瞒报等。

建模范围与边界：事实条件采用三值 `FactStatus`，未核定不作否定；开放列举（“等”）不解释为封闭清单；
“立即”“及时”“必要时”等时间与裁量条件由外部事实核定，不换算成固定时限。
本模块不重复已有 `StorageFines` 对第85、86条单位罚款的建模。
第73条第一句义务主体仅列三类、疫苗配送单位仅出现在召回通知与配合环节的不对称，
以正面模型和竞争解释候选显式呈现；候选全部标为 `unverified`，不认定立法缺陷，待法学复核。
-/

namespace CnLaw.Semantics.VaccineQualityHandling
open CnLaw CnLaw.Organization
open CnLaw.Interpretation

/-! ## 通用三值逻辑与明列名单辅助 -/

@[legal_model, legal_non_action] inductive Role where
  | holder
  | diseaseControl
  | vaccinationUnit
  | distributor
  deriving DecidableEq, Repr

@[legal_auxiliary "将多项禁止行为的触发状态按强 Kleene 析取合并的纯逻辑辅助"]
def anyFact (xs : List FactStatus) : FactStatus :=
  match xs with
  | [] => .negated
  | x :: rest => x.or (anyFact rest)

/-- 纯三值逻辑辅助引理：析取列表成立当且仅当至少一项成立。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "纯三值逻辑辅助引理：析取列表成立当且仅当至少一项成立"]
theorem anyFact_eq_established_iff (xs : List FactStatus) :
    anyFact xs = .established ↔ ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [anyFact]
  | cons x rest ih =>
      have hhead : x.or (anyFact rest) = .established ↔
          x = .established ∨ anyFact rest = .established := by
        cases x <;> cases anyFact rest <;> decide
      rw [anyFact, hhead, ih]
      simp [List.mem_cons, eq_comm]

/-- 七项三值状态析取列表的成立条件；纯逻辑辅助。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "七项三值状态析取列表的成立条件；纯逻辑辅助"]
theorem anyFact7_eq_established_iff (a b c d e f g : FactStatus) :
    anyFact [a, b, c, d, e, f, g] = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established ∨ f = .established ∨ g = .established := by
  rw [anyFact_eq_established_iff]
  constructor
  · rintro ⟨x, hx, hxe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hxe]
  · intro h
    rcases h with h | h | h | h | h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩
    · exact ⟨d, by simp, h⟩
    · exact ⟨e, by simp, h⟩
    · exact ⟨f, by simp, h⟩
    · exact ⟨g, by simp, h⟩

/-- 纯三值逻辑辅助引理：析取成立当且仅当至少一项成立。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "纯三值逻辑辅助引理：析取成立当且仅当至少一项成立"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 纯三值逻辑辅助引理：否定成立当且仅当原状态为否定。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "纯三值逻辑辅助引理：否定成立当且仅当原状态为否定"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "判定主体是否属于已绑定法源明列名单的纯查表函数"]
def listedIn (roles : List Role) (r : Role) : Bool :=
  decide (r ∈ roles)

/-! ## 第70条：药监与卫健职责分工、全过程监督和延伸检查 -/

@[legal_source] def art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 70, "1"⟩
  quotation := "药品监督管理部门、卫生健康主管部门按照各自职责对疫苗研制、生产、流通和预防接种全过程进行监督管理，监督疫苗上市许可持有人、疾病预防控制机构、接种单位等依法履行义务。"

@[legal_source] def art70p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 70, "2"⟩
  quotation := "药品监督管理部门依法对疫苗研制、生产、储存、运输以及预防接种中的疫苗质量进行监督检查。卫生健康主管部门依法对免疫规划制度的实施、预防接种活动进行监督检查。"

@[legal_source] def art70p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 70, "3"⟩
  quotation := "药品监督管理部门应当加强对疫苗上市许可持有人的现场检查；必要时，可以对为疫苗研制、生产、流通等活动提供产品或者服务的单位和个人进行延伸检查；有关单位和个人应当予以配合，不得拒绝和隐瞒。"

@[legal_model, legal_non_action] inductive VaccineStage where
  | research
  | production
  | circulation
  | vaccination
  deriving DecidableEq, Repr

@[legal_model] def art70Stages : LegalModel (List VaccineStage) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "本款列举研制、生产、流通和预防接种四个全过程环节。"
     scopeNote := "只登记本款明列环节，不将监管职责限于封闭清单。" },
   [.research, .production, .circulation, .vaccination]⟩

@[legal_model] def art70StageMapping : LegalModel.EnumerationMapping art70Stages :=
  { entries := [("研制", [.research]), ("生产", [.production]),
      ("流通", [.circulation]), ("预防接种", [.vaccination])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art70Supervision (joint : FactStatus)
    (stageCovered : VaccineStage → FactStatus) : FactStatus :=
  joint.and (FactStatus.all (art70Stages.expected.map stageCovered))

@[legal_model] def art70SupervisionModel :
    LegalModel (FactStatus → (VaccineStage → FactStatus) → FactStatus) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "两部门按照各自职责共同覆盖全过程四个明列环节，任一环节未覆盖或共同职责不成立即不能确认。"
     scopeNote := "仅核对共同监督范围与明列环节，不判断具体行为属于哪一部门职责。"
     externalFacts := ["两部门按各自职责开展共同监督的事实及各环节覆盖情况。"] },
   art70Supervision⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art70_supervision_iff (joint : FactStatus)
    (covered : VaccineStage → FactStatus) :
    art70SupervisionModel.expected joint covered = .established ↔
      joint = .established ∧ covered .research = .established ∧
      covered .production = .established ∧ covered .circulation = .established ∧
      covered .vaccination = .established := by
  simp [art70SupervisionModel, art70Supervision, art70Stages,
    FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

@[legal_model, legal_non_action] inductive SupervisionItem where
  | drugQuality
  | healthProgram
  | healthVaccination
  deriving DecidableEq, Repr

@[legal_model] def art70SupervisionItems : LegalModel (List SupervisionItem) :=
  ⟨{ source := art70p2
     methods := [.literal]
     conclusion := "药品质量监督检查、免疫规划制度实施监督和预防接种活动监督分别列明。"
     scopeNote := "仅列本款三类监督事项，不推定其他事项的归属。" },
   [.drugQuality, .healthProgram, .healthVaccination]⟩

@[legal_model] def art70SupervisionItemMapping :
    LegalModel.EnumerationMapping art70SupervisionItems :=
  { entries := [("疫苗研制、生产、储存、运输以及预防接种中的疫苗质量", [.drugQuality]),
      ("免疫规划制度的实施", [.healthProgram]), ("预防接种活动", [.healthVaccination])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art70Division (item : SupervisionItem)
    (drugAct healthAct : FactStatus) : FactStatus :=
  match item with
  | .drugQuality => drugAct
  | .healthProgram => healthAct
  | .healthVaccination => healthAct

@[legal_model] def art70DivisionModel :
    LegalModel (SupervisionItem → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70p2
     methods := [.literal]
     conclusion := "疫苗质量监督检查由药品监督管理部门实施；免疫规划制度实施与预防接种活动监督由卫生健康主管部门实施。"
     scopeNote := "只核对法定职责归属，不判断实际机关是否已履职。"
     externalFacts := ["具体监督行为所属事项类别及两部门实际行为。"] },
   art70Division⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art70_division_iff (item : SupervisionItem) (drug health : FactStatus) :
    art70DivisionModel.expected item drug health = .established ↔
      (match item with
       | .drugQuality => drug = .established
       | .healthProgram => health = .established
       | .healthVaccination => health = .established) := by
  cases item <;> simp [art70DivisionModel, art70Division]

@[legal_model] structure InspectionAssessment where
  holderOnSite : FactStatus
  extendedPermitted : FactStatus
  cooperationViolation : FactStatus

@[legal_model] def art70Inspection (onSite necessary inspected refused concealed : FactStatus) :
    InspectionAssessment :=
  { holderOnSite := onSite
    extendedPermitted := necessary
    cooperationViolation := inspected.and (refused.or concealed) }

@[legal_model] def art70InspectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      InspectionAssessment) :=
  ⟨{ source := art70p3
     methods := [.literal]
     conclusion := "对持有人应加强现场检查；必要时可对提供产品或者服务的单位和个人延伸检查；被检查方拒绝或隐瞒构成配合义务违反。"
     scopeNote := "延伸检查以“必要时”为外部裁量条件，本模型不判断必要性；也不将配合义务等同于第73条停配报告义务。"
     externalFacts := ["现场检查情况、延伸检查必要性、检查已实施及拒绝或隐瞒事实。"] },
   art70Inspection⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art70_inspection_iff (onSite necessary inspected refused concealed : FactStatus) :
    let result := art70InspectionModel.expected onSite necessary inspected refused concealed
    result.holderOnSite = onSite ∧ result.extendedPermitted = necessary ∧
    (result.cooperationViolation = .established ↔
      inspected = .established ∧
        (refused = .established ∨ concealed = .established)) := by
  simp [art70InspectionModel, art70Inspection, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-! ## 第71条：检查员队伍与入驻持有人检查员职责 -/

@[legal_source] def art71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 71, "1"⟩
  quotation := "国家建设中央和省级两级职业化、专业化药品检查员队伍，加强对疫苗的监督检查。"

@[legal_source] def art71p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 71, "2"⟩
  quotation := "省、自治区、直辖市人民政府药品监督管理部门选派检查员入驻疫苗上市许可持有人。检查员负责监督检查药品生产质量管理规范执行情况，收集疫苗质量风险和违法违规线索，向省、自治区、直辖市人民政府药品监督管理部门报告情况并提出建议，对派驻期间的行为负责。"

@[legal_model] def art71Team (central provincial : FactStatus) : FactStatus :=
  central.and provincial

@[legal_model] def art71TeamModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art71p1
     methods := [.literal]
     conclusion := "国家建设中央和省级两级检查员队伍，两级均须具备才能确认两级队伍建设完成。"
     scopeNote := "仅核对中央与省级两级结构，不判断检查员数量或专业资格细节。"
     externalFacts := ["中央和省级两级检查员队伍建设情况。"] },
   art71Team⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art71_team_iff (central provincial : FactStatus) :
    art71TeamModel.expected central provincial = .established ↔
      central = .established ∧ provincial = .established := by
  exact FactStatus.and_eq_established_iff _ _

@[legal_model] structure InspectorDuties where
  gmpSupervision : FactStatus
  riskClueCollection : FactStatus
  reportAndProposal : FactStatus
  conductResponsibility : FactStatus

@[legal_model] def art71Inspector (stationed gmp risk report responsibility : FactStatus) :
    InspectorDuties :=
  { gmpSupervision := stationed.and gmp
    riskClueCollection := stationed.and risk
    reportAndProposal := stationed.and report
    conductResponsibility := stationed.and responsibility }

@[legal_model] def art71InspectorModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      InspectorDuties) :=
  ⟨{ source := art71p2
     methods := [.literal]
     conclusion := "省级药监部门选派检查员入驻持有人后，检查员负有质量管理规范执行监督、风险与线索收集、报告建议和派驻期间行为负责四项职责；本模型输出各项职责在入驻且相应履行事实同时成立时的履行核验状态。"
     scopeNote := "仅核对四项职责的实际履行状态；入驻成立但某项报告或行为负责事实未履行时输出否定，仅表示尚未确认履行，不表示该职责未产生，也不判断检查员个人责任形式。"
     externalFacts := ["省级药监部门选派入驻事实及各项职责实际履行、行为负责事实。"] },
   art71Inspector⟩

/-- 第71条第二款：仅核验派驻后的实际履行状态，不将某项未履行反推为职责未产生。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art71_inspector_iff (stationed gmp risk report responsibility : FactStatus) :
    let d := art71InspectorModel.expected stationed gmp risk report responsibility
    d.gmpSupervision = .established ↔ stationed = .established ∧ gmp = .established := by
  simp [art71InspectorModel, art71Inspector, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art71_all_duties_iff (stationed gmp risk report responsibility : FactStatus) :
    let d := art71InspectorModel.expected stationed gmp risk report responsibility
    d.gmpSupervision = .established ∧ d.riskClueCollection = .established ∧
    d.reportAndProposal = .established ∧ d.conductResponsibility = .established ↔
      stationed = .established ∧ gmp = .established ∧ risk = .established ∧
      report = .established ∧ responsibility = .established := by
  simp only [art71InspectorModel, art71Inspector, FactStatus.and_eq_established_iff]
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2.1⟩, ⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩

/-! ## 第72条：安全隐患约谈整改、暂停恢复与信用惩戒 -/

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 72, "1"⟩
  quotation := "疫苗质量管理存在安全隐患，疫苗上市许可持有人等未及时采取措施消除的，药品监督管理部门可以采取责任约谈、限期整改等措施。"

@[legal_source] def art72p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 72, "2"⟩
  quotation := "严重违反药品相关质量管理规范的，药品监督管理部门应当责令暂停疫苗生产、销售、配送，立即整改；整改完成后，经药品监督管理部门检查符合要求的，方可恢复生产、销售、配送。"

@[legal_source] def art72p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 72, "3"⟩
  quotation := "药品监督管理部门应当建立疫苗上市许可持有人及其相关人员信用记录制度，纳入全国信用信息共享平台，按照规定公示其严重失信信息，实施联合惩戒。"

@[legal_model] def art72MeasureEligible (hazard covered untimely : FactStatus) : FactStatus :=
  FactStatus.all [hazard, covered, untimely]

@[legal_model] def art72MeasureModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art72p1
     methods := [.literal, .purposive]
     conclusion := "存在质量安全隐患、属于持有人等责任主体且未及时消除时，药品监督管理部门可以采取责任约谈、限期整改等措施；‘可以’保留裁量。"
     scopeNote := "仅核对可采取措施的事实前提，不将‘可以’转换成必须采取，也不判断‘等’的开放外延。"
     externalFacts := ["质量安全隐患、主体范围、未及时消除及机关是否采取措施。"] },
   art72MeasureEligible⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_measure_iff (hazard covered untimely : FactStatus) :
    art72MeasureModel.expected hazard covered untimely = .established ↔
      hazard = .established ∧ covered = .established ∧ untimely = .established := by
  simp [art72MeasureModel, art72MeasureEligible, FactStatus.all_eq_established_iff]

/-- 第72条第一款三值对照：未及时消除应为正向输入，确定为否定时不触发，待定时仍待定。
防误报；不作为缺陷入库；待法学复核。 -/
example :
    art72MeasureModel.expected .established .established .established = .established ∧
    art72MeasureModel.expected .established .established .negated = .negated ∧
    art72MeasureModel.expected .established .established .undetermined = .undetermined := by
  decide

@[legal_model] structure SuspensionMeasures where
  orderSuspend : FactStatus
  orderRectify : FactStatus
  mayResume : FactStatus

@[legal_model] def art72Suspension (serious rectified inspectionPassed : FactStatus) :
    SuspensionMeasures :=
  { orderSuspend := serious
    orderRectify := serious
    mayResume := serious.and (rectified.and inspectionPassed) }

@[legal_model] def art72SuspensionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → SuspensionMeasures) :=
  ⟨{ source := art72p2
     methods := [.literal]
     conclusion := "严重违反药品相关质量管理规范应责令暂停疫苗生产、销售、配送并立即整改；须整改完成且经药监部门检查符合要求方可恢复。"
     scopeNote := "本款暂停措施明文包含‘配送’，但未限定适用主体名单；是否及于独立配送单位待法学复核。"
     externalFacts := ["严重违反质量管理规范、整改完成和检查符合要求事实。"] },
   art72Suspension⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_suspension_iff (serious rectified passed : FactStatus) :
    let r := art72SuspensionModel.expected serious rectified passed
    (r.orderSuspend = serious) ∧ (r.orderRectify = serious) ∧
    (r.mayResume = .established ↔
      serious = .established ∧ rectified = .established ∧ passed = .established) := by
  simp [art72SuspensionModel, art72Suspension, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_no_resume_without_inspection (serious rectified : FactStatus) :
    (art72SuspensionModel.expected serious rectified .negated).mayResume = .negated := by
  cases serious <;> cases rectified <;>
    simp [art72SuspensionModel, art72Suspension, FactStatus.and]

@[legal_model] structure CreditMeasures where
  creditRecord : FactStatus
  sharedPlatform : FactStatus
  publicDishonesty : FactStatus
  jointPunishment : FactStatus

@[legal_model] def art72Credit (covered seriousDishonest : FactStatus) : CreditMeasures :=
  { creditRecord := covered
    sharedPlatform := covered
    publicDishonesty := covered.and seriousDishonest
    jointPunishment := covered.and seriousDishonest }

@[legal_model] def art72CreditModel :
    LegalModel (FactStatus → FactStatus → CreditMeasures) :=
  ⟨{ source := art72p3
     methods := [.literal]
     conclusion := "对持有人及其相关人员的信用记录与纳入平台以主体范围为基础，公示严重失信信息与联合惩戒另以严重失信事实为条件。"
     scopeNote := "仅核对法定记录、公示与惩戒条件，不判断‘按照规定’的具体程序及‘相关人员’范围。"
     externalFacts := ["主体属于持有人及其相关人员、存在严重失信信息及具体程序履行。"] },
   art72Credit⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_credit_iff (covered dishonest : FactStatus) :
    let r := art72CreditModel.expected covered dishonest
    (r.creditRecord = covered) ∧ (r.sharedPlatform = covered) ∧
    (r.publicDishonesty = .established ↔
      covered = .established ∧ dishonest = .established) ∧
    (r.jointPunishment = .established ↔
      covered = .established ∧ dishonest = .established) := by
  simp [art72CreditModel, art72Credit, FactStatus.and_eq_established_iff]

/-! ## 第73条：质量问题停配报告、召回配合、责令停止与禁止瞒报 -/

@[legal_source] def art73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 73, "1"⟩
  quotation := "疫苗存在或者疑似存在质量问题的，疫苗上市许可持有人、疾病预防控制机构、接种单位应当立即停止销售、配送、使用，必要时立即停止生产，按照规定向县级以上人民政府药品监督管理部门、卫生健康主管部门报告。卫生健康主管部门应当立即组织疾病预防控制机构和接种单位采取必要的应急处置措施，同时向上级人民政府卫生健康主管部门报告。药品监督管理部门应当依法采取查封、扣押等措施。对已经销售的疫苗，疫苗上市许可持有人应当及时通知相关疾病预防控制机构、疫苗配送单位、接种单位，按照规定召回，如实记录召回和通知情况，疾病预防控制机构、疫苗配送单位、接种单位应当予以配合。"

@[legal_source] def art73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 73, "2"⟩
  quotation := "未依照前款规定停止生产、销售、配送、使用或者召回疫苗的，县级以上人民政府药品监督管理部门、卫生健康主管部门应当按照各自职责责令停止生产、销售、配送、使用或者召回疫苗。"

@[legal_source] def art73p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 73, "3"⟩
  quotation := "疫苗上市许可持有人、疾病预防控制机构、接种单位发现存在或者疑似存在质量问题的疫苗，不得瞒报、谎报、缓报、漏报，不得隐匿、伪造、毁灭有关证据。"

@[legal_model] def art73StopSubjects : LegalModel (List Role) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "第73条第1款第一句立即停止销售、配送、使用及报告义务的主体仅明列疫苗上市许可持有人、疾病预防控制机构、接种单位三类，未列疫苗配送单位。"
     scopeNote := "仅按第一句明列主体登记，不断言配送单位在其他条款或其他法律下无义务。" },
   [.holder, .diseaseControl, .vaccinationUnit]⟩

@[legal_model] def art73StopSubjectMapping : LegalModel.EnumerationMapping art73StopSubjects :=
  { entries := [("疫苗上市许可持有人", [.holder]),
      ("疾病预防控制机构", [.diseaseControl]), ("接种单位", [.vaccinationUnit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art73RecallCooperators : LegalModel (List Role) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "同款后段对已经销售疫苗的通知对象和召回配合主体明列疾病预防控制机构、疫苗配送单位、接种单位三类。"
     scopeNote := "仅登记召回通知与配合环节的主体，不回推第一句停配报告主体。" },
   [.diseaseControl, .distributor, .vaccinationUnit]⟩

@[legal_model] def art73RecallCooperatorMapping :
    LegalModel.EnumerationMapping art73RecallCooperators :=
  { entries := [("疾病预防控制机构", [.diseaseControl]),
      ("疫苗配送单位", [.distributor]), ("接种单位", [.vaccinationUnit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure StopReportDuty where
  stopSale : FactStatus
  stopDistribution : FactStatus
  stopUse : FactStatus
  stopProductionIfNecessary : FactStatus
  report : FactStatus

@[legal_model] def art73StopReport (role : Role) (issue necessary : FactStatus) :
    StopReportDuty :=
  let obligated := (FactStatus.ofBool (listedIn art73StopSubjects.expected role)).and issue
  { stopSale := obligated
    stopDistribution := obligated
    stopUse := obligated
    stopProductionIfNecessary := obligated.and necessary
    report := obligated }

@[legal_model] def art73StopReportModel :
    LegalModel (Role → FactStatus → FactStatus → StopReportDuty) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "质量 issue 触发第一句停售、停配、停用及报告义务的主体限于三类明列主体；必要时停产亦同。独立疫苗配送单位不在此列。"
     scopeNote := "仅核对第一句义务主体；不判断现实主体是否兼具持有人身份，也不将同款后段召回配合义务前移。"
     externalFacts := ["主体身份类别、疫苗存在或疑似存在质量问题、必要时停产条件。"] },
   art73StopReport⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_stop_iff (role : Role) (issue necessary : FactStatus) :
    let d := art73StopReportModel.expected role issue necessary
    (d.stopSale = .established ↔
      (role = .holder ∨ role = .diseaseControl ∨ role = .vaccinationUnit) ∧
        issue = .established) ∧
    (d.stopDistribution = .established ↔
      (role = .holder ∨ role = .diseaseControl ∨ role = .vaccinationUnit) ∧
        issue = .established) ∧
    (d.stopProductionIfNecessary = .established ↔
      (role = .holder ∨ role = .diseaseControl ∨ role = .vaccinationUnit) ∧
        issue = .established ∧ necessary = .established) := by
  cases role <;> cases issue <;> cases necessary <;>
    simp [art73StopReportModel, art73StopReport, listedIn, art73StopSubjects,
      FactStatus.and, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_distributor_excluded (issue necessary : FactStatus) :
    let d := art73StopReportModel.expected .distributor issue necessary
    d.stopSale = .negated ∧ d.stopDistribution = .negated ∧ d.stopUse = .negated ∧
    d.stopProductionIfNecessary = .negated ∧ d.report = .negated := by
  cases issue <;> cases necessary <;>
    simp [art73StopReportModel, art73StopReport, listedIn, art73StopSubjects,
      FactStatus.and, FactStatus.ofBool]

@[legal_model] def art73HolderRecall (sold issue : FactStatus) (notified : Role → FactStatus)
    (recalled recorded : FactStatus) : FactStatus :=
  sold.and (issue.and (FactStatus.all
    ((art73RecallCooperators.expected.map notified) ++ [recalled, recorded])))

@[legal_model] def art73HolderRecallModel :
    LegalModel (FactStatus → FactStatus → (Role → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "疫苗已经销售且存在或疑似存在质量问题的，持有人应及时通知疾控机构、疫苗配送单位、接种单位三类对象，按规定召回并如实记录召回和通知情况。"
     scopeNote := "仅核对质量问题或疑似质量问题及已销售前提下的通知对象覆盖、召回与记录三项，不判断召回分级、时限和实际效果。"
     externalFacts := ["疫苗存在或疑似存在质量问题、疫苗已经销售、向三类对象通知、召回和如实记录事实。"] },
   art73HolderRecall⟩

/-- 第73条第一款后段：持有人召回通知、召回及记录义务以存在或疑似质量问题和已销售为前提。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_holder_recall_iff (sold issue : FactStatus) (notified : Role → FactStatus)
    (recalled recorded : FactStatus) :
    art73HolderRecallModel.expected sold issue notified recalled recorded = .established ↔
      sold = .established ∧ issue = .established ∧
      notified .diseaseControl = .established ∧
      notified .distributor = .established ∧ notified .vaccinationUnit = .established ∧
      recalled = .established ∧ recorded = .established := by
  simp [art73HolderRecallModel, art73HolderRecall, art73RecallCooperators,
    FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

@[legal_model] def art73RecallCooperation (role : Role) (sold issue : FactStatus) : FactStatus :=
  (FactStatus.ofBool (listedIn art73RecallCooperators.expected role)).and
    (sold.and issue)

@[legal_model] def art73RecallCooperationModel :
    LegalModel (Role → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "疫苗存在或疑似存在质量问题且已经销售时，疾控机构、疫苗配送单位和接种单位负召回配合义务；配送单位在配合主体中，但在第一句停配报告主体中未列名。"
     scopeNote := "配合义务因同款后段列名、存在或疑似质量问题和已销售疫苗事实共同触发，不表示其承担第一句主动停配或报告义务。"
     externalFacts := ["主体类别、疫苗存在或疑似存在质量问题及疫苗已经销售事实。"] },
   art73RecallCooperation⟩

/-- 第73条第一款后段：召回配合义务须同时具备列名主体、已销售及质量或疑似质量问题。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_recall_cooperation_iff (role : Role) (sold issue : FactStatus) :
    art73RecallCooperationModel.expected role sold issue = .established ↔
      (role = .diseaseControl ∨ role = .distributor ∨ role = .vaccinationUnit) ∧
        sold = .established ∧ issue = .established := by
  cases role <;> cases sold <;> cases issue <;>
    simp [art73RecallCooperationModel, art73RecallCooperation, listedIn,
      art73RecallCooperators, FactStatus.and, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
@[legal_model] structure EnforcementOrder where
  orderStop : FactStatus
  orderRecall : FactStatus

@[legal_model] def art73Order (competent failedStop failedRecall : FactStatus) :
    EnforcementOrder :=
  { orderStop := competent.and failedStop
    orderRecall := competent.and failedRecall }

@[legal_model] def art73OrderModel :
    LegalModel (FactStatus → FactStatus → FactStatus → EnforcementOrder) :=
  ⟨{ source := art73p2
     methods := [.literal, .systematic]
     supporting := [⟨art73p1, .relatedProvision, "前款界定停止生产、销售、配送、使用或召回义务及其主体范围。"⟩]
     conclusion := "未依照前款规定停止或召回时，药监、卫健部门按各自职责责令停止或召回；机关权限与前置违反分别核对。"
     scopeNote := "仅核对责令停止或召回的条件，不判断机关具体管辖分工；不将无第一句义务的独立配送单位直接视为未依照前款停止配送。"
     externalFacts := ["机关属于县级以上药监或卫健部门并在职责范围内、存在前款未停止或未召回事实。"] },
   art73Order⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_order_iff (competent failedStop failedRecall : FactStatus) :
    let r := art73OrderModel.expected competent failedStop failedRecall
    (r.orderStop = .established ↔
      competent = .established ∧ failedStop = .established) ∧
    (r.orderRecall = .established ↔
      competent = .established ∧ failedRecall = .established) := by
  simp [art73OrderModel, art73Order, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_distributor_order_boundary (competent failedRecall : FactStatus) :
    (art73OrderModel.expected competent
      (art73StopReportModel.expected .distributor .established .established).stopDistribution
      failedRecall).orderStop = .negated := by
  cases competent <;>
    simp [art73OrderModel, art73Order, art73StopReportModel, art73StopReport,
      listedIn, art73StopSubjects, FactStatus.and, FactStatus.ofBool]

@[legal_model] structure MisconductFacts where
  concealReport : FactStatus
  falseReport : FactStatus
  delayedReport : FactStatus
  omittedReport : FactStatus
  concealEvidence : FactStatus
  forgeEvidence : FactStatus
  destroyEvidence : FactStatus

@[legal_auxiliary "将七项禁止行为字段按三值析取合并为单一触发状态的纯组合函数"]
def misconductAny (f : MisconductFacts) : FactStatus :=
  anyFact [f.concealReport, f.falseReport, f.delayedReport, f.omittedReport,
    f.concealEvidence, f.forgeEvidence, f.destroyEvidence]

@[legal_model] def art73MisreportProhibition (role : Role) (discovered : FactStatus)
    (f : MisconductFacts) : FactStatus :=
  (FactStatus.ofBool (listedIn art73StopSubjects.expected role)).and
    (discovered.and (misconductAny f))

@[legal_model] def art73MisreportModel :
    LegalModel (Role → FactStatus → MisconductFacts → FactStatus) :=
  ⟨{ source := art73p3
     methods := [.literal, .systematic]
     supporting := [⟨art73p1, .relatedProvision, "本款禁止主体与第一句明列的三类主体保持一致。"⟩]
     conclusion := "持有人、疾控机构和接种单位发现存在或者疑似存在质量问题疫苗的，不得瞒报、谎报、缓报、漏报，也不得隐匿、伪造、毁灭证据；发现事实与任一禁止行为同时成立即为触发。独立配送单位不在本款明列主体中。"
     scopeNote := "仅核对第73条第3款禁止主体、发现事实与行为，发现与否未核定时不作违反认定；不排除第78条第4款对‘有关单位和个人’的独立适用。"
     externalFacts := ["主体类别、是否发现存在或疑似质量问题疫苗及各项报告、证据相关事实。"] },
   art73MisreportProhibition⟩

/-- 第73条第三款：违反判断须同时具备明列主体、发现质量问题或疑似问题及任一禁止行为。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_misreport_iff (role : Role) (discovered : FactStatus) (f : MisconductFacts) :
    art73MisreportModel.expected role discovered f = .established ↔
      (role = .holder ∨ role = .diseaseControl ∨ role = .vaccinationUnit) ∧
      discovered = .established ∧
      (f.concealReport = .established ∨ f.falseReport = .established ∨
        f.delayedReport = .established ∨ f.omittedReport = .established ∨
        f.concealEvidence = .established ∨ f.forgeEvidence = .established ∨
        f.destroyEvidence = .established) := by
  cases role
  · have hlist : listedIn art73StopSubjects.expected .holder = true := by decide
    simp only [art73MisreportModel, art73MisreportProhibition, misconductAny, hlist,
      FactStatus.ofBool]
    simp [FactStatus.and_eq_established_iff, FactStatus.established_and,
      anyFact7_eq_established_iff]
  · have hlist : listedIn art73StopSubjects.expected .diseaseControl = true := by decide
    simp only [art73MisreportModel, art73MisreportProhibition, misconductAny, hlist,
      FactStatus.ofBool]
    simp [FactStatus.and_eq_established_iff, FactStatus.established_and,
      anyFact7_eq_established_iff]
  · have hlist : listedIn art73StopSubjects.expected .vaccinationUnit = true := by decide
    simp only [art73MisreportModel, art73MisreportProhibition, misconductAny, hlist,
      FactStatus.ofBool]
    simp [FactStatus.and_eq_established_iff, FactStatus.established_and,
      anyFact7_eq_established_iff]
  · have hlist : listedIn art73StopSubjects.expected .distributor = false := by decide
    simp [art73MisreportModel, art73MisreportProhibition, hlist, FactStatus.ofBool,
      FactStatus.and]

/-- 第73条第三款三值对照：发现与否未核定时，即使明列主体有禁止行为仍为待定。
防误报；不作为缺陷入库；待法学复核。 -/
example :
    let f : MisconductFacts :=
      { concealReport := .established, falseReport := .negated, delayedReport := .negated,
        omittedReport := .negated, concealEvidence := .negated, forgeEvidence := .negated,
        destroyEvidence := .negated }
    art73MisreportModel.expected .holder .established f = .established ∧
    art73MisreportModel.expected .holder .negated f = .negated ∧
    art73MisreportModel.expected .holder .undetermined f = .undetermined := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_distributor_misreport (discovered : FactStatus) (f : MisconductFacts) :
    art73MisreportModel.expected .distributor discovered f = .negated := by
  simp [art73MisreportModel, art73MisreportProhibition, listedIn,
    art73StopSubjects, FactStatus.and, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_distributor_asymmetry :
    (art73StopReportModel.expected .distributor .established .established).stopDistribution = .negated ∧
    art73RecallCooperationModel.expected .distributor .established .established = .established ∧
    art73MisreportModel.expected .distributor .established
      { concealReport := .established, falseReport := .negated, delayedReport := .negated,
        omittedReport := .negated, concealEvidence := .negated, forgeEvidence := .negated,
        destroyEvidence := .negated } = .negated := by
  simp [art73StopReportModel, art73StopReport, art73RecallCooperationModel,
    art73RecallCooperation, art73MisreportModel, art73MisreportProhibition,
    listedIn, art73StopSubjects, art73RecallCooperators, FactStatus.and,
    FactStatus.ofBool]

/-! ### 第73条独立配送单位义务不对称的竞争解释候选（全部待复核） -/

@[legal_auxiliary "候选解释比较所用的合成事实场景，不是独立法定规则"]
structure DistributorCase where
  role : Role
  qualityIssue : FactStatus
  entrustedByHolder : Bool
  seriousQualityViolation : FactStatus
  otherLawObligation : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "第73条第一句文义候选解释，回指已绑定模型；不构成现行规则"]
def literalDistributor : Candidate DistributorCase where
  id := "vaccine-73-literal-subjects"
  provisionId := "cn_04_069#art73"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第73条第1款第一句明列主体文义读法"
             scopeNote := "仅比较独立配送单位第一句停配报告义务，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    (art73StopReportModel.expected c.role c.qualityIssue .established).report = .established

@[legal_auxiliary "委托履行配送是否纳入第一句义务的竞争解释候选，待复核"]
def entrustedDistributor : Candidate DistributorCase where
  id := "vaccine-73-entrusted-distribution"
  provisionId := "cn_04_069#art73"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "持有人委托配送情形下配送单位义务的体系解释候选"
             scopeNote := "仅为待核证的体系解释候选，不能视为有权解释或现行规则" }
  status := .unverified
  applies := fun c => c.entrustedByHolder = true
  holds := fun c => c.qualityIssue = .established ∧ c.entrustedByHolder = true

@[legal_auxiliary "第72条暂停配送是否涵盖独立配送单位的竞争解释候选，待复核"]
def article72Distributor : Candidate DistributorCase where
  id := "vaccine-72-suspension-distribution"
  provisionId := "cn_04_069#art72"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第72条第2款暂停配送是否及于独立配送单位的体系解释候选"
             scopeNote := "仅为待核证候选，不将第72条暂停措施自动等同于第73条第一句即时义务" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    c.qualityIssue = .established ∧ c.seriousQualityViolation = .established

@[legal_auxiliary "其他法规是否赋予独立配送单位相应义务的竞争解释候选，待复核"]
def otherLawDistributor : Candidate DistributorCase where
  id := "vaccine-other-law-duty"
  provisionId := "cn_04_069#art73"
  methods := [.systematic, .custom "外部法源核对"]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "其他药品管理法规可能另行规定配送单位义务的候选"
             scopeNote := "本模块未核对该等其他法源，仅列为待复核候选" }
  status := .unverified
  applies := fun c => c.otherLawObligation = true
  holds := fun c => c.qualityIssue = .established ∧ c.otherLawObligation = true

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distributor_candidates_unverified :
    literalDistributor.status = .unverified ∧
    entrustedDistributor.status = .unverified ∧
    article72Distributor.status = .unverified ∧
    otherLawDistributor.status = .unverified ∧
    (art73StopReportModel.expected .distributor .established .established).report = .negated := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [art73StopReportModel, art73StopReport, listedIn, art73StopSubjects,
    FactStatus.and, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distributor_readings_disagree :
    (art73StopReportModel.expected .distributor .established .established).report = .negated ∧
    DisagreeOn (fun c : DistributorCase => c.role = .distributor)
      literalDistributor.holds entrustedDistributor.holds ∧
    DisagreeOn (fun c : DistributorCase => c.role = .distributor)
      literalDistributor.holds article72Distributor.holds ∧
    DisagreeOn (fun c : DistributorCase => c.role = .distributor)
      literalDistributor.holds otherLawDistributor.holds := by
  let w : DistributorCase :=
    { role := .distributor, qualityIssue := .established, entrustedByHolder := true,
      seriousQualityViolation := .established, otherLawObligation := true }
  have hlit : ¬ literalDistributor.holds w := by
    simp [literalDistributor, w, art73StopReportModel, art73StopReport, listedIn,
      art73StopSubjects, FactStatus.and, FactStatus.ofBool]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art73StopReportModel, art73StopReport, listedIn, art73StopSubjects,
      FactStatus.and, FactStatus.ofBool]
  · exact ⟨w, rfl, Or.inr ⟨by simp [entrustedDistributor, w], hlit⟩⟩
  · exact ⟨w, rfl, Or.inr ⟨by simp [article72Distributor, w], hlit⟩⟩
  · exact ⟨w, rfl, Or.inr ⟨by simp [otherLawDistributor, w], hlit⟩⟩

/-! ## 第74条：持有人信息公开制度与七类公开事项 -/

@[legal_source] def art74p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 74, "1"⟩
  quotation := "疫苗上市许可持有人应当建立信息公开制度，按照规定在其网站上及时公开疫苗产品信息、说明书和标签、药品相关质量管理规范执行情况、批签发情况、召回情况、接受检查和处罚情况以及投保疫苗责任强制保险情况等信息。"

@[legal_model, legal_non_action] inductive DisclosureItem where
  | productInfo
  | instructionsLabels
  | qualityPractice
  | batchRelease
  | recall
  | inspectionPenalty
  | insurance
  deriving DecidableEq, Repr

@[legal_model] def art74DisclosureItems : LegalModel (List DisclosureItem) :=
  ⟨{ source := art74p1
     methods := [.literal]
     conclusion := "本条规定持有人应在网站及时公开七类明列信息。"
     scopeNote := "只登记本款明列七类，末尾‘等信息’保留开放外延。" },
   [.productInfo, .instructionsLabels, .qualityPractice, .batchRelease, .recall,
    .inspectionPenalty, .insurance]⟩

@[legal_model] def art74DisclosureItemMapping :
    LegalModel.EnumerationMapping art74DisclosureItems :=
  { entries := [("疫苗产品信息", [.productInfo]), ("说明书和标签", [.instructionsLabels]),
      ("药品相关质量管理规范执行情况", [.qualityPractice]),
      ("批签发情况", [.batchRelease]), ("召回情况", [.recall]),
      ("接受检查和处罚情况", [.inspectionPenalty]),
      ("投保疫苗责任强制保险情况", [.insurance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure DisclosureResult where
  systemEstablished : FactStatus
  itemsPublished : FactStatus

@[legal_model] def art74Disclosure (system timely : FactStatus)
    (published : DisclosureItem → FactStatus) : DisclosureResult :=
  { systemEstablished := system
    itemsPublished := timely.and
      (FactStatus.all (art74DisclosureItems.expected.map published)) }

@[legal_model] def art74DisclosureModel :
    LegalModel (FactStatus → FactStatus → (DisclosureItem → FactStatus) → DisclosureResult) :=
  ⟨{ source := art74p1
     methods := [.literal]
     conclusion := "持有人应建立信息公开制度，并在网站及时公开七类明列信息；七类中任一项未公开或及时性不成立均不能确认完整履责。"
     scopeNote := "仅核对制度建立、及时性与七类明列事项，不判断公开格式、网站具体位置及‘等信息’的其他范围。"
     externalFacts := ["信息公开制度建立、及时公开事实以及七类事项各自公开情况。"] },
   art74Disclosure⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art74_disclosure_iff (system timely : FactStatus)
    (published : DisclosureItem → FactStatus) :
    let r := art74DisclosureModel.expected system timely published
    r.systemEstablished = system ∧
    (r.itemsPublished = .established ↔
      timely = .established ∧ published .productInfo = .established ∧
      published .instructionsLabels = .established ∧
      published .qualityPractice = .established ∧
      published .batchRelease = .established ∧
      published .recall = .established ∧
      published .inspectionPenalty = .established ∧
      published .insurance = .established) := by
  simp [art74DisclosureModel, art74Disclosure, art74DisclosureItems,
    FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

/-! ## 第75条：信息共享机制与交流沟通 -/

@[legal_source] def art75p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 75, "1"⟩
  quotation := "国务院药品监督管理部门会同国务院卫生健康主管部门等建立疫苗质量、预防接种等信息共享机制。"

@[legal_source] def art75p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 75, "2"⟩
  quotation := "省级以上人民政府药品监督管理部门、卫生健康主管部门等应当按照科学、客观、及时、公开的原则，组织疫苗上市许可持有人、疾病预防控制机构、接种单位、新闻媒体、科研单位等，就疫苗质量和预防接种等信息进行交流沟通。"

@[legal_model] def art75Sharing (joint mechanism : FactStatus) : FactStatus :=
  joint.and mechanism

@[legal_model] def art75SharingModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art75p1
     methods := [.literal]
     conclusion := "国务院药监会同国务院卫健等部门建立信息共享机制，须共同建立且机制存在。"
     scopeNote := "‘等’部门范围开放，本模型不固定全部参与部门；不判断机制具体内容。"
     externalFacts := ["会同建立行为及信息共享机制建立事实。"] },
   art75Sharing⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art75_sharing_iff (joint mechanism : FactStatus) :
    art75SharingModel.expected joint mechanism = .established ↔
      joint = .established ∧ mechanism = .established := by
  exact FactStatus.and_eq_established_iff _ _

@[legal_model, legal_non_action] inductive CommunicationParty where
  | holder
  | diseaseControl
  | vaccinationUnit
  | media
  | researchInstitution
  deriving DecidableEq, Repr

@[legal_model] def art75Participants : LegalModel (List CommunicationParty) :=
  ⟨{ source := art75p2
     methods := [.literal]
     conclusion := "本款列举组织交流沟通的五类参与主体。"
     scopeNote := "仅列明本款参与主体，末尾‘等’保留开放范围。" },
   [.holder, .diseaseControl, .vaccinationUnit, .media, .researchInstitution]⟩

@[legal_model] def art75ParticipantMapping :
    LegalModel.EnumerationMapping art75Participants :=
  { entries := [("疫苗上市许可持有人", [.holder]),
      ("疾病预防控制机构", [.diseaseControl]), ("接种单位", [.vaccinationUnit]),
      ("新闻媒体", [.media]), ("科研单位", [.researchInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure CommunicationResult where
  principlesMet : FactStatus
  organizedAll : FactStatus

@[legal_model] def art75Communication (provincial principles : FactStatus)
    (organized : CommunicationParty → FactStatus) : CommunicationResult :=
  { principlesMet := provincial.and principles
    organizedAll := provincial.and
      (FactStatus.all (art75Participants.expected.map organized)) }

@[legal_model] def art75CommunicationModel :
    LegalModel (FactStatus → FactStatus → (CommunicationParty → FactStatus) →
      CommunicationResult) :=
  ⟨{ source := art75p2
     methods := [.literal]
     conclusion := "省级以上药监、卫健等部门应按科学、客观、及时、公开原则，组织五类明列主体就疫苗质量和预防接种等信息交流沟通。"
     scopeNote := "仅核对原则与五类明列主体覆盖，不判断交流频次、方式和实际效果；部门与参与主体范围均保留‘等’的开放外延。"
     externalFacts := ["省级以上部门牵头、四项原则落实及五类主体组织情况。"] },
   art75Communication⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art75_communication_iff (provincial principles : FactStatus)
    (organized : CommunicationParty → FactStatus) :
    let r := art75CommunicationModel.expected provincial principles organized
    (r.principlesMet = .established ↔
      provincial = .established ∧ principles = .established) ∧
    (r.organizedAll = .established ↔
      provincial = .established ∧ organized .holder = .established ∧
      organized .diseaseControl = .established ∧
      organized .vaccinationUnit = .established ∧
      organized .media = .established ∧
      organized .researchInstitution = .established) := by
  simp [art75CommunicationModel, art75Communication, art75Participants,
    FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

/-! ## 第76条：疫苗安全信息统一公布、误导信息核实与禁止虚假信息 -/

@[legal_source] def art76p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 76, "1"⟩
  quotation := "国家实行疫苗安全信息统一公布制度。"

@[legal_source] def art76p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 76, "2"⟩
  quotation := "疫苗安全风险警示信息、重大疫苗安全事故及其调查处理信息和国务院确定需要统一公布的其他疫苗安全信息，由国务院药品监督管理部门会同有关部门公布。全国预防接种异常反应报告情况，由国务院卫生健康主管部门会同国务院药品监督管理部门统一公布。未经授权不得发布上述信息。公布重大疫苗安全信息，应当及时、准确、全面，并按照规定进行科学评估，作出必要的解释说明。"

@[legal_source] def art76p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 76, "3"⟩
  quotation := "县级以上人民政府药品监督管理部门发现可能误导公众和社会舆论的疫苗安全信息，应当立即会同卫生健康主管部门及其他有关部门、专业机构、相关疫苗上市许可持有人等进行核实、分析，并及时公布结果。"

@[legal_source] def art76p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 76, "4"⟩
  quotation := "任何单位和个人不得编造、散布虚假疫苗安全信息。"

@[legal_model] structure UnifiedPublication where
  system : FactStatus
  centralized : FactStatus

@[legal_model] def art76Unified (system centralized : FactStatus) : UnifiedPublication :=
  { system := system
    centralized := system.and centralized }

@[legal_model] def art76UnifiedModel :
    LegalModel (FactStatus → FactStatus → UnifiedPublication) :=
  ⟨{ source := art76p1
     methods := [.literal]
     conclusion := "国家实行统一公布制度，集中统一公布判断以该制度成立为前提。"
     scopeNote := "仅核对统一公布制度与集中公布关系，不判断具体公布主体权限细节。"
     externalFacts := ["统一公布制度实际实行情况及集中公布事实。"] },
   art76Unified⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_unified_iff (system centralized : FactStatus) :
    let r := art76UnifiedModel.expected system centralized
    (r.system = system) ∧
    (r.centralized = .established ↔
      system = .established ∧ centralized = .established) := by
  simp [art76UnifiedModel, art76Unified, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive SafetyInfoKind where
  | riskWarning
  | majorIncident
  | otherDesignated
  | aefiReport
  deriving DecidableEq, Repr

@[legal_model] def art76InfoKinds : LegalModel (List SafetyInfoKind) :=
  ⟨{ source := art76p2
     methods := [.literal]
     conclusion := "本款列举四类统一公布信息：风险警示、重大事故及调查处理、国务院确定的其他信息、全国预防接种异常反应报告情况。"
     scopeNote := "仅列明本款四类信息，不判断重大事故分级标准。" },
   [.riskWarning, .majorIncident, .otherDesignated, .aefiReport]⟩

@[legal_model] def art76InfoKindMapping :
    LegalModel.EnumerationMapping art76InfoKinds :=
  { entries := [("疫苗安全风险警示信息", [.riskWarning]),
      ("重大疫苗安全事故及其调查处理信息", [.majorIncident]),
      ("国务院确定需要统一公布的其他疫苗安全信息", [.otherDesignated]),
      ("全国预防接种异常反应报告情况", [.aefiReport])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure PublicationCheck where
  designatedPublisher : FactStatus
  unauthorizedViolation : FactStatus

@[legal_model] def art76Publication (kind : SafetyInfoKind)
    (stateDrugJoint stateHealthJoint publish authorized : FactStatus) : PublicationCheck :=
  { designatedPublisher :=
      match kind with
      | .aefiReport => stateHealthJoint
      | .riskWarning | .majorIncident | .otherDesignated => stateDrugJoint
    unauthorizedViolation := publish.and authorized.not }

@[legal_model] def art76PublicationModel :
    LegalModel (SafetyInfoKind → FactStatus → FactStatus → FactStatus → FactStatus →
      PublicationCheck) :=
  ⟨{ source := art76p2
     methods := [.literal, .systematic]
     supporting := [⟨art76p1, .relatedProvision, "统一公布制度下由法定主体公布相应安全信息。"⟩]
     conclusion := "前三类安全信息由国务院药监会同有关部门公布；全国预防接种异常反应报告情况由国务院卫健委会同药监统一公布；未经授权发布即违反禁止。"
     scopeNote := "仅核对法定公布主体渠道与授权，不判断何为‘重大事故’或‘授权’的具体程序。"
     externalFacts := ["信息类别、药监与卫健依职权会同公布情况、实际发布及授权事实。"] },
   art76Publication⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_publication_publisher_iff (kind : SafetyInfoKind)
    (drugJoint healthJoint publish authorized : FactStatus) :
    (art76PublicationModel.expected kind drugJoint healthJoint publish authorized).designatedPublisher =
        .established ↔
      (match kind with
       | .aefiReport => healthJoint = .established
       | .riskWarning | .majorIncident | .otherDesignated =>
           drugJoint = .established) := by
  cases kind <;> simp [art76PublicationModel, art76Publication]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_publication_unauthorized_iff (kind : SafetyInfoKind)
    (drugJoint healthJoint publish authorized : FactStatus) :
    (art76PublicationModel.expected kind drugJoint healthJoint publish authorized).unauthorizedViolation =
        .established ↔
      publish = .established ∧ authorized = .negated := by
  cases kind <;>
    simp [art76PublicationModel, art76Publication, FactStatus.and_eq_established_iff,
      not_eq_established_iff]

@[legal_model] def art76MajorPublication (major timely accurate comprehensive assessed
    explained : FactStatus) : FactStatus :=
  major.and (FactStatus.all [timely, accurate, comprehensive, assessed, explained])

@[legal_model] def art76MajorPublicationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := art76p2
     methods := [.literal]
     conclusion := "公布重大疫苗安全信息须及时、准确、全面，并按规定科学评估和作出必要解释说明。"
     scopeNote := "仅核对六项要求并存，不判断科学评估的具体方法及解释说明的充分性。"
     externalFacts := ["重大信息公布、及时准确全面、科学评估及解释说明事实。"] },
   art76MajorPublication⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_major_publication_iff (major timely accurate comprehensive assessed
    explained : FactStatus) :
    art76MajorPublicationModel.expected major timely accurate comprehensive assessed
        explained = .established ↔
      major = .established ∧ timely = .established ∧ accurate = .established ∧
      comprehensive = .established ∧ assessed = .established ∧ explained = .established := by
  simp [art76MajorPublicationModel, art76MajorPublication,
    FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

@[legal_model] def art76MisleadingResponse (found joint verified timelyPublished : FactStatus) :
    FactStatus :=
  found.and (FactStatus.all [joint, verified, timelyPublished])

@[legal_model] def art76MisleadingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art76p3
     methods := [.literal]
     conclusion := "县级以上药监发现可能误导公众和社会舆论的信息，应立即会同卫健及其他部门、专业机构、相关持有人核实分析，并及时公布结果。"
     scopeNote := "仅核对发现、会同、核实分析与公布结果四项条件；‘立即’‘及时’作为外部事实，不折算固定时长。"
     externalFacts := ["发现可能误导信息、会同相关主体、核实分析及及时公布结果事实。"] },
   art76MisleadingResponse⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_misleading_iff (found joint verified published : FactStatus) :
    art76MisleadingModel.expected found joint verified published = .established ↔
      found = .established ∧ joint = .established ∧ verified = .established ∧
      published = .established := by
  simp [art76MisleadingModel, art76MisleadingResponse, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff]

@[legal_model] def art76FalseInfo (fabricate spread : FactStatus) : FactStatus :=
  fabricate.or spread

@[legal_model] def art76FalseInfoModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art76p4
     methods := [.literal]
     conclusion := "任何单位和个人不得编造、散布虚假疫苗安全信息；编造或散布任一成立即构成禁止违反。"
     scopeNote := "仅核对禁止违反的触发，不判断信息真假鉴别标准或责任形式。"
     externalFacts := ["编造虚假信息或散布虚假信息事实。"] },
   art76FalseInfo⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_false_info_iff (fabricate spread : FactStatus) :
    art76FalseInfoModel.expected fabricate spread = .established ↔
      fabricate = .established ∨ spread = .established := by
  exact or_eq_established_iff _ _

/-! ## 第77条：知情建议、举报渠道、核实处理与奖励 -/

@[legal_source] def art77p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 77, "1"⟩
  quotation := "任何单位和个人有权依法了解疫苗信息，对疫苗监督管理工作提出意见、建议。"

@[legal_source] def art77p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 77, "2"⟩
  quotation := "任何单位和个人有权向卫生健康主管部门、药品监督管理部门等部门举报疫苗违法行为，对卫生健康主管部门、药品监督管理部门等部门及其工作人员未依法履行监督管理职责的情况有权向本级或者上级人民政府及其有关部门、监察机关举报。有关部门、机关应当及时核实、处理；对查证属实的举报，按照规定给予举报人奖励；举报人举报所在单位严重违法行为，查证属实的，给予重奖。"

@[legal_model] structure ParticipationRights where
  accessSatisfied : FactStatus
  suggestionSatisfied : FactStatus

@[legal_model] def art77Rights (lawfulRequest accessProvided suggestionMade
    suggestionHandled : FactStatus) : ParticipationRights :=
  { accessSatisfied := lawfulRequest.and accessProvided
    suggestionSatisfied := suggestionMade.and suggestionHandled }

@[legal_model] def art77RightsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ParticipationRights) :=
  ⟨{ source := art77p1
     methods := [.literal]
     conclusion := "任何单位和个人均有权依法了解疫苗信息并提出意见、建议；权利主体不设单位或个人限制。"
     scopeNote := "仅核对依法了解与提出意见建议的实现条件，不创设机关必须采纳建议的义务。"
     externalFacts := ["依法了解请求及信息提供、意见建议提出及处理事实。"] },
   art77Rights⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art77_rights_iff (lawfulRequest accessProvided suggestionMade handled : FactStatus) :
    let r := art77RightsModel.expected lawfulRequest accessProvided suggestionMade handled
    (r.accessSatisfied = .established ↔
      lawfulRequest = .established ∧ accessProvided = .established) ∧
    (r.suggestionSatisfied = .established ↔
      suggestionMade = .established ∧ handled = .established) := by
  simp [art77RightsModel, art77Rights, FactStatus.and_eq_established_iff]

@[legal_model] structure ReportAssessment where
  rightAvailable : FactStatus
  timelyHandled : FactStatus
  ordinaryReward : FactStatus
  heavyReward : FactStatus

@[legal_model] def art77Report (reportMade toCompetent handled verified ownUnitSerious :
    FactStatus) : ReportAssessment :=
  let effective := reportMade.and toCompetent
  let rewarded := effective.and verified
  { rightAvailable := .established
    timelyHandled := effective.and handled
    ordinaryReward := rewarded
    heavyReward := rewarded.and ownUnitSerious }

@[legal_model] def art77ReportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      ReportAssessment) :=
  ⟨{ source := art77p2
     methods := [.literal]
     conclusion := "任何单位和个人均有举报权；向法定渠道举报后，部门、机关应及时核实处理；查证属实给予奖励；举报所在单位严重违法行为且查证属实给予重奖。"
     scopeNote := "举报权主体为任何单位和个人，故权利存在不依附个案事实；渠道是否属于法定范围、是否查证属实及所在单位严重违法均作为外部事实。监察机关举报渠道保留于法源文本，本模型不细分各渠道程序。"
     externalFacts := ["举报提出、渠道适当、及时核实处理、查证属实及举报所在单位严重违法行为事实。"] },
   art77Report⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art77_report_iff (reportMade toCompetent handled verified ownUnitSerious :
    FactStatus) :
    let r := art77ReportModel.expected reportMade toCompetent handled verified ownUnitSerious
    r.rightAvailable = .established ∧
    (r.timelyHandled = .established ↔
      reportMade = .established ∧ toCompetent = .established ∧ handled = .established) ∧
    (r.ordinaryReward = .established ↔
      reportMade = .established ∧ toCompetent = .established ∧ verified = .established) ∧
    (r.heavyReward = .established ↔
      reportMade = .established ∧ toCompetent = .established ∧ verified = .established ∧
      ownUnitSerious = .established) := by
  simp [art77ReportModel, art77Report, FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art77_heavy_implies_ordinary (reportMade toCompetent handled verified
    ownUnitSerious : FactStatus)
    (h : (art77ReportModel.expected reportMade toCompetent handled verified
      ownUnitSerious).heavyReward = .established) :
    (art77ReportModel.expected reportMade toCompetent handled verified
      ownUnitSerious).ordinaryReward = .established := by
  have hiff := (art77_report_iff reportMade toCompetent handled verified ownUnitSerious).2.2.2
  have hheavy := hiff.mp h
  have hord := (art77_report_iff reportMade toCompetent handled verified ownUnitSerious).2.2.1
  exact hord.mpr ⟨hheavy.1, hheavy.2.1, hheavy.2.2.1⟩

/-! ## 第78条：疫苗安全事件应急预案、报告、处置与费用 -/

@[legal_source] def art78p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 78, "1"⟩
  quotation := "县级以上人民政府应当制定疫苗安全事件应急预案，对疫苗安全事件分级、处置组织指挥体系与职责、预防预警机制、处置程序、应急保障措施等作出规定。"

@[legal_source] def art78p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 78, "2"⟩
  quotation := "疫苗上市许可持有人应当制定疫苗安全事件处置方案，定期检查各项防范措施的落实情况，及时消除安全隐患。"

@[legal_source] def art78p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 78, "3"⟩
  quotation := "发生疫苗安全事件，疫苗上市许可持有人应当立即向国务院药品监督管理部门或者省、自治区、直辖市人民政府药品监督管理部门报告；疾病预防控制机构、接种单位、医疗机构应当立即向县级以上人民政府卫生健康主管部门、药品监督管理部门报告。药品监督管理部门应当会同卫生健康主管部门按照应急预案的规定，成立疫苗安全事件处置指挥机构，开展医疗救治、风险控制、调查处理、信息发布、解释说明等工作，做好补种等善后处置工作。因质量问题造成的疫苗安全事件的补种费用由疫苗上市许可持有人承担。"

@[legal_source] def art78p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_069", "2019-12-01", ArticleId.ordinary 78, "4"⟩
  quotation := "有关单位和个人不得瞒报、谎报、缓报、漏报疫苗安全事件，不得隐匿、伪造、毁灭有关证据。"

@[legal_model, legal_non_action] inductive PlanElement where
  | grading
  | commandSystem
  | warningMechanism
  | procedure
  | safeguard
  deriving DecidableEq, Repr

@[legal_model] def art78PlanElements : LegalModel (List PlanElement) :=
  ⟨{ source := art78p1
     methods := [.literal]
     conclusion := "县级以上政府应急预案应包含事件分级、处置组织指挥体系与职责、预防预警机制、处置程序、应急保障措施五类内容。"
     scopeNote := "仅列明五类预案要素，末尾‘等’保留开放外延。" },
   [.grading, .commandSystem, .warningMechanism, .procedure, .safeguard]⟩

@[legal_model] def art78PlanElementMapping :
    LegalModel.EnumerationMapping art78PlanElements :=
  { entries := [("对疫苗安全事件分级", [.grading]),
      ("处置组织指挥体系与职责", [.commandSystem]),
      ("预防预警机制", [.warningMechanism]), ("处置程序", [.procedure]),
      ("应急保障措施", [.safeguard])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art78Plan (government : FactStatus)
    (covered : PlanElement → FactStatus) : FactStatus :=
  government.and (FactStatus.all (art78PlanElements.expected.map covered))

@[legal_model] def art78PlanModel :
    LegalModel (FactStatus → (PlanElement → FactStatus) → FactStatus) :=
  ⟨{ source := art78p1
     methods := [.literal]
     conclusion := "县级以上政府应制定疫苗安全事件应急预案，且预案覆盖五类明列要素。"
     scopeNote := "仅核对政府层级与五类明列要素，不判断预案审批、发布程序及具体分级标准。"
     externalFacts := ["县级以上政府制定预案及五类要素覆盖事实。"] },
   art78Plan⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_plan_iff (government : FactStatus) (covered : PlanElement → FactStatus) :
    art78PlanModel.expected government covered = .established ↔
      government = .established ∧ covered .grading = .established ∧
      covered .commandSystem = .established ∧ covered .warningMechanism = .established ∧
      covered .procedure = .established ∧ covered .safeguard = .established := by
  simp [art78PlanModel, art78Plan, art78PlanElements, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff]

@[legal_model] def art78HolderPlan (planFormulated regularlyChecked hazardsEliminated :
    FactStatus) : FactStatus :=
  FactStatus.all [planFormulated, regularlyChecked, hazardsEliminated]

@[legal_model] def art78HolderPlanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art78p2
     methods := [.literal]
     conclusion := "持有人应制定事件处置方案、定期检查防范措施落实情况、及时消除安全隐患。"
     scopeNote := "仅核对三项义务并存，不判断定期检查间隔及隐患消除标准。"
     externalFacts := ["处置方案制定、定期检查及消除隐患事实。"] },
   art78HolderPlan⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_holder_plan_iff (planFormulated regularlyChecked hazardsEliminated :
    FactStatus) :
    art78HolderPlanModel.expected planFormulated regularlyChecked hazardsEliminated =
        .established ↔
      planFormulated = .established ∧ regularlyChecked = .established ∧
      hazardsEliminated = .established := by
  simp [art78HolderPlanModel, art78HolderPlan, FactStatus.all_eq_established_iff]

@[legal_model, legal_non_action] inductive IncidentReporter where
  | holder
  | diseaseControl
  | vaccinationUnit
  | medicalInstitution
  deriving DecidableEq, Repr

@[legal_model] def art78Reporters : LegalModel (List IncidentReporter) :=
  ⟨{ source := art78p3
     methods := [.literal]
     conclusion := "发生疫苗安全事件须立即报告的主体包括持有人、疾控机构、接种单位和医疗机构。"
     scopeNote := "仅列本款明列四类报告主体。" },
   [.holder, .diseaseControl, .vaccinationUnit, .medicalInstitution]⟩

@[legal_model] def art78ReporterMapping :
    LegalModel.EnumerationMapping art78Reporters :=
  { entries := [("疫苗上市许可持有人", [.holder]),
      ("疾病预防控制机构", [.diseaseControl]), ("接种单位", [.vaccinationUnit]),
      ("医疗机构", [.medicalInstitution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art78Report (reporter : IncidentReporter) (happened : FactStatus)
    (toStateDrug toProvincialDrug toCountyHealth toCountyDrug : FactStatus) : FactStatus :=
  match reporter with
  | .holder => happened.and (toStateDrug.or toProvincialDrug)
  | .diseaseControl | .vaccinationUnit | .medicalInstitution =>
      happened.and (toCountyHealth.and toCountyDrug)

@[legal_model] def art78ReportModel :
    LegalModel (IncidentReporter → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := art78p3
     methods := [.literal, .systematic]
     conclusion := "持有人应立即向国务院药监或省级药监报告；疾控机构、接种单位、医疗机构应立即向县级以上卫健和药监报告。报告对象因主体类别而异。"
     scopeNote := "仅核对事件发生时的报告对象组合，不判断‘立即’的具体时间；四类主体之外的其他主体报告义务不在此模型。"
     externalFacts := ["事件发生、各主体类别及向对应机关报告事实。"] },
   art78Report⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_report_iff (reporter : IncidentReporter) (happened : FactStatus)
    (toStateDrug toProvincialDrug toCountyHealth toCountyDrug : FactStatus) :
    art78ReportModel.expected reporter happened toStateDrug toProvincialDrug
        toCountyHealth toCountyDrug = .established ↔
      happened = .established ∧
        (match reporter with
         | .holder => toStateDrug = .established ∨ toProvincialDrug = .established
         | .diseaseControl | .vaccinationUnit | .medicalInstitution =>
             toCountyHealth = .established ∧ toCountyDrug = .established) := by
  cases reporter <;>
    simp [art78ReportModel, art78Report, FactStatus.and_eq_established_iff,
      or_eq_established_iff]

@[legal_model] structure IncidentMeasures where
  commandEstablished : FactStatus
  medicalTreatment : FactStatus
  riskControl : FactStatus
  investigation : FactStatus
  informationRelease : FactStatus
  explanation : FactStatus
  revaccinationAftercare : FactStatus

@[legal_model] def art78Response (happened joint : FactStatus)
    (actual : IncidentMeasures) : IncidentMeasures :=
  let base := happened.and joint
  { commandEstablished := base.and actual.commandEstablished
    medicalTreatment := base.and actual.medicalTreatment
    riskControl := base.and actual.riskControl
    investigation := base.and actual.investigation
    informationRelease := base.and actual.informationRelease
    explanation := base.and actual.explanation
    revaccinationAftercare := base.and actual.revaccinationAftercare }

@[legal_model] def art78ResponseModel :
    LegalModel (FactStatus → FactStatus → IncidentMeasures → IncidentMeasures) :=
  ⟨{ source := art78p3
     methods := [.literal]
     conclusion := "发生事件后药监会同卫健按应急预案成立处置指挥机构，并开展医疗救治、风险控制、调查处理、信息发布、解释说明及补种等善后工作。"
     scopeNote := "仅核对处置指挥机构与七项处置善后工作，不判断应急预案具体级别和措施细节。"
     externalFacts := ["事件发生、药监会同卫健、成立指挥机构及各项处置善后事实。"] },
   art78Response⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_response_iff (happened joint : FactStatus) (actual : IncidentMeasures) :
    let r := art78ResponseModel.expected happened joint actual
    r.commandEstablished = .established ↔
      happened = .established ∧ joint = .established ∧
        actual.commandEstablished = .established := by
  simp [art78ResponseModel, art78Response, FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_all_response_iff (happened joint : FactStatus) (actual : IncidentMeasures) :
    let r := art78ResponseModel.expected happened joint actual
    r.commandEstablished = .established ∧ r.medicalTreatment = .established ∧
    r.riskControl = .established ∧ r.investigation = .established ∧
    r.informationRelease = .established ∧ r.explanation = .established ∧
    r.revaccinationAftercare = .established ↔
      happened = .established ∧ joint = .established ∧
      actual.commandEstablished = .established ∧
      actual.medicalTreatment = .established ∧ actual.riskControl = .established ∧
      actual.investigation = .established ∧ actual.informationRelease = .established ∧
      actual.explanation = .established ∧ actual.revaccinationAftercare = .established := by
  simp only [art78ResponseModel, art78Response, FactStatus.and_eq_established_iff]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2,
      h.2.2.2.2.1.2, h.2.2.2.2.2.1.2, h.2.2.2.2.2.2.2⟩
  · intro h
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, ⟨⟨h.1, h.2.1⟩, h.2.2.2.1⟩,
      ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1⟩, ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.2.1⟩,
      ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.2.2.1⟩, ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.2.2.2.1⟩,
      ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.2.2.2.2⟩⟩

@[legal_model] def art78RevaccinationCost (qualityCause borneByHolder : FactStatus) :
    FactStatus :=
  qualityCause.and borneByHolder

@[legal_model] def art78RevaccinationCostModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art78p3
     methods := [.literal]
     conclusion := "因质量问题造成疫苗安全事件的补种费用由疫苗上市许可持有人承担。"
     scopeNote := "仅核对质量原因与持有人承担两个条件；非质量问题事件的费用负担不在此模型。"
     externalFacts := ["事件由质量问题造成及持有人承担补种费用事实。"] },
   art78RevaccinationCost⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_revaccination_cost_iff (qualityCause borneByHolder : FactStatus) :
    art78RevaccinationCostModel.expected qualityCause borneByHolder = .established ↔
      qualityCause = .established ∧ borneByHolder = .established := by
  exact FactStatus.and_eq_established_iff _ _

@[legal_model] def art78Misconduct (f : MisconductFacts) : FactStatus :=
  misconductAny f

@[legal_model] def art78MisconductModel :
    LegalModel (MisconductFacts → FactStatus) :=
  ⟨{ source := art78p4
     methods := [.literal, .systematic]
     supporting := [⟨art78p3, .relatedProvision, "发生疫苗安全事件后的报告与处置义务。"⟩]
     conclusion := "有关单位和个人不得瞒报、谎报、缓报、漏报疫苗安全事件，也不得隐匿、伪造、毁灭有关证据；主体不限于第73条三类明列主体。"
     scopeNote := "仅核对七项禁止行为触发，不判断‘有关单位’的具体范围或责任形式。"
     externalFacts := ["各项报告与证据相关事实。"] },
   art78Misconduct⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_misconduct_iff (f : MisconductFacts) :
    art78MisconductModel.expected f = .established ↔
      f.concealReport = .established ∨ f.falseReport = .established ∨
      f.delayedReport = .established ∨ f.omittedReport = .established ∨
      f.concealEvidence = .established ∨ f.forgeEvidence = .established ∨
      f.destroyEvidence = .established := by
  simp only [art78MisconductModel, art78Misconduct, misconductAny]
  exact anyFact7_eq_established_iff f.concealReport f.falseReport f.delayedReport
    f.omittedReport f.concealEvidence f.forgeEvidence f.destroyEvidence

/-! ## 综合回归与控制例 -/

/-- 合成回归：独立配送单位遇到质量问题且已销售时，第一句停配/报告义务不成立，
但召回配合义务成立；同一持有人则第一句义务成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem art73_regression_distributor_vs_holder :
    let issue := FactStatus.established
    let cooperation := art73RecallCooperationModel.expected .distributor .established issue
    let cooperationNoIssue := art73RecallCooperationModel.expected .distributor .established .negated
    let holderStop := art73StopReportModel.expected .holder issue .established
    let distributorStop := art73StopReportModel.expected .distributor issue .established
    cooperation = .established ∧ cooperationNoIssue = .negated ∧
    holderStop.stopDistribution = .established ∧
    holderStop.report = .established ∧ distributorStop.stopDistribution = .negated ∧
    distributorStop.report = .negated := by
  simp [art73RecallCooperationModel, art73RecallCooperation, art73StopReportModel,
    art73StopReport, listedIn, art73StopSubjects, art73RecallCooperators,
    FactStatus.and, FactStatus.ofBool]

/-- 合成回归：第72条严重违反质量管理规范时暂停与整改均触发，但未经检查符合不得恢复；
检查符合而整改未完成仍不得恢复。防误报；不作为缺陷入库；待法学复核。 -/
theorem art72_regression_resume :
    let suspended := art72SuspensionModel.expected .established .established .established
    let noInspection := art72SuspensionModel.expected .established .established .negated
    let noRectification := art72SuspensionModel.expected .established .negated .established
    suspended.orderSuspend = .established ∧ suspended.orderRectify = .established ∧
    suspended.mayResume = .established ∧ noInspection.mayResume = .negated ∧
    noRectification.mayResume = .negated := by
  simp [art72SuspensionModel, art72Suspension, FactStatus.and]

/-- 合成回归：第76条不同类别信息的法定公布主体不同；未经授权发布在授权否定时构成违反。防误报；不作为缺陷入库；待法学复核。 -/
theorem art76_regression_publisher :
    (art76PublicationModel.expected .aefiReport .negated .established .established .established).designatedPublisher =
        .established ∧
    (art76PublicationModel.expected .riskWarning .negated .established .established .established).designatedPublisher =
        .negated ∧
    (art76PublicationModel.expected .riskWarning .established .established .established .negated).unauthorizedViolation =
        .established := by
  simp [art76PublicationModel, art76Publication, FactStatus.and, FactStatus.not]

/-- 合成回归：第78条持有人只向县级药监报告不满足报告对象；应向国务院或省级药监报告。
疾控机构须同时向县级卫健和药监报告。防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_regression_reporters :
    art78ReportModel.expected .holder .established .negated .negated .established .established =
        .negated ∧
    art78ReportModel.expected .holder .established .established .negated .negated .negated =
        .established ∧
    art78ReportModel.expected .diseaseControl .established .negated .negated .established .established =
        .established ∧
    art78ReportModel.expected .diseaseControl .established .negated .negated .established .negated =
        .negated := by
  simp [art78ReportModel, art78Report, FactStatus.and, FactStatus.or]

end CnLaw.Semantics.VaccineQualityHandling
