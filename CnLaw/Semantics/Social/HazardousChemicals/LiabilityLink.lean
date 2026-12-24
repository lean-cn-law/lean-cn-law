import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国危险化学品安全法》第一百二十四条与第一百二十条责任衔接

2026 年 5 月 1 日施行的现行文本（`cn_06_030`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第一百二十四条第一款（危险特性尚未确定时的鉴定与目录调整）、第二款
（不得擅自从事生产、储存、使用、经营、运输等活动的禁止规范），第一百二十条
（违反本法规定构成治安违法或犯罪时的衔接），并引用第九十八条、第一百条罚则
原文核对本法行政责任衔接前提；其他单行法与配套解释仍只作外部核定事实，不编造条文。
第一百二十四条第一款按三类危险特性分别未定即分别启动对应部门鉴定的读法建模，该读法
仅为解释假设；条文亦可读为危险特性整体尚未确定时触发三方分工。
第一百二十四条第二款禁止规范与本法行政责任之间的衔接仅以并列候选状态分类建模，
全部标为 `unverified`，不进入现行规则集，也不主张两种解释对同一规则构成分歧。
不擅自定性为立法瑕疵、解释空白或有意留白。
-/
namespace CnLaw.Semantics.HazardousChemicals

open CnLaw CnLaw.Organization

/-- 纯三值逻辑辅助判据：析取确定为真当且仅当至少一支确定为真。 -/
@[legal_auxiliary "三值逻辑析取判据，用于分解责任衔接条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第一百二十四条第一款：危险特性鉴定与目录调整 -/

/-- 危险特性尚未确定及目录调整输入。三类特性分别对应应急管理、生态环境、
卫生健康部门的鉴定组织职责；鉴定是否已形成结果，是目录调整程序的前置事实。 -/
@[legal_model] structure HazardScope where
  physicalUndetermined : FactStatus
  ecoUndetermined : FactStatus
  toxicUndetermined : FactStatus
  /-- 三类鉴定已依第一款形成鉴定结果；第二句目录调整须以此为前提。 -/
  appraisalConcluded : FactStatus
  /-- 根据鉴定结果需要调整危险化学品目录。 -/
  needsDirectoryAdjustment : FactStatus

/-- 第一百二十四条第一款结果：三项鉴定组织职责与目录调整程序触发。 -/
@[legal_model] structure AssessmentResult where
  physicalAppraisalDuty : FactStatus
  ecologicalAppraisalDuty : FactStatus
  toxicAppraisalDuty : FactStatus
  directoryProcedureTrigger : FactStatus

@[legal_model] def assessmentRules (h : HazardScope) : AssessmentResult where
  physicalAppraisalDuty := h.physicalUndetermined
  ecologicalAppraisalDuty := h.ecoUndetermined
  toxicAppraisalDuty := h.toxicUndetermined
  directoryProcedureTrigger := h.appraisalConcluded.and h.needsDirectoryAdjustment

@[legal_source] def article124p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 124, "1"⟩
  quotation := "化学品的危险特性尚未确定的，由国务院应急管理、生态环境、卫生健康部门分别负责组织对该化学品的物理危险性、生态环境危害性、毒理特性进行鉴定。\n根据鉴定结果需要调整危险化学品目录的，依照本法第三条第二款的规定办理。"

@[legal_model] def assessmentModel : LegalModel (HazardScope → AssessmentResult) :=
  ⟨{ source := article124p1
     methods := [.literal]
     conclusion := "危险特性尚未确定时，国务院应急管理、生态环境、卫生健康部门分别组织物理危险性、生态环境危害性和毒理特性鉴定；鉴定已形成结果且根据该结果需要调整危险化学品目录时，按第三条第二款办理。"
     scopeNote := "只判断鉴定组织职责与目录程序触发，不判断具体由哪个内设机构实施、鉴定结论或第三条第二款程序本身；本专题文本未给出第三条第二款原文。按物理、生态、毒理三类特性分别未定即分别启动对应部门鉴定为本模型解释假设；条文亦可读为危险特性整体尚未确定时触发三方分工，该读法未被本模型采纳且两种读法均待法学复核。"
     assumptions := ["将第一句读为各类危险特性分别尚未确定即分别启动对应部门鉴定，而非危险特性整体尚未确定触发三方分工；该读法仅为解释假设。"]
     externalFacts := ["化学品各类危险特性是否尚未确定、三类鉴定是否已形成结果以及根据鉴定结果是否需要调整危险化学品目录。"] },
   assessmentRules⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem assessment_spec (h : HazardScope) :
    ((assessmentModel.expected h).physicalAppraisalDuty = .established ↔
        h.physicalUndetermined = .established) ∧
      ((assessmentModel.expected h).ecologicalAppraisalDuty = .established ↔
        h.ecoUndetermined = .established) ∧
      ((assessmentModel.expected h).toxicAppraisalDuty = .established ↔
        h.toxicUndetermined = .established) ∧
      ((assessmentModel.expected h).directoryProcedureTrigger = .established ↔
        h.appraisalConcluded = .established ∧ h.needsDirectoryAdjustment = .established) := by
  constructor
  · simp [assessmentModel, assessmentRules]
  · constructor
    · simp [assessmentModel, assessmentRules]
    · constructor
      · simp [assessmentModel, assessmentRules]
      · simp [assessmentModel, assessmentRules, FactStatus.and_eq_established_iff]

/-! ## 第一百二十四条第二款：未确定特性化学品的禁止活动 -/

/-- 第一百二十四条第二款所列五类活动。任何一类发生即需审查禁止条件；
具体活动是否属于“擅自”由外部授权事实核定。文末“等活动”为开放列举，
未列明的同类危险化学品活动由外部核定字段 `otherListedLikeActivity` 承载。 -/
@[legal_model] structure Activity where
  production : Bool
  storage : Bool
  use : Bool
  operation : Bool
  transport : Bool
  /-- 五类列明活动之外，依“等”开放表述由外部核定的其他危险化学品活动。 -/
  otherListedLikeActivity : FactStatus

/-- 是否实施本条活动：列明五类任一发生即为确定成立；
均未发生时由开放兜底字段的外部核定结果决定，不直接封闭开放“等”活动。 -/
@[legal_model] def undertaking (a : Activity) : FactStatus :=
  if a.production || a.storage || a.use || a.operation || a.transport then .established
  else a.otherListedLikeActivity

/-- 禁止条件：化学品危险特性尚未确定且从事行为属擅自，并实施五类列明活动之一
或依“等”属于其他同类活动。无任何活动时禁止不触发；特性未定、擅自状态缺证或
开放活动未定时保留未定。 -/
@[legal_model] def prohibition (hazardUnknown unauthorized : FactStatus)
    (a : Activity) : FactStatus :=
  (hazardUnknown.and unauthorized).and (undertaking a)

@[legal_source] def article124p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 124, "2"⟩
  quotation := "化学品的危险特性尚未确定的，任何单位和个人不得擅自从事该化学品的生产、储存、使用、经营、运输等活动。"

@[legal_model] def prohibitionModel :
    LegalModel (FactStatus → FactStatus → Activity → FactStatus) :=
  ⟨{ source := article124p2
     methods := [.literal]
     conclusion := "危险特性尚未确定时，禁止任何单位和个人擅自从事生产、储存、使用、经营、运输等活动；五类列明活动任一发生或依“等”属于其他同类活动，且同时具备特性未定与擅自两项事实时，禁止规范成立。"
     scopeNote := "仅判断禁止规范的适用条件，不判断是否存在行政许可、例外或具体单位个人的违法责任；本款本身未配置罚款等行政罚则，也不能由禁止规范本身直接推出无责任。文末“等”为开放列举，未列明活动由外部核定，不因五类列明活动均未发生而直接否定。"
     externalFacts := ["危险特性是否尚未确定、是否经过合法授权、是否实施五类列明活动之一，以及未列明活动是否依“等”属于其他同类危险化学品活动。"] },
   prohibition⟩

/-- 三值活动谓词的原始字段规格：将 `undertaking` 展开为五项原始布尔值与开放项。 -/
@[legal_auxiliary "展开五项原始布尔值与开放项的活动谓词辅助规格，不构成独立规则"]
private theorem undertaking_established_iff (a : Activity) :
    undertaking a = .established ↔
      a.production = true ∨ a.storage = true ∨ a.use = true ∨
        a.operation = true ∨ a.transport = true ∨
        a.otherListedLikeActivity = .established := by
  cases a with
  | mk p s u o t other =>
    cases p <;> cases s <;> cases u <;> cases o <;> cases t <;> cases other <;>
      decide

/-- 防误报；不作为缺陷入库；待法学复核。禁止规范成立恰好要求五项原始布尔活动
任一为真或开放“等”项确定成立，且特性未定与擅自两项事实均确定成立；规格直接以
原始字段书写，不以共享谓词自我对照。 -/
theorem prohibition_iff (unknown unauthorized : FactStatus) (a : Activity) :
    prohibitionModel.expected unknown unauthorized a = .established ↔
      (a.production = true ∨ a.storage = true ∨ a.use = true ∨
        a.operation = true ∨ a.transport = true ∨
        a.otherListedLikeActivity = .established) ∧
      unknown = .established ∧ unauthorized = .established := by
  simp only [prohibitionModel, prohibition]
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    undertaking_established_iff]
  constructor
  · rintro ⟨⟨hunknown, hunauthed⟩, hactivity⟩
    exact ⟨hactivity, hunknown, hunauthed⟩
  · rintro ⟨hactivity, hunknown, hunauthed⟩
    exact ⟨⟨hunknown, hunauthed⟩, hactivity⟩

/-- 逐项单独置真基线：五项列明活动均否且开放“等”项否定。 -/
private def prohibitionBase : Activity :=
  { production := false, storage := false, use := false, operation := false,
    transport := false, otherListedLikeActivity := .negated }

/-- 防误报；不作为缺陷入库；待法学复核。五项列明活动与开放“等”项逐项单独置真
（其余项均否）时，在特性未定且擅自均确定成立下禁止均成立；任何一项从活动谓词
遗漏都会使对应合取支失效。 -/
theorem prohibition_each_activity_sufficient :
    prohibitionModel.expected .established .established
      ({ prohibitionBase with production := true } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ prohibitionBase with storage := true } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ prohibitionBase with use := true } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ prohibitionBase with operation := true } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ prohibitionBase with transport := true } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ prohibitionBase with otherListedLikeActivity := .established } : Activity) = .established := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。核验全否时开放“等”项兜底、特性未定
事实已证实与不知其是否成立的区分：特性未定已证实时禁止可成立，特性是否未定
未确定时保留未定；擅自确定否定或特性确定否定时禁止否定。 -/
theorem prohibition_boundaries :
    let all : Activity :=
      { production := false, storage := false, use := false, operation := false,
        transport := false, otherListedLikeActivity := .negated }
    prohibitionModel.expected .established .established all = .negated ∧
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .undetermined } : Activity) = .undetermined ∧
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .established } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ all with production := true } : Activity) = .established ∧
    prohibitionModel.expected .undetermined .established
      ({ all with production := true } : Activity) = .undetermined ∧
    prohibitionModel.expected .established .undetermined
      ({ all with production := true } : Activity) = .undetermined ∧
    prohibitionModel.expected .negated .established
      ({ all with production := true } : Activity) = .negated ∧
    prohibitionModel.expected .established .negated
      ({ all with production := true } : Activity) = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。全否时开放“等”项未定使禁止兜底未定，
开放项否定使禁止否定；缺少擅自证据（擅自未定）或特性是否未定缺证时，未定状态
传播至禁止结论，不被强行肯定或否定。 -/
theorem prohibition_undetermined_propagation :
    let all : Activity :=
      { production := false, storage := false, use := false, operation := false,
        transport := false, otherListedLikeActivity := .negated }
    let listed : Activity := { all with transport := true }
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .undetermined } : Activity) = .undetermined ∧
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .negated } : Activity) = .negated ∧
    prohibitionModel.expected .established .undetermined listed = .undetermined ∧
    prohibitionModel.expected .undetermined .established listed = .undetermined ∧
    prohibitionModel.expected .established .negated listed = .negated ∧
    prohibitionModel.expected .negated .established listed = .negated := by
  decide

/-! ## 第一百二十条：治安处罚与刑事责任衔接 -/

@[legal_model] structure Article120Facts where
  violatesThisLaw : FactStatus
  publicSecurityViolation : FactStatus
  crime : FactStatus

@[legal_model] structure Article120Result where
  publicSecurityPenaltyDuty : FactStatus
  criminalDuty : FactStatus

@[legal_model] def article120Rules (f : Article120Facts) : Article120Result where
  publicSecurityPenaltyDuty := f.violatesThisLaw.and f.publicSecurityViolation
  criminalDuty := f.violatesThisLaw.and f.crime

@[legal_source] def article120 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 120, "1"⟩
  quotation := "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] def article120Model : LegalModel (Article120Facts → Article120Result) :=
  ⟨{ source := article120
     methods := [.literal]
     conclusion := "违反本法规定且构成违反治安管理行为的，衔接治安管理处罚；违反本法规定且构成犯罪的，衔接刑事责任。两项衔接均以违反本法规定为前提。"
     scopeNote := "仅判断两项外部法律责任的衔接条件，不判断治安管理处罚或犯罪的构成要件、种类与幅度，也不表明本法设有对应行政罚款罚则。"
     externalFacts := ["行为是否违反本法、是否构成违反治安管理行为以及是否构成犯罪。"] },
   article120Rules⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem article120_spec (f : Article120Facts) :
    ((article120Model.expected f).publicSecurityPenaltyDuty = .established ↔
        f.violatesThisLaw = .established ∧ f.publicSecurityViolation = .established) ∧
      ((article120Model.expected f).criminalDuty = .established ↔
        f.violatesThisLaw = .established ∧ f.crime = .established) := by
  constructor <;> simp [article120Model, article120Rules, FactStatus.and_eq_established_iff]

/-! ## 第一百二十四条第二款与本法行政责任的衔接 -/

@[legal_source] def article98p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 98, "1"⟩
  quotation := "生产、使用、经营国家禁止生产、使用、经营的危险化学品的，由应急管理部门责令停止生产、使用、经营活动，有违法所得的，没收违法所得，并没收违法生产、使用、经营的危险化学品以及用于违法生产、使用、经营的工具、设备、原料等；违法生产、使用、经营的危险化学品货值金额不足十万元的，并处三十万元以上五十万元以下的罚款；货值金额十万元以上的，并处货值金额五倍以上十倍以下的罚款。"

@[legal_source] def article98p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 98, "3"⟩
  quotation := "违反国家关于危险化学品使用的限制性规定使用危险化学品的，依照本条第一款的规定处理、处罚。"

@[legal_source] def article100p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 100, "1"⟩
  quotation := "未依法取得危险化学品安全生产许可证从事危险化学品生产，或者未依法取得工业产品生产许可证从事危险化学品及其包装物、容器生产的，分别依照有关安全生产许可、工业产品生产许可法律、行政法规的规定处理、处罚。"

@[legal_source] def article100p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 100, "2"⟩
  quotation := "违反本法规定，化工企业未取得危险化学品安全使用许可证，使用危险化学品从事生产的，由应急管理部门责令限期改正，处十万元以上五十万元以下的罚款；逾期不改正的，责令停产整顿。"

@[legal_source] def article100p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ArticleId.ordinary 100, "3"⟩
  quotation := "违反本法规定，未取得危险化学品经营许可证从事危险化学品经营的，由应急管理部门责令停止经营活动，没收违法经营的危险化学品以及违法所得，并处十万元以上五十万元以下的罚款。"

/-- 责任衔接输入。`article98Scope`、`article100Scope` 分别表示行为是否落入
第九十八条（生产、使用、经营国家禁止的危险化学品或违反使用限制性规定）与
第一百条（未取得安全生产许可、安全使用许可或经营许可）罰则的适用范围；
两条罚则原文已由上列法源引文给出，具体归类仍作外部核定事实。该两条仅为
本模型所选的外部归类，不穷尽本法其他责任条款。`otherLawAvailable` 表示
其他单行法或配套规定是否另有责任依据。 -/
@[legal_model] structure LiabilityCase where
  hazardUnknown : FactStatus
  unauthorized : FactStatus
  activity : Activity
  article98Scope : FactStatus
  article100Scope : FactStatus
  publicSecurityScope : FactStatus
  crimeScope : FactStatus
  otherLawAvailable : FactStatus

@[legal_model] structure LiabilityResult where
  prohibition : FactStatus
  thisLawAdministrative : FactStatus
  externalOrCriminal : FactStatus

@[legal_model] def liabilityRules (f : LiabilityCase) : LiabilityResult where
  prohibition := prohibition f.hazardUnknown f.unauthorized f.activity
  thisLawAdministrative := f.article98Scope.or f.article100Scope
  externalOrCriminal := f.otherLawAvailable.or (f.publicSecurityScope.or f.crimeScope)

@[legal_model] def liabilityLinkModel : LegalModel (LiabilityCase → LiabilityResult) :=
  ⟨{ source := article124p2
     methods := [.literal, .systematic]
     supporting := [⟨article98p1, .relatedProvision, "第九十八条第一款：生产、使用、经营国家禁止的危险化学品的罚则。"⟩,
                    ⟨article98p3, .relatedProvision, "第九十八条第三款：违反使用限制性规定使用危险化学品的，依照第一款处罚。"⟩,
                    ⟨article100p1, .relatedProvision, "第一百条第一款：无安全生产许可证或无工业产品生产许可证生产的，依照相关许可法律、行政法规处理处罚。"⟩,
                    ⟨article100p2, .relatedProvision, "第一百条第二款：未取得安全使用许可证使用危险化学品从事生产的罚则。"⟩,
                    ⟨article100p3, .relatedProvision, "第一百条第三款：未取得经营许可证经营危险化学品的罚则。"⟩,
                    ⟨article120, .relatedProvision, "第一百二十条仅衔接治安管理处罚与刑事责任，不替代本法行政罚款罚则。"⟩]
     conclusion := "第一百二十四条第二款本身设定禁止规范；在本模型所选范围内，本法行政责任渠道限于第九十八条、第一百条所指情形（禁止类别、使用限制与无证生产、使用、经营），其他单行法以及第一百二十条则分别属于外部或治安、刑事责任衔接。"
     scopeNote := "第九十八条、第一百条罚则原文已由本条 supporting 法源引文给出；模型只对行为“是否落入其适用范围”作外部输入。第九十八条、第一百条仅为本模型所选的两条外部归类，不能穷尽本法其他责任条款；第一百二十四条第二款只设禁止规范，不能由该禁止本身直接推出无责任。运输、储存等未被所引两条文覆盖的情形不视为当然有罚则，也不宣称其他法、其他本法条款或解释一定不能覆盖。"
     externalFacts := ["是否属于国家禁止生产、使用、经营的危险化学品或违反使用限制性规定，是否属于无证生产、使用、经营，是否另有其他法律依据，以及是否构成治安违法或犯罪。"] },
   liabilityRules⟩

/-- 防误报；不作为缺陷入库；待法学复核。本法行政责任渠道的成立条件限于
第九十八条或第一百条适用范围的析取；外部法律或治安、刑事责任另行判断。
所引两条仅为本模型所选外部归类，不穷尽本法。 -/
theorem liabilityLink_spec (f : LiabilityCase) :
    ((liabilityLinkModel.expected f).thisLawAdministrative = .established ↔
        f.article98Scope = .established ∨ f.article100Scope = .established) ∧
      ((liabilityLinkModel.expected f).externalOrCriminal = .established ↔
        f.otherLawAvailable = .established ∨ f.publicSecurityScope = .established ∨
          f.crimeScope = .established) := by
  constructor
  · simp [liabilityLinkModel, liabilityRules, or_established_iff]
  · simp [liabilityLinkModel, liabilityRules, or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。核心文本衔接：禁止规范成立，但行为既不
落入第九十八条、第一百条范围，亦无其他法律依据、治安违法或犯罪时，在本模型
所选渠道内本法行政责任与外部、刑事衔接渠道均不成立；本定理不断言不存在其他
解释、本法其他责任条款或配套规定，也不由第一百二十四条禁止本身推出无责任。 -/
theorem prohibition_without_liability_link (f : LiabilityCase)
    (hp : (liabilityLinkModel.expected f).prohibition = .established)
    (h98 : f.article98Scope = .negated)
    (h100 : f.article100Scope = .negated)
    (hother : f.otherLawAvailable = .negated)
    (hsec : f.publicSecurityScope = .negated)
    (hcrime : f.crimeScope = .negated) :
    (liabilityLinkModel.expected f).prohibition = .established ∧
      (liabilityLinkModel.expected f).thisLawAdministrative = .negated ∧
      (liabilityLinkModel.expected f).externalOrCriminal = .negated := by
  refine ⟨hp, ?_, ?_⟩
  · simp [liabilityLinkModel, liabilityRules, h98, h100, FactStatus.or]
  · simp [liabilityLinkModel, liabilityRules, hother, hsec, hcrime, FactStatus.or]

/-! ## 互斥候选状态分类：均未核验，不进入现行规则集 -/

/-- 由已绑定责任衔接模型派生的三值渠道存在状态：在本模型所选责任渠道范围内，
至少一项已确证成立、均被否定或至少一项未定。仅作互斥状态分类，不构成独立规则。 -/
@[legal_auxiliary "由已绑定责任衔接模型派生的三值渠道存在状态，仅作互斥状态分类"]
def channelAvailability (f : LiabilityCase) : FactStatus :=
  (liabilityLinkModel.expected f).thisLawAdministrative.or
    (liabilityLinkModel.expected f).externalOrCriminal

/-- 两项候选状态分类，不再作为对同一规则的两种解释分歧主张。与
`channelAvailability` 的同一“有无可用渠道”状态对应：`externalFill = false` 表示
所建渠道均被否定（无渠道状态），`externalFill = true` 表示至少一项渠道确证成立
（有渠道状态）；两项分类同样只覆盖本模型所选第九十八条、第一百条与外部、治安、
刑事渠道，不穷尽本法，亦不由第一百二十四条禁止本身推出无责任。适用域均限定为
禁止规范已经成立；均标 `unverified`，不擅自定性。 -/
@[legal_model]
def liabilityCandidate (externalFill : Bool) : Interpretation.Candidate LiabilityCase where
  id := if externalFill then "hazardousChemicals.link.externalFill"
    else "hazardousChemicals.link.textGap"
  provisionId := "cn_06_030:124"
  methods := if externalFill then [.systematic, .purposive] else [.literal, .systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国危险化学品安全法》第一百二十四条、第一百二十条"
    scopeNote := "仅作所建责任渠道有无的互斥状态分类，不主张两种解释对同一规则构成分歧；第九十八条、第一百条仅为所选两条外部归类，不能穷尽本法；第一百二十四条只写禁止，不能直接推出无责任。第九十八条、第一百条罚则已引文核对，其他单行法及配套解释原文仍待法学复核补充。" }
  status := .unverified
  applies := fun f =>
    prohibition f.hazardUnknown f.unauthorized f.activity = .established
  holds := fun f =>
    if externalFill then channelAvailability f = .established
    else channelAvailability f = .negated

@[legal_model] def liabilityCandidates (_ : LiabilityCase) :
    List (Interpretation.Candidate LiabilityCase) :=
  [liabilityCandidate false, liabilityCandidate true]

@[legal_model] def liabilityCandidateBinding :
    LegalModel (LiabilityCase → List (Interpretation.Candidate LiabilityCase)) :=
  ⟨{ source := article124p2
     methods := [.literal, .systematic]
     supporting := [⟨article120, .relatedProvision, "第一百二十条衔接治安管理处罚与刑事责任，作为外部或刑事渠道的一部分。"⟩]
     conclusion := "禁止规范成立后，按所建责任渠道的有无并列两个互斥状态分类：所建渠道均被否定（无渠道状态）与至少一项渠道确证成立（有渠道状态）；二者均未核验，不进入现行规则集。"
     scopeNote := "仅为所建责任渠道有无的互斥状态分类，不主张两种解释对同一规则构成解释分歧，也未识别出改变适用规则的解释依据；分类只覆盖本模型所选第九十八条、第一百条与外部、治安、刑事渠道，不穷尽本法，也不由第一百二十四条禁止本身推出无责任。其他单行法及配套解释仍待法学复核。"
     externalFacts := ["是否落入第九十八条、第一百条罚则范围，是否另有其他法律依据，以及是否构成治安违法或犯罪。"] },
   liabilityCandidates⟩

/-- 无渠道/有渠道状态分类的样本：禁止成立且所建五项渠道均被否定。 -/
private def liabilityChannelSample : LiabilityCase :=
  { hazardUnknown := .established, unauthorized := .established,
    activity := { production := true, storage := false, use := false,
                  operation := false, transport := false,
                  otherListedLikeActivity := .negated },
    article98Scope := .negated, article100Scope := .negated,
    publicSecurityScope := .negated, crimeScope := .negated,
    otherLawAvailable := .negated }

/-- 防误报；不作为缺陷入库；待法学复核。两项候选状态分类均未核验且不进入现行
规则集；二者就同一渠道存在状态互斥（不可能同时成立），在禁止成立且所建渠道均
否定时仅“无渠道”分类成立、渠道状态为否定；本定理不主张两种解释对同一规则
作出不同回答，也不将任一方作为现行规则或已确认缺陷。 -/
theorem liability_candidates_unverified_and_mutually_exclusive :
    (liabilityCandidateBinding.expected liabilityChannelSample).map (·.status) =
        [.unverified, .unverified] ∧
    (liabilityCandidateBinding.expected liabilityChannelSample).all
        (fun c => !c.isCurrent) = true ∧
    channelAvailability liabilityChannelSample = .negated ∧
    (liabilityCandidate false).holds liabilityChannelSample ∧
    ¬ (liabilityCandidate true).holds liabilityChannelSample ∧
    (∀ f : LiabilityCase,
      ¬ ((liabilityCandidate false).holds f ∧ (liabilityCandidate true).holds f)) ∧
    (liabilityLinkModel.expected liabilityChannelSample).prohibition = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [liabilityCandidateBinding, liabilityCandidates, liabilityCandidate]
  · simp [liabilityCandidateBinding, liabilityCandidates, liabilityCandidate,
      Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]
  · simp [channelAvailability, liabilityLinkModel, liabilityRules, liabilityChannelSample,
      FactStatus.or]
  · simp [liabilityCandidate, channelAvailability, liabilityLinkModel, liabilityRules,
      liabilityChannelSample, FactStatus.or]
  · simp [liabilityCandidate, channelAvailability, liabilityLinkModel, liabilityRules,
      liabilityChannelSample, FactStatus.or]
  · intro f
    simp only [liabilityCandidate]
    cases channelAvailability f <;> simp
  · simp [liabilityLinkModel, liabilityRules, prohibition, liabilityChannelSample,
      FactStatus.and, undertaking, FactStatus.or]

end CnLaw.Semantics.HazardousChemicals
