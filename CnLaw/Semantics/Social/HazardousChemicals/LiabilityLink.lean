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
第一百二十四条第二款禁止规范与本法行政责任之间的衔接仅以并列候选解释建模，全部
标为 `unverified`，不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。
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
     scopeNote := "只判断鉴定组织职责与目录程序触发，不判断具体由哪个内设机构实施、鉴定结论或第三条第二款程序本身；本专题文本未给出第三条第二款原文。"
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
     scopeNote := "仅判断禁止规范的适用条件，不判断是否存在行政许可、例外或具体单位个人的违法责任；本款本身未配置罚款等行政罚则。文末“等”为开放列举，未列明活动由外部核定，不因五类列明活动均未发生而直接否定。"
     externalFacts := ["危险特性是否尚未确定、是否经过合法授权、是否实施五类列明活动之一，以及未列明活动是否依“等”属于其他同类危险化学品活动。"] },
   prohibition⟩

/-- 防误报；不作为缺陷入库；待法学复核。禁止规范成立恰好要求实施五类列明活动之一
或依“等”属于其他同类活动，且特性未定与擅自两项事实均确定成立。 -/
theorem prohibition_iff (unknown unauthorized : FactStatus) (a : Activity) :
    prohibitionModel.expected unknown unauthorized a = .established ↔
      undertaking a = .established ∧ unknown = .established ∧ unauthorized = .established := by
  simp only [prohibitionModel, prohibition]
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

/-- 防误报；不作为缺陷入库；待法学复核。核验五类列明活动、无活动、开放“等”活动、
特性未定或授权状态未定等边界分支。 -/
theorem prohibition_boundaries :
    let all : Activity :=
      { production := false, storage := false, use := false, operation := false,
        transport := false, otherListedLikeActivity := .negated }
    prohibitionModel.expected .established .established all = .negated ∧
    prohibitionModel.expected .established .established
      ({ all with transport := true } : Activity) = .established ∧
    prohibitionModel.expected .undetermined .established
      ({ all with production := true } : Activity) = .undetermined ∧
    prohibitionModel.expected .established .negated
      ({ all with storage := true } : Activity) = .negated ∧
    prohibitionModel.expected .negated .established
      ({ all with use := true } : Activity) = .negated ∧
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .established } : Activity) = .established ∧
    prohibitionModel.expected .established .established
      ({ all with otherListedLikeActivity := .undetermined } : Activity) = .undetermined := by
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
第一百条（未取得安全生产许可、安全使用许可或经营许可）罚则的适用范围，
两条罚则原文已由上列法源引文给出，具体归类仍作外部核定事实；
`otherLawAvailable` 表示其他单行法或配套规定是否另有责任依据。 -/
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
     conclusion := "第一百二十四条第二款本身设定禁止规范；本法范围内可考虑的行政责任渠道限于第九十八条、第一百条所指情形（禁止类别、使用限制与无证生产、使用、经营），其他单行法以及第一百二十条则分别属于外部或治安、刑事责任衔接。"
     scopeNote := "第九十八条、第一百条罚则原文已由本条 supporting 法源引文给出；模型只对行为“是否落入其适用范围”作外部输入，不把运输、储存等未被两条文覆盖的情形视为当然有罚则，也不宣称其他法或解释一定不能覆盖。"
     externalFacts := ["是否属于国家禁止生产、使用、经营的危险化学品或违反使用限制性规定，是否属于无证生产、使用、经营，是否另有其他法律依据，以及是否构成治安违法或犯罪。"] },
   liabilityRules⟩

/-- 防误报；不作为缺陷入库；待法学复核。本法行政责任渠道的成立条件限于
第九十八条或第一百条适用范围的析取；外部法律或治安、刑事责任另行判断。 -/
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
落入第九十八条、第一百条范围，亦无其他法律依据、治安违法或犯罪时，本法行政责任
与外部、刑事衔接渠道均不成立；本定理不断言不存在其他解释或配套规定。 -/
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

/-! ## 并列候选解释：均未核验，不进入现行规则集 -/

/-- 两项候选解释回答同一法律命题：“违反第一百二十四条第二款时，是否存在可适用的
责任渠道”。`externalFill = false` 表示依文本严格观察，本法行政责任与外部、治安、
刑事责任渠道均不成立；`externalFill = true` 表示本法行政责任或外部、治安、刑事
责任渠道至少一项成立。两项候选的适用域均限定为禁止规范已经成立，均标 `unverified`，
不擅自定性。 -/
@[legal_model]
def liabilityCandidate (externalFill : Bool) : Interpretation.Candidate LiabilityCase where
  id := if externalFill then "hazardousChemicals.link.externalFill"
    else "hazardousChemicals.link.textGap"
  provisionId := "cn_06_030:124"
  methods := if externalFill then [.systematic, .purposive] else [.literal, .systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国危险化学品安全法》第一百二十四条、第一百二十条"
    scopeNote := "比较禁止规范成立后是否存在可适用责任渠道的候选判断；第九十八条、第一百条罚则已引文核对，其他单行法及配套解释原文仍待法学复核补充。" }
  status := .unverified
  applies := fun f =>
    prohibition f.hazardUnknown f.unauthorized f.activity = .established
  holds := fun f =>
    if externalFill then
      (liabilityLinkModel.expected f).thisLawAdministrative = .established ∨
        (liabilityLinkModel.expected f).externalOrCriminal = .established
    else
      (liabilityLinkModel.expected f).thisLawAdministrative = .negated ∧
        (liabilityLinkModel.expected f).externalOrCriminal = .negated

@[legal_model] def liabilityCandidates (_ : LiabilityCase) :
    List (Interpretation.Candidate LiabilityCase) :=
  [liabilityCandidate false, liabilityCandidate true]

@[legal_model] def liabilityCandidateBinding :
    LegalModel (LiabilityCase → List (Interpretation.Candidate LiabilityCase)) :=
  ⟨{ source := article124p2
     methods := [.literal, .systematic]
     supporting := [⟨article120, .relatedProvision, "第一百二十条衔接治安管理处罚与刑事责任，作为外部或刑事渠道的一部分。"⟩]
     conclusion := "禁止规范成立后，责任衔接并列两个候选：文本观察下本法行政责任与外部、治安、刑事责任渠道均不成立（文本缺口），或至少一项渠道成立（外部填补）；两者均未核验，不进入现行规则集。"
     scopeNote := "仅并列责任渠道是否存在的候选，不确认任一候选为现行规则或已认定缺陷；其他单行法及配套解释仍待法学复核。"
     externalFacts := ["是否落入第九十八条、第一百条罚则范围，是否另有其他法律依据，以及是否构成治安违法或犯罪。"] },
   liabilityCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。两种责任衔接候选均未核验；在禁止规范
成立而各责任渠道均否定时，一候选断言文本缺口、另一候选认为应存在责任渠道，
二者就同一命题分歧。本定理不将任一方作为现行规则或已确认缺陷。 -/
theorem liability_candidates_unverified_and_disagree :
    (liabilityCandidateBinding.expected
      ({ hazardUnknown := .established, unauthorized := .established,
         activity := { production := true, storage := false, use := false,
                       operation := false, transport := false,
                       otherListedLikeActivity := .negated },
         article98Scope := .negated, article100Scope := .negated,
         publicSecurityScope := .negated, crimeScope := .negated,
         otherLawAvailable := .negated } : LiabilityCase)).map (·.status) =
        [.unverified, .unverified] ∧
    (liabilityCandidateBinding.expected
      ({ hazardUnknown := .established, unauthorized := .established,
         activity := { production := true, storage := false, use := false,
                       operation := false, transport := false,
                       otherListedLikeActivity := .negated },
         article98Scope := .negated, article100Scope := .negated,
         publicSecurityScope := .negated, crimeScope := .negated,
         otherLawAvailable := .negated } : LiabilityCase)).all
        (fun c => !c.isCurrent) = true ∧
    (liabilityLinkModel.expected
      ({ hazardUnknown := .established, unauthorized := .established,
         activity := { production := true, storage := false, use := false,
                       operation := false, transport := false,
                       otherListedLikeActivity := .negated },
         article98Scope := .negated, article100Scope := .negated,
         publicSecurityScope := .negated, crimeScope := .negated,
         otherLawAvailable := .negated } : LiabilityCase)).prohibition = .established ∧
    Interpretation.DisagreeOn (liabilityCandidate false).applies
      (liabilityCandidate false).holds (liabilityCandidate true).holds := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [liabilityCandidateBinding, liabilityCandidates, liabilityCandidate]
  · simp [liabilityCandidateBinding, liabilityCandidates, liabilityCandidate,
      Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]
  · decide
  · refine ⟨({ hazardUnknown := .established, unauthorized := .established,
               activity := { production := true, storage := false, use := false,
                             operation := false, transport := false,
                             otherListedLikeActivity := .negated },
               article98Scope := .negated, article100Scope := .negated,
               publicSecurityScope := .negated, crimeScope := .negated,
               otherLawAvailable := .negated } : LiabilityCase),
      ?_, Or.inl ⟨?_, ?_⟩⟩
    · decide
    · decide
    · decide

end CnLaw.Semantics.HazardousChemicals
