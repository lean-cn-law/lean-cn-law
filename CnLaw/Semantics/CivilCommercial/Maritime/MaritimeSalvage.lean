import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage — 海难救助

来源：`corpus/maritime_law.md` 第九章「海难救助」（第一百八十条至第二百零一条，共 22 条），
2025-10-28 修订本，2026-05-01 施行。本模块覆盖第九章全部 22 条。

## 一、无效果无报酬与特别补偿的相反结构

1. **适用范围（第一百八十条）**：对海上或者与海相通的可航水域内遇险的船舶或者其他财产的救助；
   与船舶以外的非用于军事或者政府公务的船艇之间的救助关系同样适用。除第一百八十五、一百八十六、
   一百八十七条外，本章为补充性规定（`chapterRuleEffective`）。
2. **用语（第一百八十一条）**：财产指非永久地和非有意地依附于岸线的财产，包括有风险的运费；
   救助款项包括救助报酬、酬金与补偿三类（`salvagePaymentKinds`）。
3. **排除（第一百八十二条）**：已就位的海底矿物资源勘探、开发、生产用固定式、浮动式平台和
   移动式近海钻井装置（`installationExcluded`）。
4. **无效果无报酬（第一百八十八条）**：取得效果的，有权获得救助报酬；未取得效果的，除第一百九十一
   条或者其他法律另有规定外，无权获得救助款项。本模块以 `effectAchieved` 把「有效果」落在
   「获救价值大于零」上：全部获救与部分获救只要产生正的获救价值即属有效果（`partial_effect_is_effect`），
   获救价值为零则无效果（`no_effect_when_no_value`）。
5. **特别补偿（第一百九十一条）**：对构成生态环境损害危险的船舶或者船上货物进行的救助，
   救助报酬少于特别补偿的，救助方有权从船舶所有人处获得相当于救助费用的特别补偿；
   取得防止或者减少生态环境损害效果的，可以另行增加，增加的数额可以达到救助费用的百分之三十；
   法院或者仲裁机构可以判决或者裁决进一步增加，但增加部分在任何情况下不得超过救助费用的百分之一百。
   模型按「基础 100%、有环境效果 130%、裁量上限 200%」三档刻画（`specialCompPercent`），
   即以 200% 为总上限的读法；另一读法（在 130% 之上再加 100%，合计 230%）以
   `cap_readings_differ` 登记为解释争议。
6. **差额支付（第一百九十一条第四款）**：全部特别补偿只有在超过救助报酬时方可支付，
   支付金额为特别补偿超过救助报酬的差额（`specialCompPayment`、`total_payment_equals_max_with_effect`）。

## 二、报酬的确定、上限与分配

1. **确定因素（第一百八十九条第一款）**：十项因素（`salvageFactors` 长度 10），均为裁量性外部输入。
2. **报酬上限（第一百八十九条第二款）**：救助报酬不得超过船舶和其他财产的获救价值
   ——`rewardCap reward salvedValue = min reward salvedValue`，`reward_cap_le_salved_value` 证成。
   获救价值按第一百九十条扣除税费与卸载、保管、估价、出卖费用后计算，并排除船员私人物品与
   旅客自带行李（`salvedValue`、`includedInSalvedValue`）。
3. **按获救价值比例承担（第一百九十二条）**：`apportionByValue` 复用 `proRataNumerator`，
   `apportion_by_value_conserves` 证明各所有人承担的分子之和守恒。
4. **同一救助作业的多个救助方（第一百九十三条）**：协商确定；协商不成向法院起诉或者申请仲裁。

## 三、救助款项的取得资格与丧失

1. **人命救助（第一百九十四条）**：对获救人员不得请求酬金，但有权从救助船舶或者其他财产、
   防止或者减少生态环境损害的救助方获得的救助款项中获得合理份额（`lifeSalvageFromRescuedPersons = 0`）。
2. **无报酬事由（第一百九十五条）**：正常履行拖航或者其他服务合同义务的救助（特殊劳务除外）；
   不顾遇险船舶的船长、船舶所有人或者其他财产所有人明确、合理的拒绝仍进行救助的（`salvageEligibleByServiceBasis`、`salvageEligibleAgainstRefusal`）。
3. **过失与不诚实（第一百九十六条）**：有该条事由的，应当取消或者减少向救助方支付的救助款项
   （`salvagePaymentAfterSalvorMisconduct`）。模型把「事由」（过失、欺诈或者其他不诚实行为）
   与「外部处理决定」（取消或者合法减额）分开：无该事由的不减；有该事由的，外部决定取消的归零，
   减额须为正且不超过原款，零减额或超额减额均返回 `none`；本条不规定固定减额。
   依第一百八十条第三款，本条不属于第一百八十五至第一百八十七条的强制例外，仅在救助合同没有约定
   或者没有不同约定时适用。

## 四、担保、先行支付与拍卖

1. **担保（第一百九十七条）**：救助方要求提供满意担保；船东尽力使货主提供担保；
   未提供满意担保且未经救助方同意的，不得将获救财产从最初到达的港口或者地点移走
   （`removalAllowed`、`ownerBestEffortsForCargoSecurity`）。
2. **先行支付（第一百九十八条）**：法院或者仲裁机构可以裁定或者裁决先行支付适当金额，
   担保金额相应扣减（`remainingSecurity`）。
3. **强制拍卖（第一百九十九条）**：获救满九十日，被救助方不支付也不提供满意担保的，可以申请强制拍卖；
   无法保管、不易保管或者保管费用可能超过其价值的可以申请提前拍卖（`auctionEligible`、`earlyAuctionEligible`）；
   拍卖价款扣除保管和拍卖费用后支付救助款项，剩余退还，满一年无人认领归国家所有，不足部分可追偿
   （`proceedsAfterCosts`、`auctionShortfall`、`escheatsToState`）。
4. **同一船舶所有人的船舶之间（第二百条）**与**国家有关主管机关从事或者控制的救助作业（第二百零一条）**：
   适用本章。

## 五、发现的解释空白（登记为 `interpretiveGap`，不作立法缺陷）

1. **第一百九十一条「增加部分不得超过救助费用的百分之一百」的基数**：是「全部增加（相对 100% 基础）
   合计不超过 100%」，即总上限 200%；还是在环境效果增加的 30% 之上「进一步增加」不超过 100%，
   即总上限 230%。`specialCompensation` 采用 200% 读法，`cap_readings_differ` 证明两读法数值不同。
2. **第一百九十二条按比例承担的取整**：获救价值之和不整除救助报酬时，各所有人按整数分分摊
   出现尾差（`apportion_rounding_shortfall`），条文未定取整口径。
3. **第一百九十九条「获救满九十日」的起算点**：自救助作业结束起算抑或自财产到达或者交付起算，
   条文未明；`auction_start_date_readings_differ` 证明不同起算点在同一事实日给出不同结论。
4. **第一百九十五条第（一）项「不属于履行上述义务的特殊劳务」的边界**：同一劳务在不同合同中
   是否构成特殊劳务属解释问题（`special_service_classification_changes_eligibility`）。
5. **第一百九十四条「合理的份额」**：无计算公式，份额取决于救助款项总额与裁量（`lifeSalvageShare` 采用不超过救助款项池的份额模型）。

## 六、建模口径

1. 金额以自然数记录，不指定单位；比例为整数百分比，除法为 `Nat` 整除并按条文保留基础与上限档。
   第一百九十六条的救助款项以 `Option Nat` 承载：有事由时，零减额或超额减额返回 `none`，其余情形返回 `some`。
2. 「有效果」「危险」「生态环境损害危险」「显失公平」「明显过高或者过低」「合理」等事实与价值判断
   属外部事实，以布尔项或者外部输入记录。
3. 第 189 条第二款的报酬上限只约束「救助报酬」，不约束第 191 条的「特别补偿」；后者以获救价值
   之外的救助费用为基数，两条并行不互相吞并。
4. 第 199 条的一年按 365 日作期间近似，仅用于期内与期后的二值判断。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、条文覆盖与章数核算 -/

/-- 第九章的条文数：第二十二条（第一百八十至二百零一条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 22

/-- 第九章共二十二条。 -/
theorem chapter_article_count : chapterArticleCount = 22 := rfl

/-- 条号是否落在本模块覆盖的第一百八十至二百零一条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (180 ≤ n ∧ n ≤ 201)

/-- 边界：第一百八十条在覆盖内。 -/
theorem article_180_covered : coveredArticle 180 = true := by decide

/-- 边界：第二百零一条在覆盖内。 -/
theorem article_201_covered : coveredArticle 201 = true := by decide

/-- 边界：第一百七十九条不在覆盖内。 -/
theorem article_179_excluded : coveredArticle 179 = false := by decide

/-- 边界：第二百零二条不在覆盖内。 -/
theorem article_202_excluded : coveredArticle 202 = false := by decide

/-! ## 二、第一百八十条：适用范围与补充性 -/

/-- 第一百八十条第一款的适用范围：在海上或者与海相通的可航水域内，对遇险的船舶或者其他财产进行救助。 -/
@[legal_model]
def salvageScopeOk (inCoveredWaters vesselOrProperty : Bool) : Bool :=
  inCoveredWaters && vesselOrProperty

/-- 两个要件齐备时适用本章。 -/
theorem salvage_scope_all_elements : salvageScopeOk true true = true := rfl

/-- 不在海上或者与海相通的可航水域内的，不适用本章。 -/
theorem salvage_scope_outside_waters : salvageScopeOk false true = false := rfl

/-- 不是对遇险船舶或者其他财产的救助，不适用本章。 -/
theorem salvage_scope_not_vessel_or_property : salvageScopeOk true false = false := rfl

/-- 第一百八十条第二款：船舶以外的船艇，仅非用于军事或者政府公务的，才适用本章。 -/
@[legal_model]
def nonMilitaryCraftSalvageCovered (militaryOrGovernmentCraft : Bool) : Bool :=
  !militaryOrGovernmentCraft

/-- 用于军事或者政府公务的船艇被排除。 -/
theorem military_or_government_craft_excluded :
    nonMilitaryCraftSalvageCovered true = false := rfl

/-- 非军事、非政府公务的船艇适用本章。 -/
theorem civilian_craft_salvage_covered :
    nonMilitaryCraftSalvageCovered false = true := rfl

/-- 第一百八十条第三款的强制条款：第一百八十五条（撤销或者变更救助合同）、
第一百八十六条（救助方义务中的生态环境损害部分）、第一百八十七条（被救助方义务中的生态环境损害部分）。 -/
@[legal_model]
def mandatoryArticle (n : Nat) : Bool := decide (n = 185 ∨ n = 186 ∨ n = 187)

/-- 第一百八十五条不属于「仅在合同没有约定或者没有不同约定时适用」的例外。 -/
theorem article_185_mandatory : mandatoryArticle 185 = true := by decide

/-- 第一百八十六条不属于补充性规定。 -/
theorem article_186_mandatory : mandatoryArticle 186 = true := by decide

/-- 第一百八十七条不属于补充性规定。 -/
theorem article_187_mandatory : mandatoryArticle 187 = true := by decide

/-- 第一百八十八条在规定之外，属补充性规定。 -/
theorem article_188_default_only : mandatoryArticle 188 = false := by decide

/-- 某一条在合同另有不同约定时是否仍有效：强制条款恒有效，其余以合同无不同约定为条件。 -/
@[legal_model]
def chapterRuleEffective (article : Nat) (contractDifferent : Bool) : Bool :=
  mandatoryArticle article || !contractDifferent

/-- 强制条款不因合同另有不同约定而失效。 -/
theorem mandatory_rule_overrides_contract (n : Nat) (h : mandatoryArticle n = true) :
    chapterRuleEffective n true = true := by
  simp [chapterRuleEffective, h]

/-- 非强制条款在合同另有不同约定时被排除。 -/
theorem default_rule_displaced_by_contract :
    chapterRuleEffective 188 true = false := by decide

/-- 非强制条款在合同没有不同约定时适用。 -/
theorem default_rule_applies_without_different_agreement :
    chapterRuleEffective 188 false = true := by decide

/-! ## 三、第一百八十一条：用语含义 -/

/-- 第一百八十一条第（一）项：财产指非永久地和非有意地依附于岸线的任何财产。 -/
@[legal_model]
def isSalvageProperty (permanentlyAttached intentionallyAttached : Bool) : Bool :=
  !permanentlyAttached && !intentionallyAttached

/-- 永久依附于岸线的财产不是本章的财产。 -/
theorem permanently_attached_not_salvage_property :
    isSalvageProperty true false = false := rfl

/-- 有意依附于岸线的财产不是本章的财产。 -/
theorem intentionally_attached_not_salvage_property :
    isSalvageProperty false true = false := rfl

/-- 非永久且非有意依附于岸线的财产落入本章的财产。 -/
theorem unattached_property_is_salvage_property :
    isSalvageProperty false false = true := rfl

/-- 第一百八十一条第（一）项后段：有风险的运费属于财产。 -/
@[legal_model]
def freightAtRiskIncluded : Bool := true

/-- 有风险的运费计入财产。 -/
theorem freight_at_risk_included : freightAtRiskIncluded = true := rfl

/-- 第一百八十一条第（二）项：救助款项的三种形态——救助报酬、酬金、补偿。 -/
@[legal_auxiliary "第一百八十一条第（二）项救助款项三种形态的枚举，本身不作出法律判断"]
inductive SalvagePaymentKind where
  /-- 救助报酬。 -/
  | reward
  /-- 酬金。 -/
  | remuneration
  /-- 补偿。 -/
  | compensation
  deriving DecidableEq, Repr

/-- 救助款项的三种形态清单。 -/
@[legal_model]
def salvagePaymentKinds : List SalvagePaymentKind :=
  [.reward, .remuneration, .compensation]

/-- 救助款项恰为三类。 -/
theorem salvage_payment_kinds_count : salvagePaymentKinds.length = 3 := rfl

/-- 救助报酬是救助款项之一。 -/
theorem reward_is_salvage_payment : SalvagePaymentKind.reward ∈ salvagePaymentKinds := by
  simp [salvagePaymentKinds]

/-! ## 四、第一百八十二条：平台的排除 -/

/-- 第一百八十二条排除的三类装置。 -/
@[legal_auxiliary "第一百八十二条排除的三类海上装置枚举，本身不作出法律判断"]
inductive ExcludedInstallation where
  /-- 固定式平台。 -/
  | fixedPlatform
  /-- 浮动式平台。 -/
  | floatingPlatform
  /-- 移动式近海钻井装置。 -/
  | mobileDrillingUnit
  deriving DecidableEq, Repr

/-- 排除的三类装置清单。 -/
@[legal_model]
def excludedInstallations : List ExcludedInstallation :=
  [.fixedPlatform, .floatingPlatform, .mobileDrillingUnit]

/-- 排除清单恰为三类。 -/
theorem excluded_installations_count : excludedInstallations.length = 3 := rfl

/-- 第一百八十二条：已经就位、从事海底矿物资源勘探、开发或者生产的装置被排除。 -/
@[legal_model]
def installationExcluded (inPlace mineralOperation : Bool) : Bool :=
  inPlace && mineralOperation

/-- 已就位从事海底矿物资源作业的装置被排除。 -/
theorem in_place_mineral_installation_excluded :
    installationExcluded true true = true := rfl

/-- 未就位的装置不因从事海底矿物资源作业而被排除。 -/
theorem off_station_installation_not_excluded :
    installationExcluded false true = false := rfl

/-- 非海底矿物资源作业的平台不被排除。 -/
theorem non_mineral_installation_not_excluded :
    installationExcluded true false = false := rfl

/-! ## 五、第一百八十三条：船长的人命救助义务 -/

/-- 第一百八十三条：船长在不严重危及本船和船上人员安全的情况下，有义务尽力救助海上人命。 -/
@[legal_model]
def masterLifeSalvageDuty (seriouslyEndangers : Bool) : Bool :=
  !seriouslyEndangers

/-- 不严重危及本船和船上人员安全时，船长有救助义务。 -/
theorem master_life_salvage_duty_when_safe :
    masterLifeSalvageDuty false = true := rfl

/-- 严重危及本船和船上人员安全时，不产生该义务。 -/
theorem master_no_life_salvage_duty_when_seriously_endangered :
    masterLifeSalvageDuty true = false := rfl

/-! ## 六、第一百八十四条：救助合同的成立与订立权限 -/

/-- 第一百八十四条第一款：救助方与被救助方就海难救助达成协议，救助合同成立。 -/
@[legal_model]
def salvageContractFormed (agreement : Bool) : Bool := agreement

/-- 达成协议时救助合同成立。 -/
theorem agreement_forms_salvage_contract : salvageContractFormed true = true := rfl

/-- 未达成协议时不成立救助合同。 -/
theorem no_agreement_no_salvage_contract : salvageContractFormed false = false := rfl

/-- 第一百八十四条第二款：遇险船舶的船长有权代表船舶所有人订立救助合同。 -/
@[legal_model]
def masterBindsShipowner (isMaster : Bool) : Bool := isMaster

/-- 遇险船舶的船长有权代表船舶所有人订立救助合同。 -/
theorem master_binds_shipowner : masterBindsShipowner true = true := rfl

/-- 其他人无权代表船舶所有人订立救助合同。 -/
theorem non_master_does_not_bind_shipowner : masterBindsShipowner false = false := rfl

/-- 第一百八十四条第二款第二句：遇险船舶的船长或者船舶所有人有权代表船上财产所有人订立救助合同。 -/
@[legal_model]
def masterOrShipownerBindsCargoOwners (isMasterOrShipowner : Bool) : Bool :=
  isMasterOrShipowner

/-- 船长有权代表船上财产所有人订立救助合同。 -/
theorem master_binds_cargo_owners : masterOrShipownerBindsCargoOwners true = true := rfl

/-- 船舶所有人同样有权代表船上财产所有人订立救助合同。 -/
theorem shipowner_binds_cargo_owners : masterOrShipownerBindsCargoOwners true = true := rfl

/-- 既非船长也非船舶所有人的，无代表船上财产所有人订立合同的权限。 -/
theorem other_person_does_not_bind_cargo_owners :
    masterOrShipownerBindsCargoOwners false = false := rfl

/-! ## 七、第一百八十五条：救助合同的撤销与变更 -/

/-- 第一百八十五条两类可撤销、变更事由：受胁迫或者危险影响且显失公平；根据合同支付的
救助款项明显过高或者过低于实际提供的救助服务。 -/
@[legal_model]
def salvageContractVoidable (duressAndManifestUnfair paymentClearlyExcessiveOrTooLow : Bool) : Bool :=
  duressAndManifestUnfair || paymentClearlyExcessiveOrTooLow

/-- 受胁迫或者危险影响且条款显失公平的，可以撤销或者变更。 -/
theorem unfair_contract_under_distress_voidable :
    salvageContractVoidable true false = true := rfl

/-- 救助款项明显过高或者过低的，可以撤销或者变更。 -/
theorem clearly_excessive_or_low_payment_voidable :
    salvageContractVoidable false true = true := rfl

/-- 两类事由均不存在的，不得撤销或者变更。 -/
theorem ordinary_salvage_contract_not_voidable :
    salvageContractVoidable false false = false := rfl

/-! ## 八、第一百八十六条：救助方的义务 -/

/-- 第一百八十六条救助方的四项义务。 -/
@[legal_auxiliary "第一百八十六条救助方四项义务的枚举，本身不作出法律判断"]
inductive SalvorDuty where
  /-- 以应有的谨慎进行救助。 -/
  | dueCare
  /-- 以应有的谨慎防止或者减少生态环境损害。 -/
  | preventEnvironmentalDamage
  /-- 在合理需要的情况下寻求其他救助方援助。 -/
  | seekOtherSalvors
  /-- 接受被救助方要求其他救助方参与救助作业的合理要求。 -/
  | acceptReasonableRequest
  deriving DecidableEq, Repr

/-- 救助方四项义务清单。 -/
@[legal_model]
def salvorDuties : List SalvorDuty :=
  [.dueCare, .preventEnvironmentalDamage, .seekOtherSalvors, .acceptReasonableRequest]

/-- 救助方义务恰为四项。 -/
theorem salvor_duties_count : salvorDuties.length = 4 := rfl

/-- 四项义务作为合取要件。 -/
@[legal_model]
def salvorDutiesOk (dueCare preventEnv seekOthers acceptRequest : Bool) : Bool :=
  dueCare && preventEnv && seekOthers && acceptRequest

/-- 四项齐备时满足救助方义务。 -/
theorem salvor_duties_all_required : salvorDutiesOk true true true true = true := rfl

/-- 欠缺应有的谨慎即不满足义务。 -/
theorem salvor_duties_missing_care : salvorDutiesOk false true true true = false := rfl

/-- 第一百八十六条第（四）项但书：要求不合理的，原救助方的救助报酬金额不受影响。 -/
@[legal_model]
def unreasonableRequestLeavesRewardIntact (requestReasonable : Bool) : Bool :=
  !requestReasonable

/-- 要求不合理时，原救助方的救助报酬不受影响。 -/
theorem unreasonable_request_reward_intact :
    unreasonableRequestLeavesRewardIntact false = true := rfl

/-- 要求合理时，不受影响规则不适用。 -/
theorem reasonable_request_not_within_proviso :
    unreasonableRequestLeavesRewardIntact true = false := rfl

/-! ## 九、第一百八十七条：被救助方的义务 -/

/-- 第一百八十七条被救助方的三项义务。 -/
@[legal_auxiliary "第一百八十七条被救助方三项义务的枚举，本身不作出法律判断"]
inductive SalveeDuty where
  /-- 与救助方通力合作。 -/
  | cooperate
  /-- 以应有的谨慎防止或者减少生态环境损害。 -/
  | preventEnvironmentalDamage
  /-- 获救财产被送至安全地点时，及时接受救助方提出的合理移交要求。 -/
  | acceptReasonableDelivery
  deriving DecidableEq, Repr

/-- 被救助方三项义务清单。 -/
@[legal_model]
def salveeDuties : List SalveeDuty :=
  [.cooperate, .preventEnvironmentalDamage, .acceptReasonableDelivery]

/-- 被救助方义务恰为三项。 -/
theorem salvee_duties_count : salveeDuties.length = 3 := rfl

/-- 三项义务作为合取要件。 -/
@[legal_model]
def salveeDutiesOk (cooperate preventEnv acceptDelivery : Bool) : Bool :=
  cooperate && preventEnv && acceptDelivery

/-- 三项齐备时满足被救助方义务。 -/
theorem salvee_duties_all_required : salveeDutiesOk true true true = true := rfl

/-- 不通力合作即不满足义务。 -/
theorem salvee_duties_missing_cooperation : salveeDutiesOk false true true = false := rfl

/-! ## 十、第一百八十八条：无效果无报酬 -/

/-- 第一百八十八条的「取得效果」：以获救价值大于零为判据。

获救价值为正，无论全部获救还是部分获救，均属取得效果；获救价值为零则未取得效果。
这是本模块对「效果」的最小判据，具体获救价值的估算由第一百九十条处理。 -/
@[legal_model]
def effectAchieved (salvedValue : Nat) : Bool := decide (0 < salvedValue)

/-- 「取得效果」等价于获救价值大于零。 -/
theorem effect_achieved_iff_positive_value (v : Nat) :
    effectAchieved v = true ↔ 0 < v := by
  unfold effectAchieved
  rw [decide_eq_true_iff]

/-- 获救价值为零时未取得效果。 -/
theorem no_effect_when_no_value : effectAchieved 0 = false := rfl

/-- 部分获救（获救价值为正）同样属取得效果。 -/
theorem partial_effect_is_effect : effectAchieved 1 = true := rfl

/-- 第一百八十八条前段：取得效果的，有权获得救助报酬。 -/
@[legal_model]
def rewardEntitlement (effect : Bool) : Bool := effect

/-- 取得效果的救助方有权获得救助报酬。 -/
theorem effective_salvage_entitled : rewardEntitlement (effectAchieved 100) = true := rfl

/-- 未取得效果的救助方无权获得救助报酬。 -/
theorem ineffective_salvage_not_entitled : rewardEntitlement (effectAchieved 0) = false := rfl

/-- 第一百八十八条后段：未取得效果的，除第一百九十一条或者其他法律另有规定外，无权获得救助款项。 -/
@[legal_model]
def salvagePaymentEntitlement (effect exception : Bool) : Bool :=
  effect || exception

/-- 未取得效果但属第一百九十一条或者其他法律另有规定的，仍有权获得救助款项。 -/
theorem no_effect_with_exception_still_entitled :
    salvagePaymentEntitlement false true = true := rfl

/-- 未取得效果也不属例外的，无权获得救助款项。 -/
theorem no_effect_without_exception_no_payment :
    salvagePaymentEntitlement false false = false := rfl

/-! ## 十一、第一百八十九条：确定救助报酬的因素与上限 -/

/-- 第一百八十九条第一款的十项因素。 -/
@[legal_auxiliary "第一百八十九条第一款十项因素的枚举，本身不作出法律判断"]
inductive SalvageFactor where
  /-- 船舶和其他财产的获救价值。 -/
  | salvedValue
  /-- 救助方在防止或者减少生态环境损害方面的技能和努力。 -/
  | environmentalSkill
  /-- 救助方的救助成效。 -/
  | salvageAchievement
  /-- 危险的性质和程度。 -/
  | dangerNature
  /-- 救助方在救助船舶、其他财产和人命方面的技能和努力。 -/
  | skillEffort
  /-- 救助方所用的时间、支出的费用和遭受的损失。 -/
  | timeCostLoss
  /-- 救助方或者救助设备可能面临的责任风险和其他风险。 -/
  | liabilityRisk
  /-- 救助方提供救助服务的及时性。 -/
  | timeliness
  /-- 用于救助作业的船舶和其他设备的可用性和使用情况。 -/
  | equipmentAvailability
  /-- 救助设备的备用状况、效能和设备的价值。 -/
  | equipmentStandby
  deriving DecidableEq, Repr

/-- 十项法定因素清单。 -/
@[legal_model]
def salvageFactors : List SalvageFactor :=
  [.salvedValue, .environmentalSkill, .salvageAchievement, .dangerNature, .skillEffort,
   .timeCostLoss, .liabilityRisk, .timeliness, .equipmentAvailability, .equipmentStandby]

/-- 确定救助报酬的因素恰为十项。 -/
theorem salvage_factors_count : salvageFactors.length = 10 := rfl

/-- 获救价值是十项因素之一。 -/
theorem salved_value_is_salvage_factor :
    SalvageFactor.salvedValue ∈ salvageFactors := by
  simp [salvageFactors]

/-- 第一百八十九条第二款：救助报酬不得超过船舶和其他财产的获救价值。 -/
@[legal_model]
def rewardCap (reward salvedValue : Nat) : Nat := min reward salvedValue

/-- **报酬上限的核心结论**：任何救助报酬经上限约束后都不超过获救价值。 -/
theorem reward_cap_le_salved_value (reward v : Nat) : rewardCap reward v ≤ v :=
  Nat.min_le_right _ _

/-- 未超过获救价值的报酬维持原额。 -/
theorem reward_within_cap_unchanged (reward v : Nat) (h : reward ≤ v) :
    rewardCap reward v = reward :=
  Nat.min_eq_left h

/-- 超过获救价值的报酬被削减到获救价值。 -/
theorem reward_above_cap_reduced_to_salved_value (reward v : Nat) (h : v ≤ reward) :
    rewardCap reward v = v :=
  Nat.min_eq_right h

/-- 获救价值为零时，报酬上限为零。 -/
theorem zero_salved_value_zero_reward (reward : Nat) : rewardCap reward 0 = 0 := by
  simp [rewardCap]

/-- 上限约束不抬高原本低于获救价值的报酬。 -/
theorem reward_cap_never_exceeds_claim (reward v : Nat) : rewardCap reward v ≤ reward :=
  Nat.min_le_left _ _

/-! ## 十二、第一百九十条：获救价值的计算与排除 -/

/-- 第一百九十条第一款：获救价值为获救后的估计价值或者实际出卖收入，扣除有关税款和海关、
检疫、检验费用以及卸载、保管、估价、出卖产生的费用。 -/
@[legal_model]
def salvedValue (gross deductions : Nat) : Nat := gross - deductions

/-- 有关税款、检验检疫费用与卸载、保管、估价、出卖费用归一为扣除总额。 -/
@[legal_model]
def totalDeductions (taxes inspectionQuarantineFee unloadingStorageValuationSale : Nat) : Nat :=
  taxes + inspectionQuarantineFee + unloadingStorageValuationSale

/-- 获救价值按扣除总额计算。 -/
theorem salved_value_is_net_of_deductions (gross taxes inspectionQuarantineFee
    unloadingStorageValuationSale : Nat) :
    salvedValue gross (totalDeductions taxes inspectionQuarantineFee
      unloadingStorageValuationSale) =
      gross - (taxes + inspectionQuarantineFee + unloadingStorageValuationSale) := rfl

/-- 获救价值不超过获救后的估计价值或者实际出卖收入。 -/
theorem salved_value_le_gross (gross deductions : Nat) : salvedValue gross deductions ≤ gross :=
  Nat.sub_le _ _

/-- 扣除越多，获救价值越低。 -/
theorem more_deductions_less_salved_value (gross d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    salvedValue gross d₂ ≤ salvedValue gross d₁ := by
  unfold salvedValue
  omega

/-- 第一百九十条第二款：获救的船员私人物品和旅客自带行李不计入获救价值。 -/
@[legal_model]
def includedInSalvedValue (crewPersonalItems passengerAccompaniedBaggage : Bool) : Bool :=
  !crewPersonalItems && !passengerAccompaniedBaggage

/-- 船员私人物品不列入获救价值。 -/
theorem crew_personal_items_excluded :
    includedInSalvedValue true false = false := rfl

/-- 旅客自带行李不列入获救价值。 -/
theorem passenger_accompanied_baggage_excluded :
    includedInSalvedValue false true = false := rfl

/-- 既非船员私人物品也非旅客自带行李的，列入获救价值。 -/
theorem ordinary_salved_property_included :
    includedInSalvedValue false false = true := rfl

/-! ## 十三、第一百九十一条：特别补偿 -/

/-- 第一百九十一条特别补偿的三档比例：基础 100%、有防止或者减少生态环境损害效果 130%、
法院或者仲裁机构裁量的上限 200%。 -/
@[legal_auxiliary "第一百九十一条特别补偿三档比例的枚举，本身不作出法律判断"]
inductive SpecialCompTier where
  /-- 基础档：相当于救助费用（100%）。 -/
  | base
  /-- 取得防止或者减少生态环境损害效果：可以达到救助费用的 130%。 -/
  | environmentEffect
  /-- 法院或者仲裁机构裁量：增加部分不超过救助费用的 100%，合计上限 200%。 -/
  | courtMaximum
  deriving DecidableEq, Repr

/-- 各档比例的百分数。 -/
@[legal_model]
def specialCompPercent : SpecialCompTier → Nat
  | .base => 100
  | .environmentEffect => 130
  | .courtMaximum => 200

/-- 基础档为 100%。 -/
theorem base_percent : specialCompPercent .base = 100 := rfl

/-- 环境效果档为 130%。 -/
theorem environment_effect_percent : specialCompPercent .environmentEffect = 130 := rfl

/-- 裁量上限档为 200%（基础 100% + 增加 100%）。 -/
theorem court_maximum_percent : specialCompPercent .courtMaximum = 200 := rfl

/-- 第一百九十一条的特别补偿：救助费用 × 档位比例 ÷ 100。 -/
@[legal_model]
def specialCompensation (expense : Nat) (tier : SpecialCompTier) : Nat :=
  expense * specialCompPercent tier / 100

/-- 基础档特别补偿相当于救助费用。 -/
theorem base_special_comp_equals_expense (expense : Nat) :
    specialCompensation expense .base = expense := by
  unfold specialCompensation specialCompPercent
  exact Nat.mul_div_cancel expense (n := 100) (by decide)

/-- 有环境效果档为救助费用的 130%。 -/
theorem environment_effect_special_comp (expense : Nat) :
    specialCompensation expense .environmentEffect = expense * 130 / 100 := rfl

/-- 裁量上限档为救助费用的 200%，即费用的两倍。 -/
theorem court_maximum_is_twice_expense (expense : Nat) :
    specialCompensation expense .courtMaximum = 2 * expense := by
  unfold specialCompensation specialCompPercent
  have h : expense * 200 = (2 * expense) * 100 := by ac_rfl
  rw [h]
  exact Nat.mul_div_cancel (2 * expense) (n := 100) (by decide)

/-- 环境效果档不超过裁量上限档。 -/
theorem environment_effect_within_court_maximum (expense : Nat) :
    specialCompensation expense .environmentEffect ≤ specialCompensation expense .courtMaximum := by
  unfold specialCompensation specialCompPercent
  exact Nat.div_le_div_right (Nat.mul_le_mul_left expense (by decide))

/-- 基础档不超过环境效果档。 -/
theorem base_within_environment_effect (expense : Nat) :
    specialCompensation expense .base ≤ specialCompensation expense .environmentEffect := by
  unfold specialCompensation specialCompPercent
  exact Nat.div_le_div_right (Nat.mul_le_mul_left expense (by decide))

/-- 数值算例：救助费用 1000 时，基础档 1000、环境效果档 1300、裁量上限档 2000。 -/
theorem special_comp_tier_example :
    specialCompensation 1000 .base = 1000 ∧
      specialCompensation 1000 .environmentEffect = 1300 ∧
      specialCompensation 1000 .courtMaximum = 2000 := by decide

/-- 第一百九十一条第一款：救助报酬少于特别补偿时，特别补偿超过救助报酬的部分方可支付。 -/
@[legal_model]
def specialCompPayment (reward special : Nat) : Nat :=
  if reward < special then special - reward else 0

/-- 救助报酬不低于特别补偿时，不支付特别补偿。 -/
theorem special_comp_only_when_exceeds_reward (reward special : Nat) (h : special ≤ reward) :
    specialCompPayment reward special = 0 := by
  unfold specialCompPayment
  rw [if_neg (Nat.not_lt.mpr h)]

/-- 特别补偿超过救助报酬时，支付金额为两者的差额。 -/
theorem special_comp_payment_is_difference (reward special : Nat) (h : reward < special) :
    specialCompPayment reward special = special - reward := by
  unfold specialCompPayment
  rw [if_pos h]

/-- 特别补偿的支付额不超过特别补偿本身。 -/
theorem special_comp_payment_le_special (reward special : Nat) :
    specialCompPayment reward special ≤ special := by
  unfold specialCompPayment
  by_cases h : reward < special
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

/-- 取得效果时，救助方获得的救助款项为救助报酬与特别补偿的较大者（特别补偿补足差额）。 -/
@[legal_model]
def totalSalvagePayment (effect : Bool) (reward special : Nat) : Nat :=
  (if effect then reward else 0) + specialCompPayment (if effect then reward else 0) special

/-- 取得效果时，救助款项至少为救助报酬。 -/
theorem effective_payment_at_least_reward (reward special : Nat) :
    reward ≤ totalSalvagePayment true reward special := by
  unfold totalSalvagePayment specialCompPayment
  simp only [↓reduceIte]
  split <;> omega

/-- 取得效果时，救助款项等于救助报酬与特别补偿的较大者。 -/
theorem total_payment_equals_max_with_effect (reward special : Nat) :
    totalSalvagePayment true reward special = max reward special := by
  unfold totalSalvagePayment specialCompPayment
  simp only [↓reduceIte]
  split <;> omega

/-- 未取得效果时，除特别补偿外无救助报酬：effect 为假时第一项为 0。 -/
theorem no_effect_payment_only_special (special : Nat) :
    totalSalvagePayment false 0 special = special := by
  unfold totalSalvagePayment specialCompPayment
  simp
  intro h
  omega

/-- **无效果无报酬的反例边界**：无效果但属特别补偿情形的，仍可获得相当于救助费用的特别补偿。 -/
theorem environmental_salvage_no_effect_pays_expense (expense : Nat) :
    totalSalvagePayment false 0 (specialCompensation expense .base) = expense := by
  unfold totalSalvagePayment specialCompensation specialCompPercent specialCompPayment
  rw [Nat.mul_div_cancel expense (n := 100) (by decide)]
  simp
  intro h
  omega

/-- 第一百九十一条第二款两种读法的数值对照：总上限 200%（全部增加为 100%）与在 130% 之上
再加 100%（合计 230%）不同。 -/
@[legal_model]
def specialCompTotal (expense totalPercent : Nat) : Nat := expense * totalPercent / 100

/-- 读法一：总上限 200%。 -/
theorem reading_total_cap_200 : specialCompTotal 100 200 = 200 := by decide

/-- 读法二：在 130% 之上再加 100%，合计 230%。 -/
theorem reading_additive_cap_230 : specialCompTotal 100 230 = 230 := by decide

/-- 两种读法数值不同。 -/
theorem cap_readings_differ : specialCompTotal 100 200 ≠ specialCompTotal 100 230 := by decide

/-- 第一百九十一条第五款：因救助方过失未能防止或者减少生态环境损害的，可以全部或者部分剥夺特别补偿。 -/
@[legal_model]
def specialCompAfterFault (fault : Bool) (amount reduction : Nat) : Nat :=
  if fault then amount - reduction else amount

/-- 救助方有过失时，可以减少特别补偿。 -/
theorem salvor_fault_may_reduce_special_comp (amount reduction : Nat)
    (h : reduction ≤ amount) :
    specialCompAfterFault true amount reduction = amount - reduction := by
  unfold specialCompAfterFault
  simp

/-- 救助方有过失时，可以减少全部特别补偿。 -/
theorem salvor_fault_may_forfeit_all_special_comp (amount : Nat) :
    specialCompAfterFault true amount amount = 0 := by
  unfold specialCompAfterFault
  simp

/-- 无过失时特别补偿不受削减。 -/
theorem no_fault_special_comp_intact (amount reduction : Nat) :
    specialCompAfterFault false amount reduction = amount := rfl

/-- 第一百九十一条第六款：本条规定不影响船舶所有人对其他被救助方的追偿权。 -/
@[legal_model]
def ownerRecourseAgainstOtherSalvees (amount : Nat) : Nat := amount

/-- 船舶所有人的追偿权不因支付特别补偿而消灭。 -/
theorem owner_keeps_recourse_right (amount : Nat) :
    ownerRecourseAgainstOtherSalvees amount = amount := rfl

/-! ## 十四、第一百九十二条：救助报酬按获救价值比例承担 -/

/-- 第一百九十二条：获救船舶和其他财产的各所有人，按照各自获救价值占全部获救价值的比例承担救助报酬。 -/
@[legal_model]
def apportionByValue (reward : Nat) (values : List Weighted) : List (Nat × Nat) :=
  proRataNumerator reward values

/-- **按获救价值比例承担的守恒式**：各所有人的分子之和等于救助报酬 × 全部获救价值。 -/
theorem apportion_by_value_conserves (reward : Nat) (values : List Weighted) :
    ((apportionByValue reward values).map Prod.snd).sum = reward * totalWeight values :=
  numerator_conserve reward values

/-- 单个所有人按获救价值比例应承担的份额（整数除法）。 -/
@[legal_model]
def valueShare (reward v total : Nat) : Nat := reward * v / total

/-- 算例：报酬 100、获救价值 200 与 800（合计 1000）时，第一人承担 20。 -/
theorem value_share_200_of_1000 : valueShare 100 200 1000 = 20 := by decide

/-- 算例：报酬 100、获救价值 200 与 800（合计 1000）时，第二人承担 80。 -/
theorem value_share_800_of_1000 : valueShare 100 800 1000 = 80 := by decide

/-- 算例：两人份额合计等于报酬 100。 -/
theorem value_shares_sum_to_reward :
    valueShare 100 200 1000 + valueShare 100 800 1000 = 100 := by decide

/-- 取整空白：报酬 100，三个获救价值各为 1 时，每人 33，合计 99，不足 1。 -/
theorem apportion_rounding_shortfall :
    valueShare 100 1 3 = 33 ∧ valueShare 100 1 3 * 3 = 99 ∧ 99 < 100 := by decide

/-! ## 十五、第一百九十三条：同一救助作业的多个救助方 -/

/-- 第一百九十三条：同一救助作业的各救助方报酬协商确定；协商不成的，向法院起诉或者申请仲裁。 -/
@[legal_model]
def multiSalvorReward (agreed : Bool) (agreedAmount alternativeAmount : Nat) : Nat :=
  if agreed then agreedAmount else alternativeAmount

/-- 协商一致时按协商结果。 -/
theorem agreed_multi_salvor_reward_controls : multiSalvorReward true 30 50 = 30 := rfl

/-- 协商不成时由法院或者仲裁机构确定。 -/
theorem no_agreement_court_or_arbitration : multiSalvorReward false 30 50 = 50 := rfl

/-! ## 十六、第一百九十四条：人命救助 -/

/-- 第一百九十四条：在救助作业中救助人命的救助方，对获救人员不得请求酬金。 -/
@[legal_model]
def lifeSalvageFromRescuedPersons : Nat := 0

/-- 人命救助对获救人员不得请求酬金。 -/
theorem life_salvage_no_claim_against_rescued : lifeSalvageFromRescuedPersons = 0 := rfl

/-- 人命救助方可以从船舶、其他财产或者防止或者减少生态环境损害的救助方获得的救助款项中
获得合理的份额：份额不超过该项救助款项。 -/
@[legal_model]
def lifeSalvageShare (pool share : Nat) : Nat :=
  if share ≤ pool then share else pool

/-- 合理份额不超过可供分配的救助款项总额。 -/
theorem life_salvage_share_capped_by_pool (pool share : Nat) :
    lifeSalvageShare pool share ≤ pool := by
  unfold lifeSalvageShare
  split <;> omega

/-- 份额在救助款项总额范围内的，按份额取得。 -/
theorem life_salvage_share_within_pool (pool share : Nat) (h : share ≤ pool) :
    lifeSalvageShare pool share = share := by
  unfold lifeSalvageShare
  rw [if_pos h]

/-- 救助款项总额与合理份额均为正时，人命救助方获得正份额。 -/
theorem life_salvage_share_positive (pool share : Nat) (hp : 0 < pool) (hs : 0 < share) :
    0 < lifeSalvageShare pool share := by
  unfold lifeSalvageShare
  split <;> omega

/-! ## 十七、第一百九十五条：无权获得救助款项的救助 -/

/-- 第一百九十五条第（一）项：正常履行拖航合同或者其他服务合同的义务进行救助的，无权获得救助款项；
提供不属于履行上述义务的特殊劳务除外。 -/
@[legal_model]
def salvageEligibleByServiceBasis (normalContractDuty specialServiceOutsideDuty : Bool) : Bool :=
  !normalContractDuty || specialServiceOutsideDuty

/-- 正常履行合同义务且无特殊劳务的，无权获得救助款项。 -/
theorem normal_contract_duty_no_salvage_payment :
    salvageEligibleByServiceBasis true false = false := rfl

/-- 提供了不属于合同义务的特殊劳务的，有权获得救助款项。 -/
theorem special_service_outside_duty_eligible :
    salvageEligibleByServiceBasis true true = true := rfl

/-- 本无合同义务的救助，有权获得救助款项。 -/
theorem no_contract_duty_eligible : salvageEligibleByServiceBasis false false = true := rfl

/-- 第一百九十五条第（二）项：不顾明确、合理的拒绝仍进行救助的，无权获得救助款项。 -/
@[legal_model]
def salvageEligibleAgainstRefusal (expressReasonableRefusal : Bool) : Bool :=
  !expressReasonableRefusal

/-- 不顾明确、合理拒绝仍救助的，无权获得救助款项。 -/
theorem salvage_against_reasonable_refusal_no_payment :
    salvageEligibleAgainstRefusal true = false := rfl

/-- 没有明确、合理拒绝的，不因该项丧失救助款项请求权。 -/
theorem salvage_without_express_refusal_eligible :
    salvageEligibleAgainstRefusal false = true := rfl

/-- 解释空白：同一劳务是否属于「不属于履行上述义务的特殊劳务」的两种认定，直接决定有无救助款项请求权。 -/
theorem special_service_classification_changes_eligibility :
    salvageEligibleByServiceBasis true true ≠ salvageEligibleByServiceBasis true false := by decide

/-! ## 十八、第一百九十六条：救助方过失与不诚实 -/

/-- 第一百九十六条外部处理决定的形态：取消向救助方支付的救助款项，或者减少外部确定的数额。 -/
@[legal_auxiliary "第一百九十六条「取消或者减少」外部处理决定的载体，本身不作出法律判断"]
inductive SalvageMisconductDecision where
  /-- 取消向救助方支付的救助款项。 -/
  | cancel
  /-- 外部决定的减额；适用第一百九十六条时由支付函数核验减额为正且不超过原款。 -/
  | reduce (amount : Nat)
  deriving DecidableEq, Repr

/-- 第一百九十六条：因救助方过失致使救助作业成为必需或者更加困难的，或者救助方有欺诈或者
    其他不诚实行为的，应当取消或者减少向救助方支付的救助款项。`misconduct` 只记录该条事由
    （过失、欺诈或者其他不诚实行为）是否成立；取消还是减少、减少多少，是外部处理决定
    `decision`，由法院或者仲裁机构依法作出，本条不指定固定减额或者固定比例。
    无该事由的，不减救助款项（无论外部决定为何，返回 `some amount`）。有该事由的：
    外部决定取消的归零；外部决定减少的，减额须为正且不超过原额。零减额不能落实减少，
    超额减额会导致自然数减法截断，二者均返回 `none`。本条依第一百八十条第三款属补充性规定，
    仅在救助合同没有约定或者没有不同约定时适用（`chapterRuleEffective`）。 -/
@[legal_model]
def salvagePaymentAfterSalvorMisconduct (misconduct : Bool) (amount : Nat)
    (decision : SalvageMisconductDecision) : Option Nat :=
  if misconduct then
    match decision with
    | .cancel => some 0
    | .reduce reduction =>
        if 0 < reduction ∧ reduction ≤ amount then some (amount - reduction) else none
  else
    some amount

/-- 第一百九十六条在第一百八十条第三款下的补充性：合同有不同约定时不适用本章该条规则；
    合同没有约定或者没有不同约定时适用。 -/
theorem article_196_default_only :
    chapterRuleEffective 196 true = false ∧ chapterRuleEffective 196 false = true := by
  decide

/-- 无该条事由的，救助款项不减：外部处理决定不改变原款。 -/
theorem no_salvor_misconduct_payment_intact (amount : Nat)
    (decision : SalvageMisconductDecision) :
    salvagePaymentAfterSalvorMisconduct false amount decision = some amount := by
  unfold salvagePaymentAfterSalvorMisconduct
  simp

/-- 有该条事由且外部决定取消的，救助款项归零。 -/
theorem salvor_misconduct_cancel_zero (amount : Nat) :
    salvagePaymentAfterSalvorMisconduct true amount .cancel = some 0 := by
  unfold salvagePaymentAfterSalvorMisconduct
  simp

/-- 有该条事由时，零减额不能落实减少，对任何原额均无效。 -/
theorem salvor_misconduct_zero_reduction_rejected (amount : Nat) :
    salvagePaymentAfterSalvorMisconduct true amount (.reduce 0) = none := by
  simp [salvagePaymentAfterSalvorMisconduct]

/-- 有该条事由时，正减额不超过原额的，余款为原额扣除减额后的数额。 -/
theorem salvor_misconduct_partial_reduction (amount reduction : Nat)
    (hpos : 0 < reduction) (hle : reduction ≤ amount) :
    salvagePaymentAfterSalvorMisconduct true amount (.reduce reduction) =
      some (amount - reduction) := by
  simp [salvagePaymentAfterSalvorMisconduct, hpos, hle]

/-- 有该条事由且正减额小于原额的，余额为正。 -/
theorem salvor_misconduct_partial_reduction_leaves_balance (amount reduction : Nat)
    (hpos : 0 < reduction) (hlt : reduction < amount) :
    ∃ remaining, salvagePaymentAfterSalvorMisconduct true amount (.reduce reduction) =
        some remaining ∧ 0 < remaining := by
  exact ⟨amount - reduction,
    salvor_misconduct_partial_reduction amount reduction hpos (Nat.le_of_lt hlt),
    Nat.sub_pos_of_lt hlt⟩

/-- 减额超过原额的，属无效外部处理决定，模型返回 `none` 拒绝，而非截断为 0。 -/
theorem salvor_misconduct_excess_reduction_rejected (amount reduction : Nat)
    (h : amount < reduction) :
    salvagePaymentAfterSalvorMisconduct true amount (.reduce reduction) = none := by
  unfold salvagePaymentAfterSalvorMisconduct
  have h' : ¬ reduction ≤ amount := by omega
  simp [h']

/-- 有该条事由时，取消归零；减额为零或超过原额均拒绝，其余减额按实扣减。 -/
theorem salvor_misconduct_decision_cases (amount : Nat) :
    salvagePaymentAfterSalvorMisconduct true amount .cancel = some 0 ∧
      salvagePaymentAfterSalvorMisconduct true amount (.reduce 0) = none ∧
      (∀ reduction, 0 < reduction → reduction ≤ amount →
        salvagePaymentAfterSalvorMisconduct true amount (.reduce reduction) =
          some (amount - reduction)) ∧
      (∀ reduction, amount < reduction →
        salvagePaymentAfterSalvorMisconduct true amount (.reduce reduction) = none) :=
  ⟨salvor_misconduct_cancel_zero amount, salvor_misconduct_zero_reduction_rejected amount,
    salvor_misconduct_partial_reduction amount, salvor_misconduct_excess_reduction_rejected amount⟩

/-- 有该条事由且原款为正时，取消或减少所得的任何有效支付结果均严格小于原款。 -/
theorem salvor_misconduct_payment_strictly_decreases (amount remaining : Nat)
    (decision : SalvageMisconductDecision) (hpos : 0 < amount)
    (h : salvagePaymentAfterSalvorMisconduct true amount decision = some remaining) :
    remaining < amount := by
  cases decision with
  | cancel =>
      rw [salvor_misconduct_cancel_zero] at h
      cases h
      exact hpos
  | reduce reduction =>
      by_cases hv : 0 < reduction ∧ reduction ≤ amount
      · rw [salvor_misconduct_partial_reduction amount reduction hv.1 hv.2] at h
        cases h
        exact Nat.sub_lt hpos hv.1
      · simp [salvagePaymentAfterSalvorMisconduct, hv] at h

/-- 原款 1000 时对照零减额、全额扣减及超额减额；无事由时零减额也不改变原款。 -/
theorem salvor_misconduct_reduction_boundaries :
    salvagePaymentAfterSalvorMisconduct true 1000 (.reduce 0) = none ∧
      salvagePaymentAfterSalvorMisconduct true 1000 (.reduce 1000) = some 0 ∧
      salvagePaymentAfterSalvorMisconduct true 1000 (.reduce 1001) = none ∧
      salvagePaymentAfterSalvorMisconduct false 1000 (.reduce 0) = some 1000 := by
  decide

/-- 评审算例：原款 1000，过失致救助更困难；外部依法决定仅减 300 的余 700，决定取消的归零；
    无该事由的不减，维持 1000（1000、700、0 三个结果由此区分）。 -/
theorem salvor_misconduct_1000_700_0_example :
    salvagePaymentAfterSalvorMisconduct true 1000 (.reduce 300) = some 700 ∧
      salvagePaymentAfterSalvorMisconduct true 1000 .cancel = some 0 ∧
      salvagePaymentAfterSalvorMisconduct false 1000 .cancel = some 1000 ∧
      salvagePaymentAfterSalvorMisconduct false 1000 (.reduce 300) = some 1000 := by
  decide

/-! ## 十九、第一百九十七条：救助款项的担保 -/

/-- 第一百九十七条第一款：被救助方在救助作业结束后，应当根据救助方的要求，对救助款项提供满意的担保。 -/
@[legal_model]
def securityOnRequest (salvorRequests : Bool) : Bool := salvorRequests

/-- 救助方提出要求的，应提供满意担保。 -/
theorem salvor_request_triggers_security : securityOnRequest true = true := rfl

/-- 救助方未提出要求的，不触发该担保义务。 -/
theorem no_request_no_security_obligation : securityOnRequest false = false := rfl

/-- 第一百九十七条第二款：获救船舶的船舶所有人应当在获救的货物交还前，尽力使货物所有人
对其应当承担的救助款项提供满意的担保。 -/
@[legal_model]
def ownerBestEffortsForCargoSecurity (bestEfforts : Bool) : Bool := bestEfforts

/-- 船东应在货物交还前尽力使货主提供担保。 -/
theorem owner_best_efforts_for_cargo_security : ownerBestEffortsForCargoSecurity true = true := rfl

/-- 第一百九十七条第三款：未提供满意担保且未经救助方同意的，不得将获救财产从救助作业
完成后最初到达的港口或者地点移走。 -/
@[legal_model]
def removalAllowed (satisfactorySecurity salvorConsent : Bool) : Bool :=
  satisfactorySecurity || salvorConsent

/-- 既无满意担保又无救助方同意的，不得移走获救财产。 -/
theorem removal_without_security_or_consent_prohibited :
    removalAllowed false false = false := rfl

/-- 提供满意担保后可以移走。 -/
theorem removal_with_security_allowed : removalAllowed true false = true := rfl

/-- 经救助方同意后可以移走。 -/
theorem removal_with_consent_allowed : removalAllowed false true = true := rfl

/-! ## 二十、第一百九十八条：先行支付与担保扣减 -/

/-- 第一百九十八条第二款：被救助方先行支付金额后，其提供的担保金额相应扣减。 -/
@[legal_model]
def remainingSecurity (security interim : Nat) : Nat := security - interim

/-- 先行支付在担保额度内的，担保扣减后与先行支付之和等于原担保。 -/
theorem interim_payment_reduces_security (security interim : Nat) (h : interim ≤ security) :
    interim + remainingSecurity security interim = security := by
  unfold remainingSecurity
  omega

/-- 担保额随先行支付相应减少。 -/
theorem more_interim_payment_less_security (security i₁ i₂ : Nat) (h : i₁ ≤ i₂) :
    remainingSecurity security i₂ ≤ remainingSecurity security i₁ := by
  unfold remainingSecurity
  omega

/-! ## 二十一、第一百九十九条：强制拍卖、价款分配与无人认领 -/

/-- 第一百九十九条第一款：获救满九十日，被救助方不支付救助款项也不提供满意的担保的，
救助方可以申请法院裁定强制拍卖。 -/
@[legal_model]
def auctionEligible (startDay day : Nat) (paymentMade satisfactorySecurity : Bool) : Bool :=
  periodElapsed startDay 90 day && !paymentMade && !satisfactorySecurity

/-- 未满九十日的，不能申请强制拍卖。 -/
theorem auction_not_before_ninety_days (start day : Nat) (h : day < start + 90) :
    auctionEligible start day false false = false := by
  have hnot : ¬ (start + 90 ≤ day) := by omega
  unfold auctionEligible periodElapsed
  simp [hnot]

/-- 满九十日且既未支付也未提供满意担保的，可以申请强制拍卖。 -/
theorem auction_at_ninety_days (start : Nat) :
    auctionEligible start (start + 90) false false = true := by
  unfold auctionEligible periodElapsed
  simp

/-- 已支付或者已提供满意担保的，不符合强制拍卖条件。 -/
theorem no_auction_after_payment_or_security (start day : Nat) :
    auctionEligible start day true true = false := by
  unfold auctionEligible
  simp

/-- 第一百九十九条第一款后段：无法保管、不易保管或者保管费用可能超过其价值的获救财产，
可以申请提前拍卖。 -/
@[legal_model]
def earlyAuctionEligible (cannotKeep hardToKeep costExceedsValue : Bool) : Bool :=
  cannotKeep || hardToKeep || costExceedsValue

/-- 无法保管的可以申请提前拍卖。 -/
theorem cannot_keep_property_early_auction : earlyAuctionEligible true false false = true := rfl

/-- 不易保管的可以申请提前拍卖。 -/
theorem hard_to_keep_property_early_auction : earlyAuctionEligible false true false = true := rfl

/-- 保管费用可能超过其价值的可以申请提前拍卖。 -/
theorem cost_exceeding_value_early_auction : earlyAuctionEligible false false true = true := rfl

/-- 不具备上述三种情形的，不适用提前拍卖。 -/
theorem ordinary_property_no_early_auction : earlyAuctionEligible false false false = false := rfl

/-- 第一百九十九条第二款：拍卖所得价款在扣除保管和拍卖过程中的全部费用后，依法支付救助款项。 -/
@[legal_model]
def proceedsAfterCosts (proceeds costs : Nat) : Nat := proceeds - costs

/-- 拍卖费用先行扣除。 -/
theorem auction_costs_deducted_first (proceeds costs : Nat) :
    proceedsAfterCosts proceeds costs = proceeds - costs := rfl

/-- **拍卖价款分配守恒**：费用、救助款项与剩余退还金额三者之和等于拍卖所得价款。 -/
theorem auction_proceeds_conserved (proceeds costs reward : Nat)
    (h : costs + reward ≤ proceeds) :
    costs + reward + (proceedsAfterCosts proceeds costs - reward) = proceeds := by
  unfold proceedsAfterCosts
  omega

/-- 剩余的金额退还被救助方。 -/
theorem surplus_refunded_to_salvee (proceeds costs reward : Nat)
    (h : costs + reward ≤ proceeds) :
    proceedsAfterCosts proceeds costs - reward = proceeds - costs - reward := by
  unfold proceedsAfterCosts
  omega

/-- 不足的金额：拍卖价款在扣除费用后不足支付救助款项的部分。 -/
@[legal_model]
def auctionShortfall (proceeds costs reward : Nat) : Nat :=
  if proceeds - costs < reward then reward - (proceeds - costs) else 0

/-- 价款不足时，救助方有权向被救助方追偿不足金额。 -/
theorem salvor_recovers_shortfall (proceeds costs reward : Nat)
    (h : proceeds - costs < reward) :
    auctionShortfall proceeds costs reward = reward - (proceeds - costs) := by
  unfold auctionShortfall
  rw [if_pos h]

/-- 价款足以支付时，不存在追偿金额。 -/
theorem no_shortfall_when_proceeds_sufficient (proceeds costs reward : Nat)
    (h : reward ≤ proceeds - costs) :
    auctionShortfall proceeds costs reward = 0 := by
  unfold auctionShortfall
  rw [if_neg (Nat.not_lt.mpr h)]

/-- 第一百九十九条第二款：自拍卖之日起满一年又无人认领的，归国家所有。 -/
@[legal_model]
def unclaimedYearElapsed (startDay day : Nat) : Bool := periodElapsed startDay 365 day  -- time-period-approx-ok: 第199条一年期间按 365 日近似的建模口径，不处理闰年，仅用于期内与期后的二值判断；已在模块说明、scopeNote 与 assumptions 中披露。

/-- 满一年后，无人认领即归国家所有。 -/
@[legal_model]
def escheatsToState (unclaimed yearElapsed : Bool) : Bool := unclaimed && yearElapsed

/-- 未满一年的，不归国家所有。 -/
theorem escheat_not_before_one_year (start day : Nat) (h : day < start + 365) :
    escheatsToState true (unclaimedYearElapsed start day) = false := by
  have hnot : ¬ (start + 365 ≤ day) := by omega
  unfold escheatsToState unclaimedYearElapsed periodElapsed
  simp [hnot]

/-- 满一年且无人认领的，归国家所有。 -/
theorem escheat_after_one_year_unclaimed (start : Nat) :
    escheatsToState true (unclaimedYearElapsed start (start + 365)) = true := by
  unfold escheatsToState unclaimedYearElapsed periodElapsed
  simp

/-- 有人认领的，不归国家所有。 -/
theorem claimed_property_not_escheated (yearElapsed : Bool) :
    escheatsToState false yearElapsed = false := rfl

/-- 解释空白：九十日期间的起算点不同，同一事实日结论不同（分别自第 0 日与第 50 日起算，第 90 日）。 -/
theorem auction_start_date_readings_differ :
    auctionEligible 0 90 false false ≠ auctionEligible 50 90 false false := by decide

/-! ## 二十二、第二百条：同一船舶所有人的船舶之间的救助 -/

/-- 第二百条：同一船舶所有人的船舶之间进行的救助，救助方获得救助款项的权利适用本章规定。 -/
@[legal_model]
def salvageEligibleByOwnership (sameOwner : Bool) : Bool := sameOwner || !sameOwner

/-- 同一船舶所有人的船舶之间的救助，适用本章。 -/
theorem same_owner_ships_salvage_covered :
    salvageEligibleByOwnership true = true := rfl

/-- 不同所有人的船舶之间的救助，同样适用本章。 -/
theorem different_owner_ships_salvage_covered :
    salvageEligibleByOwnership false = true := rfl

/-! ## 二十三、第二百零一条：国家有关主管机关从事或者控制的救助作业 -/

/-- 第二百零一条：国家有关主管机关从事或者控制的救助作业，救助方有权享受本章规定的
关于救助作业的权利和补偿。 -/
@[legal_model]
def stateAuthorityOperationCovered (stateAuthorityOperatesOrControls : Bool) : Bool :=
  stateAuthorityOperatesOrControls

/-- 国家有关主管机关从事或者控制的救助作业，适用本章的权利和补偿。 -/
theorem state_authority_salvage_covered :
    stateAuthorityOperationCovered true = true := rfl

/-- 非国家主管机关从事或者控制的，不落入第二百零一条的扩展。 -/
theorem non_state_authority_operation_outside_article_201 :
    stateAuthorityOperationCovered false = false := rfl

/-! ## 二十四、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第一百八十八条原文与版本定位（主法源）。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 188, "0"⟩
  quotation := "救助方对遇险的船舶和其他财产的救助，取得效果的，有权获得救助报酬；未取得效果的，除本法第一百九十一条或者其他法律另有规定外，无权获得救助款项。"

/-- 第一百八十条原文：适用范围与补充性。 -/
@[legal_source] def statuteText180 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 180, "0"⟩
  quotation := "本章规定适用于对海上或者与海相通的可航水域内遇险的船舶或者其他财产进行的救助。\n船舶与船舶以外的任何其他非用于军事或者政府公务的船艇之间发生的救助关系，适用本章的规定。\n除本法第一百八十五条关于撤销或者变更救助合同和第一百八十六条、第一百八十七条关于防止或者减轻生态环境损害的规定外，本章其他规定仅在救助合同没有约定或者没有不同约定时适用。"

/-- 第一百八十一条原文：财产与救助款项的含义。 -/
@[legal_source] def statuteText181 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 181, "0"⟩
  quotation := "本章下列用语的含义：\n（一）财产，是指非永久地和非有意地依附于岸线的任何财产，包括有风险的运费。\n（二）救助款项，是指依照本章规定，被救助方应当向救助方支付的任何救助报酬、酬金或者补偿。"

/-- 第一百八十二条原文：海底矿物资源作业平台的排除。 -/
@[legal_source] def statuteText182 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 182, "0"⟩
  quotation := "本章规定不适用于海上已经就位的从事海底矿物资源的勘探、开发或者生产的固定式、浮动式平台和移动式近海钻井装置。"

/-- 第一百八十三条原文：船长救助海上人命的义务。 -/
@[legal_source] def statuteText183 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 183, "0"⟩
  quotation := "船长在不严重危及本船和船上人员安全的情况下，有义务尽力救助海上人命。"

/-- 第一百八十四条原文：救助合同的成立与订立权限。 -/
@[legal_source] def statuteText184 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 184, "0"⟩
  quotation := "救助方与被救助方就海难救助达成协议，救助合同成立。\n遇险船舶的船长有权代表船舶所有人订立救助合同。遇险船舶的船长或者船舶所有人有权代表船上财产所有人订立救助合同。"

/-- 第一百八十五条原文：救助合同的撤销与变更。 -/
@[legal_source] def statuteText185 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 185, "0"⟩
  quotation := "有下列情形之一，一方当事人起诉或者双方当事人协议仲裁的，受理争议的法院或者仲裁机构可以撤销、变更救助合同：\n（一）合同在受胁迫或者危险情况的影响下订立，并且合同条款显失公平；\n（二）根据合同支付的救助款项明显过高或者过低于实际提供的救助服务。"

/-- 第一百八十六条原文：救助方的四项义务。 -/
@[legal_source] def statuteText186 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 186, "0"⟩
  quotation := "在救助作业过程中，救助方对被救助方负有下列义务：\n（一）以应有的谨慎进行救助；\n（二）以应有的谨慎防止或者减少生态环境损害；\n（三）在合理需要的情况下，寻求其他救助方援助；\n（四）接受被救助方要求其他救助方参与救助作业的合理要求，但是要求不合理的，原救助方的救助报酬金额不受影响。"

/-- 第一百八十七条原文：被救助方的三项义务。 -/
@[legal_source] def statuteText187 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 187, "0"⟩
  quotation := "在救助作业过程中，被救助方对救助方负有下列义务：\n（一）与救助方通力合作；\n（二）以应有的谨慎防止或者减少生态环境损害；\n（三）获救的船舶或者其他财产被送至安全地点时，及时接受救助方提出的合理的移交要求。"

/-- 第一百八十九条原文：确定救助报酬的十项因素与报酬上限。 -/
@[legal_source] def statuteText189 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 189, "0"⟩
  quotation := "确定救助报酬，应当体现对救助作业的鼓励，并综合考虑下列各项因素：\n（一）船舶和其他财产的获救价值；\n（二）救助方在防止或者减少生态环境损害方面的技能和努力；\n（三）救助方的救助成效；\n（四）危险的性质和程度；\n（五）救助方在救助船舶、其他财产和人命方面的技能和努力；\n（六）救助方所用的时间、支出的费用和遭受的损失；\n（七）救助方或者救助设备可能面临的责任风险和其他风险；\n（八）救助方提供救助服务的及时性；\n（九）用于救助作业的船舶和其他设备的可用性和使用情况；\n（十）救助设备的备用状况、效能和设备的价值。\n救助报酬不得超过船舶和其他财产的获救价值。"

/-- 第一百九十条原文：获救价值的计算与排除。 -/
@[legal_source] def statuteText190 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 190, "0"⟩
  quotation := "船舶和其他财产的获救价值，是指船舶和其他财产获救后的估计价值或者实际出卖的收入，扣除有关税款和海关、检疫、检验费用以及进行卸载、保管、估价、出卖而产生的费用后的价值。\n前款规定的获救价值，不包括获救的船员私人物品和旅客自带行李的价值。"

/-- 第一百九十一条原文：特别补偿。 -/
@[legal_source] def statuteText191 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 191, "0"⟩
  quotation := "对构成生态环境损害危险的船舶或者船上货物进行的救助，救助方依据本法第一百八十九条规定获得的救助报酬，少于依据本条规定可以得到的特别补偿的，救助方有权从船舶所有人处获得相当于救助费用的特别补偿。\n救助方进行前款规定的救助作业，取得防止或者减少生态环境损害效果的，船舶所有人依照前款规定应当向救助方支付的特别补偿可以另行增加，增加的数额可以达到救助费用的百分之三十。受理争议的法院或者仲裁机构认为适当，并考虑本法第一百八十九条第一款的规定，可以判决或者裁决进一步增加特别补偿数额；但是，在任何情况下，增加部分不得超过救助费用的百分之一百。\n本条所称救助费用，是指救助方在救助作业中直接支付的合理费用以及实际使用救助设备、投入救助人员的合理费用。确定救助费用应当考虑本法第一百八十九条第一款第八项至第十项的规定。\n在任何情况下，本条规定的全部特别补偿，只有在超过救助方依据本法第一百八十九条规定能够获得的救助报酬时，方可支付，支付金额为特别补偿超过救助报酬的差额部分。\n因救助方的过失未能防止或者减少生态环境损害的，可以全部或者部分剥夺救助方获得特别补偿的权利。\n本条规定不影响船舶所有人对其他被救助方的追偿权。"

/-- 第一百九十二条原文：救助报酬按获救价值比例承担。 -/
@[legal_source] def statuteText192 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 192, "0"⟩
  quotation := "救助报酬的金额，应当由获救的船舶和其他财产的各所有人，按照船舶和其他各项财产各自的获救价值占全部获救价值的比例承担。"

/-- 第一百九十三条原文：同一救助作业的多个救助方。 -/
@[legal_source] def statuteText193 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 193, "0"⟩
  quotation := "参加同一救助作业的各救助方的救助报酬，依据本法第一百八十九条的规定标准，由各方协商确定；协商不成的，可以向法院起诉或者经各方协议申请仲裁。"

/-- 第一百九十四条原文：人命救助。 -/
@[legal_source] def statuteText194 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 194, "0"⟩
  quotation := "在救助作业中救助人命的救助方，对获救人员不得请求酬金，但是有权从救助船舶或者其他财产、防止或者减少生态环境损害的救助方获得的救助款项中，获得合理的份额。"

/-- 第一百九十五条原文：无权获得救助款项的救助。 -/
@[legal_source] def statuteText195 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 195, "0"⟩
  quotation := "下列救助行为无权获得救助款项：\n（一）正常履行拖航合同或者其他服务合同的义务进行救助的，但是提供不属于履行上述义务的特殊劳务除外；\n（二）不顾遇险船舶的船长、船舶所有人或者其他财产所有人明确、合理的拒绝，仍然进行救助。"

/-- 第一百九十六条原文：救助方过失与不诚实。 -/
@[legal_source] def statuteText196 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 196, "0"⟩
  quotation := "因救助方的过失致使救助作业成为必需或者更加困难的，或者救助方有欺诈或者其他不诚实行为的，应当取消或者减少向救助方支付的救助款项。"

/-- 第一百九十七条原文：担保。 -/
@[legal_source] def statuteText197 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 197, "0"⟩
  quotation := "被救助方在救助作业结束后，应当根据救助方的要求，对救助款项提供满意的担保。\n在不影响前款规定的情况下，获救船舶的船舶所有人应当在获救的货物交还前，尽力使货物的所有人对其应当承担的救助款项提供满意的担保。\n在未根据救助方的要求对获救的船舶或者其他财产提供满意的担保以前，未经救助方同意，不得将获救的船舶和其他财产从救助作业完成后最初到达的港口或者地点移走。"

/-- 第一百九十八条原文：先行支付与担保扣减。 -/
@[legal_source] def statuteText198 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 198, "0"⟩
  quotation := "受理救助款项请求的法院或者仲裁机构根据具体情况，在合理的条件下，可以裁定或者裁决被救助方向救助方先行支付适当的金额。\n被救助方根据前款规定先行支付金额后，其根据本法第一百九十七条规定提供的担保金额应当相应扣减。"

/-- 第一百九十九条原文：强制拍卖、价款分配与无人认领。 -/
@[legal_source] def statuteText199 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 199, "0"⟩
  quotation := "对于获救满九十日的船舶和其他财产，被救助方不支付救助款项也不提供满意的担保的，救助方可以申请法院裁定强制拍卖；对于无法保管、不易保管或者保管费用可能超过其价值的获救的船舶和其他财产，可以申请提前拍卖。\n拍卖所得价款，在扣除保管和拍卖过程中的全部费用后，依照本法规定支付救助款项；剩余的金额，退还被救助方；无法退还、自拍卖之日起满一年又无人认领的，归国家所有；不足的金额，救助方有权向被救助方追偿。"

/-- 第二百条原文：同一船舶所有人的船舶之间的救助。 -/
@[legal_source] def statuteText200 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 200, "0"⟩
  quotation := "同一船舶所有人的船舶之间进行的救助，救助方获得救助款项的权利适用本章规定。"

/-- 第二百零一条原文：国家有关主管机关从事或者控制的救助作业。 -/
@[legal_source] def statuteText201 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 201, "0"⟩
  quotation := "国家有关主管机关从事或者控制的救助作业，救助方有权享受本章规定的关于救助作业的权利和补偿。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, salvageScopeOk, nonMilitaryCraftSalvageCovered,
   mandatoryArticle, chapterRuleEffective, isSalvageProperty, freightAtRiskIncluded,
   salvagePaymentKinds, excludedInstallations, installationExcluded, masterLifeSalvageDuty,
   salvageContractFormed, masterBindsShipowner, masterOrShipownerBindsCargoOwners,
   salvageContractVoidable, salvorDuties, salvorDutiesOk, unreasonableRequestLeavesRewardIntact,
   salveeDuties, salveeDutiesOk, effectAchieved, rewardEntitlement, salvagePaymentEntitlement,
   salvageFactors, rewardCap, salvedValue, totalDeductions, includedInSalvedValue,
   specialCompPercent, specialCompensation, specialCompPayment, totalSalvagePayment,
   specialCompTotal, specialCompAfterFault, ownerRecourseAgainstOtherSalvees, apportionByValue,
   valueShare, multiSalvorReward, lifeSalvageFromRescuedPersons, lifeSalvageShare,
   salvageEligibleByServiceBasis, salvageEligibleAgainstRefusal,
   salvagePaymentAfterSalvorMisconduct, securityOnRequest, ownerBestEffortsForCargoSecurity,
   removalAllowed, remainingSecurity, auctionEligible, earlyAuctionEligible, proceedsAfterCosts,
   auctionShortfall, unclaimedYearElapsed, escheatsToState, salvageEligibleByOwnership,
   stateAuthorityOperationCovered)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第九章海难救助（第一百八十至二百零一条）：适用水域与非军事非政府公务船艇的扩展，强制条款与补充性条款的区分，财产与救助款项的定义，平台排除，船长人命救助义务，救助合同成立与代表权限，撤销变更事由，救助方与被救助方义务，无效果无报酬（effectAchieved 以获救价值为正为判据），十项报酬因素与 reward ≤ salvedValue，获救价值扣除与排除，特别补偿三档（100%/130%/200%）及其差额支付，按获救价值比例承担，多救助方协商，人命救助份额，无报酬事由，过失或者不诚实事由成立时由外部处理决定取消或者减少救助款项（取消归零、零减额或超额减额以 none 拒绝、原款为正时有效结果严格小于原款、无该事由不减；原款 1000 时减 300 得 700、取消得 0、无事由维持 1000；依第180条第3款为补充性规定），担保与不移走，先行支付扣减担保，九十日强制拍卖与一年无人认领归国家所有，同一所有人船舶救助与国家主管机关救助作业的适用"
      scopeNote := "覆盖第一百八十至二百零一条共 22 条。第一百八十二条排除已就位的海底矿物资源作业平台与移动式近海钻井装置；第一百八十九条的报酬上限只约束救助报酬，不约束第一百九十一条的特别补偿；第 199 条一年的期间以 365 日近似；救助作业的危险、效果、生态环境损害危险、显失公平、明显过高或者过低与合理份额等属外部事实"
      supporting :=
        [⟨statuteText180, .relatedProvision, "第一百八十条提供适用水域、非军事非政府公务船艇扩展与补充性规定"⟩,
         ⟨statuteText181, .relatedProvision, "第一百八十一条提供财产与救助款项的含义"⟩,
         ⟨statuteText182, .relatedProvision, "第一百八十二条提供海底矿物资源作业平台与移动式钻井装置的排除"⟩,
         ⟨statuteText183, .relatedProvision, "第一百八十三条提供船长救助海上人命的义务及其安全条件"⟩,
         ⟨statuteText184, .relatedProvision, "第一百八十四条提供救助合同成立与船长、船舶所有人的代表权限"⟩,
         ⟨statuteText185, .relatedProvision, "第一百八十五条提供救助合同的撤销与变更事由"⟩,
         ⟨statuteText186, .relatedProvision, "第一百八十六条提供救助方的四项义务与不合理要求的但书"⟩,
         ⟨statuteText187, .relatedProvision, "第一百八十七条提供被救助方的三项义务"⟩,
         ⟨statuteText189, .relatedProvision, "第一百八十九条提供十项报酬因素与报酬不得超过获救价值的上限"⟩,
         ⟨statuteText190, .relatedProvision, "第一百九十条提供获救价值的扣除计算与船员私人物品、旅客自带行李的排除"⟩,
         ⟨statuteText191, .relatedProvision, "第一百九十一条提供特别补偿三档、救助费用、差额支付、过失剥夺与船东追偿"⟩,
         ⟨statuteText192, .relatedProvision, "第一百九十二条提供按获救价值比例承担救助报酬"⟩,
         ⟨statuteText193, .relatedProvision, "第一百九十三条提供同一救助作业多个救助方的协商与诉讼、仲裁"⟩,
         ⟨statuteText194, .relatedProvision, "第一百九十四条提供人命救助不得向获救人员请求酬金与合理份额"⟩,
         ⟨statuteText195, .relatedProvision, "第一百九十五条提供合同义务救助与拒绝后救助的无报酬规则"⟩,
         ⟨statuteText196, .relatedProvision, "第一百九十六条提供救助方过失、欺诈与其他不诚实行为的取消或者减少"⟩,
         ⟨statuteText197, .relatedProvision, "第一百九十七条提供满意担保、船东尽力使货主担保与不移走规则"⟩,
         ⟨statuteText198, .relatedProvision, "第一百九十八条提供先行支付与担保金额相应扣减"⟩,
         ⟨statuteText199, .relatedProvision, "第一百九十九条提供九十日强制拍卖、提前拍卖、价款分配、退还、无人认领归国家所有与不足追偿"⟩,
         ⟨statuteText200, .relatedProvision, "第二百条提供同一船舶所有人的船舶之间救助适用本章"⟩,
         ⟨statuteText201, .relatedProvision, "第二百零一条提供国家有关主管机关从事或者控制的救助作业适用本章"⟩]
      assumptions := ["金额以同一计量单位的自然数记录，比例为整数百分比，除法为 Nat 整除", "effectAchieved 以获救价值大于零为判据，全部获救与部分获救均属取得效果", "第 196 条把救助方过失、欺诈或者其他不诚实行为的事由与外部处理决定（取消或者合法减额）分开；有事由时减额须为正且不超过原款，否则返回 none；该条依第 180 条第三款属补充性规定", "第 191 条「增加部分不得超过救助费用的百分之一百」采用总上限 200% 的读法，另一读法（合计 230%）登记为解释争议", "第 199 条的一年以 365 日近似，九十日期间起算点保留为解释空白", "第 189 条第二款的报酬上限只约束救助报酬，不约束第 191 条的特别补偿", "第 191 条第二款的裁量增加需由法院或者仲裁机构认为适当，本模型只记录三档上限"]
      externalFacts := ["是否在海上或者与海相通的可航水域内、是否对遇险的船舶或者其他财产进行救助", "船艇是否用于军事或者政府公务", "财产是否永久地或者有意地依附于岸线、是否有风险的运费", "平台或者移动式近海钻井装置是否已经就位、是否从事海底矿物资源勘探、开发或者生产", "是否严重危及本船和船上人员安全", "是否达成救助协议、行为人为船长还是船舶所有人", "是否存在胁迫或者危险影响、条款是否显失公平、救助款项是否明显过高或者过低", "各项救助义务是否履行、被救助方的要求是否合理", "是否取得效果、获救价值与各项获救价值、各所有人身份", "十项报酬因素的具体事实与救助费用数额", "是否构成生态环境损害危险、是否取得防止或者减少生态环境损害的效果", "救助方是否有过失、是否有欺诈或者其他不诚实行为，以及法院或者仲裁机构对外部处理决定的裁量（取消或者减少多少）", "救助合同是否有约定或者不同约定", "是否属于正常履行拖航或者其他服务合同义务、是否提供特殊劳务", "是否明确、合理地拒绝救助", "是否提出担保要求、是否提供满意担保、是否同意移走", "是否裁定先行支付及金额", "获救是否满九十日、是否支付或者提供担保、是否无法保管、不易保管或者保管费用可能超过价值", "拍卖费用、拍卖所得价款、是否退还、是否无人认领满一年", "船舶是否属于同一所有人、是否由国家有关主管机关从事或者控制"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage
