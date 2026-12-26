import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership — 船舶所有权

来源：`corpus/maritime_law.md`（2025-10-28 修订本，2026-05-01 施行）第二章第一节
「船舶所有权」第七至第十条，共 4 条。

## 一、四条的结构

1. **第七条**给出船舶所有权的定义：船舶所有人依法对其船舶享有**占有、使用、收益、处分**
   四项权能。本模块以 `OwnershipPowers` 承载四项 Bool 事实，`ownsShip` 取四者的合取：
   缺任一权能即不构成条文意义上的所有权。四项权能不分主次、不分先后，是并列的构成
   要素而非可选项。
2. **第八条第一款**：船舶所有权的设立、变更、转让、消灭四种变动**均应当登记**；未经
   登记，不得对抗善意第三人。本模块把「登记」与「对抗善意第三人」分开：`ownershipChangeEffective`
   证明未登记不否定所有权变动在当事人之间的效力（登记不是生效要件），
   `ownershipMayOpposeGoodFaithThirdParty` 证明「未经登记不得对抗善意第三人」这一
   对抗要件——未登记且第三人善意时不可对抗，已登记时可以对抗，第三人非善意时条文
   不设限制。**这是一条蕴含命题**：`¬ 登记 → ¬ 可对抗善意第三人`；善意第三人的
   认定是外部事实输入。
3. **第八条第二款**：船舶融资租赁中，出租人对融资租赁船舶享有的所有权同样受登记
   对抗规则约束；承租人应当按照合同支付租金；承租人经催告后在合理期限内仍不支付
   租金的，出租人「可以请求支付全部租金；也可以解除合同并收回融资租赁船舶」。
   「也可以」是**选择关系而非并列关系**：两个救济选项共享同一触发条件
   `financeLeaseArrearsRemedyTrigger`，出租人任选其一，条文未要求同时行使。
4. **第八条第三款**：船舶所有权的转让应当签订**书面合同**——形式要件，`transferWritingRequired`
   仅以书面与否为判据。
5. **第九条**：两个以上的法人、非法人组织或者自然人共有船舶的，应当登记，未登记
   不得对抗善意第三人；三类主体同为适格共有人。第二款给三类主体（船舶权利人、
   利害关系人、有关国家机关）查询登记状况的权利，条文本款对三类主体不设顺位或差别
   待遇。
6. **第十条**：建造中的船舶所有权归属采**约定优先**结构：有约定按约定；没有约定或者
   约定不明确，归造船人所有。`constructionShipOwner` 按此三分状态给出归属函数，
   无约定与约定不明确在结果上同一（都归造船人），但作为事实状态仍分开登记。

## 二、解释空白

- 第八条第二款「合理期限」的长度未规定，本模块以 `reasonablePeriodElapsed` 外部事实
  承载，不预设天数。
- 第八条第二款「未经登记」未指明是船舶所有权登记还是融资租赁登记，本模块按船舶
  所有权登记（与第一款同一登记事项）建模。
- 第九条第二款「依法查询」的查询条件、程序与三类主体之间是否存在查询范围差异，
  条文未规定；本模块把三类主体统一作为有权查询，具体条件留作外部事实。
- 第十条未规定建造中船舶所有权协议的形式，也未给「约定不明确」的认定标准，二者
  均作为外部事实或状态输入。
- 第八条第一款的「善意」认定标准（时点、知情范围、举证）未在条文内规定。

## 三、建模口径

- 本模块复用 `MaritimeBasic.Ship` 与 `isShip`（第三条）作为船舶身份基础，不重复定义；
  亦不重复 `MaritimeCore` 的期间代数与换算。
- 「善意第三人」「合理期限经过」「约定是否明确」等属事实认定，以 Bool 或枚举状态
  承载，不展开认定程序。
- 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅
  `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeBasic
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 覆盖范围 -/

/-- 本模块覆盖的条文数量：第七至第十条共 4 条。 -/
@[legal_model]
def coveredArticleCount : Nat := 4

/-- 覆盖判据：第七至第十条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (7 ≤ n ∧ n ≤ 10)

/-- 覆盖判据展开：恰为第七至第十条。 -/
theorem covered_article_iff (n : Nat) :
    coveredArticle n = true ↔ 7 ≤ n ∧ n ≤ 10 := by
  simp [coveredArticle, decide_eq_true_eq]

/-- 覆盖计数为 4 条，四个端点在覆盖内、相邻条号在覆盖外。 -/
theorem coverage_boundaries :
    coveredArticleCount = 4 ∧
      coveredArticle 7 = true ∧ coveredArticle 10 = true ∧
      coveredArticle 6 = false ∧ coveredArticle 11 = false := by decide

/-! ## 一、第七条 船舶所有权的定义与四项权能 -/

/-- 第七条四项权能的承载结构：占有、使用、收益、处分。 -/
@[legal_auxiliary "船舶所有权四项权能的承载结构，四项均为条文列明的权能，本身不作出法律判断"]
structure OwnershipPowers where
  /-- 占有权能。 -/
  possession : Bool
  /-- 使用权能。 -/
  use : Bool
  /-- 收益权能。 -/
  income : Bool
  /-- 处分权能。 -/
  disposition : Bool
  deriving DecidableEq, Repr

/-- 第七条：船舶所有权是所有人依法对其船舶享有占有、使用、收益和处分的权利。
    四项权能取合取：缺任一权能即不构成所有权。 -/
@[legal_model]
def ownsShip (p : OwnershipPowers) : Bool :=
  p.possession && p.use && p.income && p.disposition

/-- 四项权能齐备才构成船舶所有权。 -/
theorem ownership_needs_all_four (p : OwnershipPowers) :
    ownsShip p = true ↔
      p.possession = true ∧ p.use = true ∧ p.income = true ∧ p.disposition = true := by
  simp [ownsShip, and_assoc]

/-- 占有、使用、收益、处分任一权能缺失，都不是条文意义上的船舶所有权。 -/
theorem ownership_fails_if_any_power_missing :
    ownsShip { possession := false, use := true, income := true, disposition := true } = false ∧
    ownsShip { possession := true, use := false, income := true, disposition := true } = false ∧
    ownsShip { possession := true, use := true, income := false, disposition := true } = false ∧
    ownsShip { possession := true, use := true, income := true, disposition := false } = false := by
  decide

/-- 四项权能同时具备即构成船舶所有权。 -/
theorem all_four_powers_yield_ownership :
    ownsShip { possession := true, use := true, income := true, disposition := true } = true := by
  decide

/-! ## 二、第八条第一款 所有权变动登记与登记对抗 -/

/-- 第八条第一款列举的所有权变动样态：设立、变更、转让、消灭。 -/
@[legal_auxiliary "船舶所有权四种变动样态的枚举，本身不作出法律判断"]
inductive OwnershipChange where
  /-- 设立。 -/
  | creation
  /-- 变更。 -/
  | change
  /-- 转让。 -/
  | transfer
  /-- 消灭。 -/
  | extinction
  deriving DecidableEq, Repr

/-- 第八条第一款：设立、变更、转让、消灭四种所有权变动均应当向船舶登记机关登记。 -/
@[legal_model]
def ownershipChangeRequiresRegistration : OwnershipChange → Bool
  | .creation => true
  | .change => true
  | .transfer => true
  | .extinction => true

/-- 设立、变更、转让、消灭四种变动都应当登记。 -/
theorem all_four_ownership_changes_need_registration :
    ownershipChangeRequiresRegistration .creation = true ∧
      ownershipChangeRequiresRegistration .change = true ∧
      ownershipChangeRequiresRegistration .transfer = true ∧
      ownershipChangeRequiresRegistration .extinction = true := by decide

/-- 不存在免予登记的船舶所有权变动样态。 -/
theorem no_ownership_change_is_exempt (c : OwnershipChange) :
    ownershipChangeRequiresRegistration c = true := by
  cases c <;> rfl

/-- 第八条第一款：未经登记不得对抗善意第三人。`registered` 为是否已登记，
    `goodFaith` 为第三人是否善意。未登记而第三人善意时不可对抗；已登记可以对抗；
    第三人非善意时条文不设限制。 -/
@[legal_model]
def ownershipMayOpposeGoodFaithThirdParty (registered goodFaith : Bool) : Bool :=
  registered || !goodFaith

/-- 未经登记不得对抗善意第三人（条文的核心蕴含）。 -/
theorem unregistered_cannot_oppose_good_faith :
    ownershipMayOpposeGoodFaithThirdParty false true = false := rfl

/-- 已登记可以对抗善意第三人。 -/
theorem registered_can_oppose_good_faith :
    ownershipMayOpposeGoodFaithThirdParty true true = true := rfl

/-- 第三人非善意时，未登记并不当然剥夺对抗可能（条文只保护善意第三人）。 -/
theorem unregistered_may_oppose_bad_faith :
    ownershipMayOpposeGoodFaithThirdParty false false = true := rfl

/-- 完整刻画：可以对抗当且仅当已登记或者第三人非善意。 -/
theorem opposable_iff_registered_or_not_good_faith (registered goodFaith : Bool) :
    ownershipMayOpposeGoodFaithThirdParty registered goodFaith = true ↔
      registered = true ∨ goodFaith = false := by
  simp [ownershipMayOpposeGoodFaithThirdParty]

/-- 对善意第三人，能否对抗与是否登记完全同值。 -/
theorem opposable_against_good_faith_iff_registered (registered : Bool) :
    ownershipMayOpposeGoodFaithThirdParty registered true = registered := by
  cases registered <;> rfl

/-- 登记不是所有权变动的生效要件：未登记的所有权变动在当事人之间仍然有效
    （第八条第一款只把它系于「不得对抗善意第三人」）。 -/
@[legal_model]
def ownershipChangeEffective (_registered : Bool) : Bool := true

/-- 无论登记与否，所有权变动在当事人之间都有效。 -/
theorem registration_is_not_validity_requirement (registered : Bool) :
    ownershipChangeEffective registered = true := rfl

/-- 未登记变动的两面：在当事人之间有效，但不能对抗善意第三人。 -/
theorem unregistered_change_still_effective_but_unopposable :
    ownershipChangeEffective false = true ∧
      ownershipMayOpposeGoodFaithThirdParty false true = false := by decide

/-! ## 三、第八条第二款 船舶融资租赁 -/

/-- 船舶融资租赁承租人的欠租事实：是否经催告、合理期限是否经过、是否仍不支付租金。 -/
@[legal_auxiliary "船舶融资租赁中承租人的催告、合理期限与欠付事实的承载结构，本身不作出法律判断"]
structure FinanceLeaseArrears where
  /-- 出租人是否已经催告。 -/
  demanded : Bool
  /-- 催告后合理期限是否已经经过。 -/
  reasonablePeriodElapsed : Bool
  /-- 承租人是否仍不支付租金。 -/
  stillUnpaid : Bool
  deriving DecidableEq, Repr

/-- 第八条第二款：经催告后在合理期限内仍不支付租金的，出租人取得两项救济。
    「仍不支付」以催告、合理期限经过、未付三项事实合取为触发条件。 -/
@[legal_model]
def financeLeaseArrearsRemedyTrigger (a : FinanceLeaseArrears) : Bool :=
  a.demanded && a.reasonablePeriodElapsed && a.stillUnpaid

/-- 触发条件恰为催告、合理期限经过、仍不支付三项同时具备。 -/
theorem finance_lease_remedy_trigger_iff (a : FinanceLeaseArrears) :
    financeLeaseArrearsRemedyTrigger a = true ↔
      a.demanded = true ∧ a.reasonablePeriodElapsed = true ∧ a.stillUnpaid = true := by
  simp [financeLeaseArrearsRemedyTrigger, and_assoc]

/-- 缺催告、缺合理期限等待或者租金已付，均不触发救济。 -/
theorem finance_lease_no_remedy_before_conditions :
    financeLeaseArrearsRemedyTrigger ⟨false, true, true⟩ = false ∧
      financeLeaseArrearsRemedyTrigger ⟨true, false, true⟩ = false ∧
      financeLeaseArrearsRemedyTrigger ⟨true, true, false⟩ = false := by decide

/-- 第八条第二款出租人的两项救济：请求支付全部租金；解除融资租赁合同并收回船舶。
    条文用「也可以」连接，二者是同一触发条件下的可选项（选择关系），不是必须
    同时行使的并列义务。 -/
@[legal_auxiliary "船舶融资租赁出租人的两项救济选项的枚举，本身不作出法律判断"]
inductive FinanceLeaseRemedy where
  /-- 请求支付全部租金。 -/
  | claimAllRent
  /-- 解除合同并收回融资租赁船舶。 -/
  | rescindAndRepossess
  deriving DecidableEq, Repr

/-- 第八条第二款：触发条件具备时，两项救济各自可以行使；条文未规定先后与并用。 -/
@[legal_model]
def lessorMayChoose (a : FinanceLeaseArrears) : FinanceLeaseRemedy → Bool
  | .claimAllRent => financeLeaseArrearsRemedyTrigger a
  | .rescindAndRepossess => financeLeaseArrearsRemedyTrigger a

/-- 触发条件具备时，两项救济都可选。 -/
theorem finance_lease_two_remedies_are_electable :
    lessorMayChoose ⟨true, true, true⟩ .claimAllRent = true ∧
      lessorMayChoose ⟨true, true, true⟩ .rescindAndRepossess = true := by decide

/-- 两项救济共享同一触发条件，地位对称：这是选择关系而非先后或累积关系。 -/
theorem finance_lease_remedies_share_trigger (a : FinanceLeaseArrears) :
    lessorMayChoose a .claimAllRent = lessorMayChoose a .rescindAndRepossess := rfl

/-- 第八条第二款：承租人应当按照船舶融资租赁合同支付租金。 -/
@[legal_model]
def financeLeaseRentDuty : Bool := true

/-- 承租人的支付租金义务成立，且不因出租人所有权未登记而消灭（登记只影响对抗）。 -/
theorem finance_lease_charterer_must_pay_rent :
    financeLeaseRentDuty = true := rfl

/-- 第八条第二款第一句：出租人对融资租赁船舶享有的所有权，未经登记不得对抗
    善意第三人——与第一款同一登记对抗规则。 -/
@[legal_model]
def financeLeaseLessorMayOpposeGoodFaithThirdParty (registered goodFaith : Bool) : Bool :=
  ownershipMayOpposeGoodFaithThirdParty registered goodFaith

/-- 融资租赁出租人的所有权同样适用登记对抗：未登记不可对抗善意第三人，已登记可以。 -/
theorem finance_lease_lessor_registration_rule :
    financeLeaseLessorMayOpposeGoodFaithThirdParty false true = false ∧
      financeLeaseLessorMayOpposeGoodFaithThirdParty true true = true := by decide

/-! ## 四、第八条第三款 转让的书面形式 -/

/-- 第八条第三款：船舶所有权转让应当签订书面合同，书面与否是唯一形式判据。 -/
@[legal_model]
def transferWritingRequired (written : Bool) : Bool := written

/-- 签订书面合同即满足形式要求。 -/
theorem written_transfer_satisfies_form :
    transferWritingRequired true = true := rfl

/-- 未采书面形式的转让不满足形式要求。 -/
theorem oral_transfer_fails_form :
    transferWritingRequired false = false := rfl

/-- 形式要件的完整刻画：满足当且仅当采书面合同。 -/
theorem transfer_writing_requirement_iff (written : Bool) :
    transferWritingRequired written = true ↔ written = true := by
  simp [transferWritingRequired]

/-! ## 五、第九条 船舶共有登记与登记状况查询 -/

/-- 第九条第一款列举的三类适格共有人：法人、非法人组织、自然人。 -/
@[legal_auxiliary "船舶共有人的三类主体枚举，本身不作出法律判断"]
inductive CoOwnerKind where
  /-- 法人。 -/
  | legalPerson
  /-- 非法人组织。 -/
  | unincorporatedOrganization
  /-- 自然人。 -/
  | naturalPerson
  deriving DecidableEq, Repr

/-- 第九条第一款：法人、非法人组织、自然人均可作为船舶共有人。 -/
@[legal_model]
def coOwnerKindEligible : CoOwnerKind → Bool
  | .legalPerson => true
  | .unincorporatedOrganization => true
  | .naturalPerson => true

/-- 三类主体都是适格共有人。 -/
theorem all_three_coowner_kinds_eligible :
    coOwnerKindEligible .legalPerson = true ∧
      coOwnerKindEligible .unincorporatedOrganization = true ∧
      coOwnerKindEligible .naturalPerson = true := by decide

/-- 第九条第一款：两个以上主体共有船舶即构成共有。「两个以上」含本数 2。 -/
@[legal_model]
def isCoOwnedShip (ownerCount : Nat) : Bool := decide (2 ≤ ownerCount)

/-- 共有成立当且仅当共有人数为二以上。 -/
theorem coownership_iff_two_or_more (ownerCount : Nat) :
    isCoOwnedShip ownerCount = true ↔ 2 ≤ ownerCount := by
  simp [isCoOwnedShip, decide_eq_true_eq]

/-- 第九条第一款：船舶共有应当向船舶登记机关登记。 -/
@[legal_model]
def coOwnershipRequiresRegistration (ownerCount : Nat) : Bool := isCoOwnedShip ownerCount

/-- 共有船舶应当登记，当且仅当共有人数为二以上。 -/
theorem coownership_registration_required (ownerCount : Nat) :
    coOwnershipRequiresRegistration ownerCount = true ↔ 2 ≤ ownerCount := by
  simp [coOwnershipRequiresRegistration, isCoOwnedShip, decide_eq_true_eq]

/-- 单一所有人不构成共有，也不触发共有登记。 -/
theorem single_owner_is_not_coowned :
    isCoOwnedShip 1 = false ∧ coOwnershipRequiresRegistration 1 = false := by decide

/-- 第九条第一款后段：未登记的共有，不得对抗善意第三人（同第八条第一款的登记对抗）。 -/
theorem unregistered_coownership_cannot_oppose_good_faith :
    ownershipMayOpposeGoodFaithThirdParty false true = false := rfl

/-- 第九条第二款列举的三类查询主体：船舶权利人、利害关系人、有关国家机关。 -/
@[legal_auxiliary "可以查询船舶所有权登记状况的三类主体枚举，本身不作出法律判断"]
inductive OwnershipQuerySubject where
  /-- 船舶权利人。 -/
  | shipRightHolder
  /-- 利害关系人。 -/
  | interestedParty
  /-- 有关国家机关。 -/
  | stateOrgan
  deriving DecidableEq, Repr

/-- 第九条第二款：三类主体都可以依法查询船舶所有权的登记状况；
    条文本款对三类主体不作差别规定。 -/
@[legal_model]
def mayQueryOwnershipRegister : OwnershipQuerySubject → Bool
  | .shipRightHolder => true
  | .interestedParty => true
  | .stateOrgan => true

/-- 三类主体各自都可以查询。 -/
theorem all_three_query_subjects_may_query :
    mayQueryOwnershipRegister .shipRightHolder = true ∧
      mayQueryOwnershipRegister .interestedParty = true ∧
      mayQueryOwnershipRegister .stateOrgan = true := by decide

/-- 查询权对三类主体一律成立（条文本款不设差别；「依法」的具体条件为外部事实）。 -/
theorem query_right_held_by_all_three_subjects (s : OwnershipQuerySubject) :
    mayQueryOwnershipRegister s = true := by
  cases s <;> rfl

/-! ## 六、第十条 建造中船舶的所有权归属 -/

/-- 第十条：当事人对建造中船舶所有权归属的约定状态——有约定、没有约定、约定不明确。 -/
@[legal_auxiliary "建造中船舶所有权归属的约定状态枚举，本身不作出法律判断"]
inductive ConstructionAgreement where
  /-- 有明确约定。 -/
  | clear
  /-- 没有约定。 -/
  | absent
  /-- 约定不明确。 -/
  | unclear
  deriving DecidableEq, Repr

/-- 建造中船舶所有权的归属主体：造船人或者其他主体（以编号区分）。 -/
@[legal_auxiliary "建造中船舶所有权归属主体的承载结构，本身不作出法律判断"]
inductive ConstructionOwner where
  /-- 造船人。 -/
  | shipbuilder
  /-- 其他主体，以编号区分。 -/
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- 第十条：建造中的船舶的所有权，当事人对其归属有约定的，按照约定；没有约定或者
    约定不明确的，归造船人所有。这是「约定优先、无约定或约定不明归造船人」的条件
    优先适用结构。 -/
@[legal_model]
def constructionShipOwner (st : ConstructionAgreement) (agreed : ConstructionOwner) :
    ConstructionOwner :=
  match st with
  | .clear => agreed
  | .absent => .shipbuilder
  | .unclear => .shipbuilder

/-- 约定明确时，归属按当事人约定。 -/
theorem clear_agreement_controls (agreed : ConstructionOwner) :
    constructionShipOwner .clear agreed = agreed := rfl

/-- 没有约定或者约定不明确，均归造船人所有。 -/
theorem absent_or_unclear_goes_to_shipbuilder (agreed : ConstructionOwner) :
    constructionShipOwner .absent agreed = .shipbuilder ∧
      constructionShipOwner .unclear agreed = .shipbuilder := by
  simp [constructionShipOwner]

/-- 归属函数的三分支展开。 -/
theorem construction_owner_cases (st : ConstructionAgreement) (agreed : ConstructionOwner) :
    constructionShipOwner st agreed =
      match st with
      | .clear => agreed
      | .absent => .shipbuilder
      | .unclear => .shipbuilder := by
  cases st <;> rfl

/-- 约定的归属主体只要不是造船人，就只能在约定明确时出现：约定不明等同于没有约定。 -/
theorem agreement_prevails_only_when_clear (st : ConstructionAgreement) (id : Nat) :
    constructionShipOwner st (.other id) = .other id ↔ st = .clear := by
  cases st <;> simp [constructionShipOwner]

/-! ## 法源与模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第七条原文：船舶所有权的定义与四项权能，作为本模块主法源。引文逐字取自
    `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 7, "0"⟩
  quotation := "船舶所有权，是指船舶所有人依法对其船舶享有占有、使用、收益和处分的权利。"

/-- 第八条原文：所有权变动登记与登记对抗、船舶融资租赁、转让的书面形式。 -/
@[legal_source] def statuteText8 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 8, "0"⟩
  quotation := "船舶所有权的设立、变更、转让和消灭，应当向船舶登记机关登记；未经登记，不得对抗善意第三人。\n船舶融资租赁合同出租人对融资租赁船舶享有的所有权，未经登记，不得对抗善意第三人。承租人应当按照船舶融资租赁合同支付租金。承租人经催告后在合理期限内仍不支付租金的，出租人可以请求支付全部租金；也可以解除船舶融资租赁合同并收回融资租赁船舶。\n船舶所有权的转让，应当签订书面合同。"

/-- 第九条原文：共有船舶的登记、登记对抗与登记状况查询权。 -/
@[legal_source] def statuteText9 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 9, "0"⟩
  quotation := "船舶由两个以上的法人、非法人组织或者自然人共有的，应当向船舶登记机关登记；未经登记，不得对抗善意第三人。\n船舶权利人、利害关系人、有关国家机关可以依法查询船舶所有权的登记状况。"

/-- 第十条原文：建造中船舶的所有权归属（约定优先，无约定或者约定不明归造船人）。 -/
@[legal_source] def statuteText10 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 10, "0"⟩
  quotation := "建造中的船舶的所有权，当事人对其归属有约定的，按照约定；没有约定或者约定不明确的，归造船人所有。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (coOwnerKindEligible, coOwnershipRequiresRegistration,
   constructionShipOwner, coveredArticle, coveredArticleCount, financeLeaseArrearsRemedyTrigger,
   financeLeaseLessorMayOpposeGoodFaithThirdParty, financeLeaseRentDuty, isCoOwnedShip,
   lessorMayChoose, mayQueryOwnershipRegister, ownershipChangeEffective,
   ownershipChangeRequiresRegistration, ownershipMayOpposeGoodFaithThirdParty, ownsShip,
   transferWritingRequired)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic, .purposive]
      conclusion := "本模块核验海商法第二章第一节船舶所有权（第七至第十条）：船舶所有权是所有人依法对其船舶享有占有、使用、收益、处分四项权能的合取（7）；设立、变更、转让、消灭四种所有权变动均应当登记，未经登记不得对抗善意第三人，但登记不是所有权变动在当事人之间的生效要件（8 第一款）；船舶融资租赁中出租人的所有权同样适用登记对抗，承租人应当支付租金，经催告后在合理期限内仍不支付的，出租人可以请求支付全部租金或者解除合同并收回船舶（8 第二款）；船舶所有权转让应当签订书面合同（8 第三款）；两个以上主体共有的船舶应当登记、未登记不得对抗善意第三人，三类主体可依法查询登记状况（9）；建造中船舶所有权归属采约定优先，没有约定或者约定不明确归造船人（10）。"
      scopeNote := "覆盖第七至第十条共 4 条。第二条的船舶识别复用 MaritimeBasic.Ship 与 isShip，不重复定义。**解释口径**：第七条四项权能取合取，缺一即不构成所有权；第八条第一款「应当登记」与「未经登记不得对抗善意第三人」分离为登记不等于生效要件、登记只解决对抗要件的两层结构；第八条第二款「也可以」按选择关系建模，两项救济共享同一触发条件、各自可选而非必须并用；第九条第二款三类查询主体作统一有权处理，条文未给差别待遇；第十条「没有约定或者约定不明确」在结果上同归造船人，但在输入中仍区分为两种状态。**解释空白**：第八条第二款「合理期限」的长度未规定；同款「未经登记」未指明是所有权登记还是融资租赁登记，本模块按船舶所有权登记处理；第九条第二款「依法查询」的条件、程序与三类主体查询范围是否有差异未规定；第十条建造中船舶所有权协议的形式与「约定不明确」的认定标准未规定；第八条第一款「善意」的认定标准（时点、知情范围、举证）未规定。上述均以外部事实或枚举状态承载，不展开认定程序。**边界**：不建模登记机关的审查标准、登记程序与查询程序，不建模融资租赁合同的成立与效力（由合同法一般规范调整），不重复 MaritimeCore 的期间代数与换算。"
      supporting :=
        [⟨statuteText8, .relatedProvision, "第八条提供所有权变动登记、登记对抗、船舶融资租赁与书面转让形式的要求"⟩,
         ⟨statuteText9, .relatedProvision, "第九条提供共有船舶的登记、登记对抗与登记状况查询权"⟩,
         ⟨statuteText10, .relatedProvision, "第十条提供建造中船舶所有权归属的约定优先与造船人归属规则"⟩]
      assumptions := ["船舶身份以 MaritimeBasic.isShip 为界，本模块不重复判断某物是否属于第三条的船舶",
        "GoodFaith 第三人的善意、是否经催告、合理期限是否经过、是否仍不支付租金、共有人数、约定是否明确均以 Bool 或枚举状态承载，属外部事实",
        "第七条四项权能是并列的构成要素，不是可替代的选择项",
        "第八条第一款登记与对抗分离：未登记不否定所有权变动在当事人之间的效力，只影响对善意第三人的对抗",
        "第八条第二款两项救济是同一触发条件下的选择关系，条文未规定同时行使或先后顺序",
        "第九条第二款三类查询主体作统一有权处理，条文未对三类主体设差别待遇",
        "第十条「约定不明确」与「没有约定」在归属结果上同一，但在输入中区分为两种状态"]
      externalFacts := ["某船舶是否属于 MaritimeBasic.isShip 意义上的船舶",
        "第三人是否为善意、所有权变动是否已经登记",
        "承租人是否经催告、催告后的合理期限是否经过（法律未定长度）、承租人是否仍不支付租金",
        "船舶是否由两个以上法人、非法人组织或者自然人共有，共有人数是多少",
        "查询人属于船舶权利人、利害关系人还是有关国家机关，其是否为依法查询",
        "建造中船舶的当事人是否存在所有权归属约定、约定是否明确、约定的归属主体是谁"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership
