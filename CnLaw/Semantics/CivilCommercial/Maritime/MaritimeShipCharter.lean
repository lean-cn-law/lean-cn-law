import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter — 船舶租用合同

来源：`corpus/maritime_law.md` 第六章「租船合同」（第一百二十七至一百六十三条，
2025-10-28 修订本，2026-05-01 施行）。本章四节：一般规定（第一百二十七、一百二十八条）、
航次租船合同（第一百二十九至一百三十七条）、定期租船合同（第一百三十八至一百五十二条）、
光船租赁合同（第一百五十三至一百六十三条），合计 37 条。

**本模块覆盖第一百二十七、一百二十八条与第一百三十八至一百六十三条，共 28 条**。
第一百二十九至一百三十七条的航次租船合同不重建：该节对当事人权利义务的主要补强是
第一百二十九条第二款援引第四章（已由 `MaritimeCargoCarriage` 与 `MaritimeCargoDocuments`
覆盖），第一百三十八至一百六十三条的定期与光船两节才是本批的新增结构。

## 一、定期租船与光船租赁的八项结构差异

两节不是同一制度的两个版本，而是责任分配相反的两个体系。本模块把差异落在八个数上，
逐项证明其不同（`time_versus_bareboat_differences`）：

1. **配员**：第一百三十八条「由出租人配备船员的船舶」；第一百五十三条「不配备船员的
   船舶」。`crewByOwner` 在定期为真、光船为假。
2. **占有**：光船条文写「由承租人占有、使用和营运」，定期条文只写「使用」。
   `chartererPossesses` 只在光船为真——这是文本口径，不是推论。
3. **保养维修**：第一百五十六条明文由光船承租人负责；定期无对应条款，第一百四十二条
   把「采取可能采取的合理措施使船舶状态尽快恢复」的义务放在出租人一侧。
   `maintenanceBearer` 在定期为出租人、光船为承租人。
4. **保险**：第一百五十七条要求光船承租人按约定船舶价值、以出租人同意的保险方式投保并
   负担保险费；定期节无保险条款。`insuranceBearer` 在光船为承租人、在定期为无。
5. **约定事项表**：第一百三十九条十四项含船速与燃料消耗（承租人关心船舶性能），
   第一百五十四条十六项含船舶检验、保养维修、船舶保险、合同解除时间与条件
   （承租人承担营运与维持）。两台 `termCount` 不同，差异项逐项证成。
6. **转租与转让**：第一百四十六条定期承租人可转租，只须及时通知；第一百五十九条光船
   承租人转让合同权利义务或光船转租须出租人**书面同意**。`transferRule` 两值相异。
7. **设定抵押权**：第一百六十条禁止出租人在光船租赁期间未经承租人书面同意设立抵押权；
   定期节无任何限制。`mortgageConsentRequired` 只在光船为真。
8. **欠租解除的宽限**：第一百四十九条定期承租人未按约定支付租金，出租人即有权解除；
   第一百六十一条光船承租人欠租须「连续超过七日」。`arrearsGraceDays` 为 0 与 7。

## 二、停租（off-hire）的规范属性：定期是法定补充性规则，光船不是

这是本批最需要说清的一点，条文本身只给了一个 24 小时门槛，属性要靠三处拼接：

- **第一百四十二条第二款**：船舶不符合约定的适航状态或者其他状态，不能正常营运连续满
  二十四小时的，对因此而损失的营运时间，承租人不付租金，但状态由承租人造成的除外。
  要件有两个：连续满 24 小时、非承租人原因；**不以出租人有过错为要件**。故停租是无过错
  救济，与第一款「采取可能采取的合理措施」的尽力义务各自独立：出租人已尽措施而船舶仍
  不适航的，第一款不违反（`persisting_unfitness_is_not_maintenance_breach`），第二款的
  停租权照样成立（`off_hire_is_fault_independent`）。
- **第一百二十八条**：本章关于出租人和承租人之间权利义务的规定，仅在租船合同没有约定
  或者没有不同约定时适用。故 24 小时规则是**补充性**的：一旦当事人另有不同约定即让位
  （`off_hire_is_a_default_rule`）。合起来是「法定的任意性规则」——无约定时法定成立，
  有不同约定时法定不适用，两种属性同时为真，不是二选一。
- **第一百六十二条**：准用清单是「第一百四十三条、第一百四十四条第一款、第一百五十一条
  和第一百五十二条」，**不含第一百四十二条**。故光船租赁没有 24 小时法定停租
  （`off_hire_rule_not_imported`）。光船下唯一的法定停租是第一百六十一条第二款：船舶
  灭失或者失踪的，租金自灭失或者得知其最后消息之日起停止支付，预付租金按比例退还
  （`bareboat_statutory_off_hire_only_on_loss`）。其余停租靠约定，仍受第一百二十八条约束。

准用清单的封闭性另有两处后果，本模块一并证成：第一百四十四条第二款（活动物、危险货物
须事先征得出租人同意）不在准用之列（`dangerous_cargo_consent_not_imported`），
第一百四十七条（所有权转让不影响合同）也不在准用之列
（`ownership_transfer_rule_not_imported`）。后者是本批发现的解释空白之一。

## 三、光船租赁与船舶担保物权的交叉

第一百五十八条第二款把扣押风险按致扣事由分配：因船舶所有权争议或者出租人所负债务致
船舶被扣押的，出租人应当保证承租人利益不受影响并赔偿损失；因承租人占有、使用、营运的
原因致出租人利益受影响或者受损的，承租人负责消除影响或者赔偿
（`arrest_burden_follows_cause`）。

光船租赁本身不改变船舶优先权、船舶留置权与船舶抵押权的受偿位次：本章没有任何调整顺位
的条款，第一百五十三条以下只是把占有与营运移转给承租人，不是所有权转让，故第二十五条
「优先权不因船舶所有权的转让而消灭」的例外也无从触发。模块复用
`MaritimeShipSecurity.securityRank`，证明「光租期间的受偿序」与「无光租时的受偿序」是
同一个函数（`bareboat_does_not_alter_security_order`、
`security_rank_independent_of_charter`）。同时把第一百五十条与第三十条切开：前者留置的是
「船上属于承租人的货物和财产以及转租船舶的收入」，不是船舶本身，故不进入
`securityRank` 的四类位次（`hire_lien_outside_security_ranking`）。

## 四、发现的解释空白（均登记为 `interpretiveGap`，不作立法缺陷）

1. **第一百四十条第二款的沉默后果**。出租人通知延误后，承租人「应当自接到通知时起四十
   八小时内」将解除或者继续租用的决定通知出租人；逾期不通知的后果条文未定。三种读法
   （解除权存续／视为继续租用／视为解除）对「能否解除」与「租金是否仍付」给相反答案
   （`silence_reading_gap`）。
2. **第一百四十二条第二款「其他状态」是否涵盖扣押**。定期节没有类似第一百五十八条的
   扣押分配条款，因出租人债务被扣押能否算「其他状态」进而停租，条文未明
   （`arrest_off_hire_readings_diverge`）；「连续满二十四小时」的起算点（故障发生时／
   通知时）同样未定，本模块按「不能正常营运的连续时长」建模。
3. **第一百五十二条市场租金率的确定时点**。超期用船期间「市场租金率高于合同约定的
   租金率的」按市场租金率支付，但市场租金率取还船日、航次结束日还是其他基准日未定，
   基准日不同结论不同（`market_rate_basis_diverges`）。
4. **第一百六十条违反所设抵押权的效力**。该条第二款只给赔偿责任，未定未经承租人书面
   同意设立的抵押权是无效还是有效而赔偿（`mortgage_without_consent_readings_diverge`）。
5. **光船租赁的登记**。本章第一百二十七至一百六十三条无任何登记条款
   （`chapter_six_mentions_registration` 对四节全为假）；第一百二十七条只要求书面形式，
   第八条只把登记对抗系于船舶所有权。故「未登记的光船租赁对第三人的效力」在本章内没有
   判据，须由船舶登记规则填补，两读（对抗要件说／行政管理说）结论相反
   （`bareboat_registration_readings_diverge`）。
6. **第一百四十八条扣除超过救助款项时的负担**。承租人可得「扣除救助费用、损失赔偿、
   船员应得部分以及其他费用后的救助款项的百分之五十」，扣除总额超过救助款项时余额为负，
   条文未定由谁负担（`excess_deduction_is_undetermined`）；本模块以截断为零的读法建模。

## 五、建模口径

1. 金额以「分」为单位的 `Nat`；比例保存为分子／分母，不做除法（复用
   `MaritimeCore.proRataNumerator` 的思想，本模块的退还与停租扣减均写成整数分子）。
2. 时间以整数序数记录：日用于「连续超过七日」与「二十四小时」的门槛，只比较先后。
3. 「安全港口」「谨慎处理」「合理措施」「经合理计算」等行为标准与事实认定不进入模型，
   属外部事实；条文只给出「违反后产生何种救济」时，该救济以布尔量驱动。
4. 第一百二十九至一百三十七条不建模；本章与第四章的竞合只在第一百二十八条的补充性上
   体现。
5. 「占有」「营运」在定期与光船之间的归属按文本口径记录（定期条文未写占有），不代替
   学理上关于定期租船占有归属的争论。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity

/-! ## 一、一般规定（第一百二十七、一百二十八条） -/

/-- 第一百二十七条第一款：本法规定的租船合同包括航次租船合同、定期租船合同和光船租赁合同。 -/
@[legal_auxiliary "第一百二十七条三类租船合同的枚举，本身不作出法律判断"]
inductive CharterKind where
  /-- 航次租船合同（第一百二十九至一百三十七条）。 -/
  | voyage
  /-- 定期租船合同（第一百三十八至一百五十二条）。 -/
  | time
  /-- 光船租赁合同（第一百五十三至一百六十三条）。 -/
  | bareboat
  deriving DecidableEq, Repr

/-- 第六章四节的枚举，用于登记各节的条号区间与覆盖范围。 -/
@[legal_auxiliary "第六章四节的枚举，本身不作出法律判断"]
inductive CharterSection where
  /-- 第一节 一般规定（第一百二十七、一百二十八条）。 -/
  | general
  /-- 第二节 航次租船合同（第一百二十九至一百三十七条）。 -/
  | voyage
  /-- 第三节 定期租船合同（第一百三十八至一百五十二条）。 -/
  | time
  /-- 第四节 光船租赁合同（第一百五十三至一百六十三条）。 -/
  | bareboat
  deriving DecidableEq, Repr

/-- 各节的条数：一般 2、航次 9、定期 15、光船 11。 -/
@[legal_model]
def sectionArticleCount : CharterSection → Nat
  | .general => 2
  | .voyage => 9
  | .time => 15
  | .bareboat => 11

/-- 第六章合计 37 条：四节条数之和。 -/
theorem chapter_six_has_37_articles :
    sectionArticleCount .general + sectionArticleCount .voyage +
      sectionArticleCount .time + sectionArticleCount .bareboat = 37 := by
  decide

/-- 本模块覆盖的节：一般规定、定期租船、光船租赁；航次租船不在本批。 -/
@[legal_model]
def coveredByThisBatch : CharterSection → Bool
  | .general => true
  | .voyage => false
  | .time => true
  | .bareboat => true

/-- 本模块覆盖 28 条：2 + 15 + 11。 -/
theorem covered_articles_total :
    sectionArticleCount .general + sectionArticleCount .time +
      sectionArticleCount .bareboat = 28 := by
  decide

/-- 航次租船节不在本批覆盖范围：其补强条款援引第四章，已由该章模块建模。 -/
theorem voyage_section_deferred : coveredByThisBatch .voyage = false := rfl

/-- 第一百二十七条第二款：租船合同应当采用书面形式订立。 -/
@[legal_model]
def charterFormOk (written : Bool) : Bool := written

/-- 口头订立的租船合同不满足第一百二十七条第二款的形式要件。 -/
theorem oral_charter_fails_form : charterFormOk false = false := rfl

/-- 书面订立的租船合同满足形式要件。 -/
theorem written_charter_satisfies_form : charterFormOk true = true := rfl

/-- 书面形式要求对三类租船合同一律适用，第一百二十七条未设例外。 -/
@[legal_model]
def writingRequired (_k : CharterKind) : Bool := true

/-- 三类租船合同都要求书面形式：逐一展开即真。 -/
theorem all_three_kinds_need_writing (k : CharterKind) : writingRequired k = true := by
  cases k <;> rfl

/-- 第一百二十八条：本章规定仅在租船合同没有约定或者没有不同约定时适用。

`chapterRuleEffective` 把「法定结论」与「另有不同约定」两件事分开：只有后者为假时，
前者才生效。 -/
@[legal_model]
def chapterRuleEffective (statutoryConclusion agreedDifferent : Bool) : Bool :=
  statutoryConclusion && !agreedDifferent

/-- **第一百二十八条的补充性**：只要当事人另有不同约定，本章的法定结论就不适用。 -/
theorem chapter_rules_are_default_only (c : Bool) : chapterRuleEffective c true = false := by
  simp [chapterRuleEffective]

/-- 没有不同约定时，法定结论原样生效：补充性不等于被架空。 -/
theorem default_rule_applies_without_agreement (c : Bool) :
    chapterRuleEffective c false = c := by
  simp [chapterRuleEffective]

/-- 第六章内唯一的无效条款形态：第一百二十九条第三款（航次租船违反第四十八条、
第五十条的条款无效）。 -/
@[legal_auxiliary "第六章无效条款的枚举，本身不作出法律判断"]
inductive VoidClause where
  /-- 航次租船合同违反第四十八条、第五十条的条款。 -/
  | voyageAgainst48And50
  deriving DecidableEq, Repr

/-- 第六章的无效条款清单。 -/
@[legal_model]
def voidClauses : List VoidClause := [.voyageAgainst48And50]

/-- 无效条款所属的节。 -/
@[legal_model]
def voidClauseSection : VoidClause → CharterSection
  | .voyageAgainst48And50 => .voyage

/-- 第六章只列了一项无效条款。 -/
theorem chapter_six_has_one_void_clause : voidClauses.length = 1 := rfl

/-- 定期租船节与光船租赁节没有无效条款：无效条款只出现在航次租船节。

这是对第一百二十九条第三款的枚举结果，不是从第一百二十八条推出的结论；两者的区别是
「补充性」与「强制性」的区别，本模块不强合并。 -/
theorem no_void_clause_in_time_or_bareboat :
    voidClauses.filter (fun c => decide (voidClauseSection c = .time)) = [] ∧
      voidClauses.filter (fun c => decide (voidClauseSection c = .bareboat)) = [] := by
  simp [voidClauses, voidClauseSection]

/-! ## 二、定期租船与光船租赁的对照骨架 -/

/-- 两个租船体系的枚举：定期租船与光船租赁。航次租船不在本批，故不进入对照。 -/
@[legal_auxiliary "定期租船与光船租赁两个体系，用于对照建模，本身不作出法律判断"]
inductive HireRegime where
  /-- 定期租船合同（第三节）。 -/
  | time
  /-- 光船租赁合同（第四节）。 -/
  | bareboat
  deriving DecidableEq, Repr

/-- 义务承担主体的枚举。 -/
@[legal_auxiliary "义务承担主体的枚举，本身不作出法律判断"]
inductive Party where
  /-- 出租人。 -/
  | owner
  /-- 承租人。 -/
  | charterer
  deriving DecidableEq, Repr

/-- 配员归属：第一百三十八条「由出租人配备船员的船舶」为真，第一百五十三条「不配备
船员的船舶」为假。 -/
@[legal_model]
def crewByOwner : HireRegime → Bool
  | .time => true
  | .bareboat => false

/-- 占有的明文归属：第一百五十三条写「由承租人占有、使用和营运」，第一百三十八条只写
「使用」。此处按文本口径记录，不代替学理上关于定期租船占有归属的争论。 -/
@[legal_model]
def chartererPossesses : HireRegime → Bool
  | .time => false
  | .bareboat => true

/-- 保养维修义务的归属：第一百五十六条在光船为承租人；定期无对应条款，第一百四十二条
把恢复船舶状态的义务放在出租人一侧。 -/
@[legal_model]
def maintenanceBearer : HireRegime → Party
  | .time => .owner
  | .bareboat => .charterer

/-- 保险义务的归属：第一百五十七条在光船为承租人并负担保险费；定期节无保险条款。 -/
@[legal_model]
def insuranceBearer : HireRegime → Option Party
  | .time => none
  | .bareboat => some .charterer

/-- 法定停租规则的存在性：定期有第一百四十二条第二款的二十四小时规则；光船因
第一百六十二条未准用该条而没有。 -/
@[legal_model]
def offHireStatutory : HireRegime → Bool
  | .time => true
  | .bareboat => false

/-- 定期租船由出租人配员。 -/
theorem time_charter_has_owner_crew : crewByOwner .time = true := rfl

/-- 光船租赁不配备船员。 -/
theorem bareboat_has_no_owner_crew : crewByOwner .bareboat = false := rfl

/-- 配员归属在两个体系下相反。 -/
theorem crew_allocation_differs : crewByOwner .time ≠ crewByOwner .bareboat := by
  decide

/-- 占有的明文只在光船条文出现。 -/
theorem possession_only_stated_for_bareboat :
    chartererPossesses .time = false ∧ chartererPossesses .bareboat = true := ⟨rfl, rfl⟩

/-- 保养维修义务在两个体系下落在相反主体。 -/
theorem maintenance_allocation_differs :
    maintenanceBearer .time ≠ maintenanceBearer .bareboat := by
  decide

/-- 定期租船的保养维修义务在出租人一侧。 -/
theorem time_charter_maintenance_on_owner : maintenanceBearer .time = .owner := rfl

/-- 光船租赁的保养维修义务在承租人一侧。 -/
theorem bareboat_maintenance_on_charterer : maintenanceBearer .bareboat = .charterer := rfl

/-- 保险义务只在光船节出现，且落在承租人一侧。 -/
theorem insurance_only_in_bareboat :
    insuranceBearer .time = none ∧ insuranceBearer .bareboat = some .charterer := ⟨rfl, rfl⟩

/-- 二十四小时法定停租规则只存在于定期租船。 -/
theorem off_hire_statutory_only_in_time_charter :
    offHireStatutory .time = true ∧ offHireStatutory .bareboat = false := ⟨rfl, rfl⟩

/-! ## 三、定期租船合同（第一百三十八至一百五十二条） -/

/-- 第一百三十八条：定期租船合同是出租人向承租人提供由出租人配备船员的船舶，由承租人
在约定期间内按约定用途使用并支付租金的合同。 -/
@[legal_model]
def timeCharterOk (ownerCrewed fixedPeriod agreedPurpose hirePaid : Bool) : Bool :=
  ownerCrewed && fixedPeriod && agreedPurpose && hirePaid

/-- 未由出租人配员的合同不是定期租船合同（那是光船租赁的形态）。 -/
theorem time_charter_requires_owner_crew (a b c : Bool) :
    timeCharterOk false a b c = false := by
  simp [timeCharterOk]

/-- 定期租船的构成要件是配员、约定期限、约定用途、支付租金四项同时具备。 -/
theorem time_charter_requires_all_four (a b c d : Bool) :
    timeCharterOk a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  simp [timeCharterOk, Bool.and_eq_true, and_assoc]

/-! ### 约定事项表（第一百三十九条与第一百五十四条） -/

/-- 第一百三十九条与第一百五十四条两份事项表的并集枚举。 -/
@[legal_auxiliary "定期与光船两份约定事项表的并集枚举，本身不作出法律判断"]
inductive CharterTerm where
  /-- 出租人和承租人的名称。 -/
  | partyName
  /-- 船名。 -/
  | shipName
  /-- 船籍。 -/
  | nationality
  /-- 船级。 -/
  | shipClass
  /-- 吨位。 -/
  | tonnage
  /-- 容积。 -/
  | capacity
  /-- 船速（仅第一百三十九条）。 -/
  | speed
  /-- 燃料消耗（仅第一百三十九条）。 -/
  | fuelConsumption
  /-- 航区。 -/
  | tradingLimits
  /-- 用途。 -/
  | purpose
  /-- 租船期间。 -/
  | period
  /-- 交船和还船的时间和地点以及条件。 -/
  | deliveryRedelivery
  /-- 租金及其支付。 -/
  | hire
  /-- 船舶检验（仅第一百五十四条）。 -/
  | shipInspection
  /-- 船舶的保养维修（仅第一百五十四条）。 -/
  | maintenance
  /-- 船舶保险（仅第一百五十四条）。 -/
  | insurance
  /-- 合同解除的时间和条件（仅第一百五十四条）。 -/
  | termination
  /-- 其他有关事项。 -/
  | other
  deriving DecidableEq, Repr

/-- 事项表的目录载体，供计数与逐项比较使用。 -/
@[legal_auxiliary "事项表目录的载体，本身不作出法律判断"]
def allCharterTerms : List CharterTerm :=
  [.partyName, .shipName, .nationality, .shipClass, .tonnage, .capacity, .speed,
   .fuelConsumption, .tradingLimits, .purpose, .period, .deliveryRedelivery, .hire,
   .shipInspection, .maintenance, .insurance, .termination, .other]

/-- 某一事项是否列入该体系的约定事项表。 -/
@[legal_model]
def termListed : HireRegime → CharterTerm → Bool
  | .time, t =>
    match t with
    | .partyName | .shipName | .nationality | .shipClass | .tonnage | .capacity
    | .speed | .fuelConsumption | .tradingLimits | .purpose | .period
    | .deliveryRedelivery | .hire | .other => true
    | .shipInspection | .maintenance | .insurance | .termination => false
  | .bareboat, t =>
    match t with
    | .partyName | .shipName | .nationality | .shipClass | .tonnage | .capacity
    | .tradingLimits | .purpose | .period | .deliveryRedelivery | .hire
    | .shipInspection | .maintenance | .insurance | .termination | .other => true
    | .speed | .fuelConsumption => false

/-- 该体系约定事项表的项数。 -/
@[legal_model]
def termCount (r : HireRegime) : Nat :=
  (allCharterTerms.filter (fun t => termListed r t)).length

/-- 第一百三十九条十四项。 -/
theorem time_charter_term_count : termCount .time = 14 := by
  decide

/-- 第一百五十四条十六项。 -/
theorem bareboat_term_count : termCount .bareboat = 16 := by
  decide

/-- 船速与燃料消耗只出现在定期租船的事项表：承租人关心船舶性能。 -/
theorem speed_and_fuel_only_in_time :
    termListed .time .speed = true ∧ termListed .bareboat .speed = false ∧
      termListed .time .fuelConsumption = true ∧
        termListed .bareboat .fuelConsumption = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 船舶检验、保养维修、保险、合同解除条件只出现在光船租赁的事项表：承租人承担维持义务。 -/
theorem inspection_maintenance_insurance_termination_only_in_bareboat :
    termListed .bareboat .shipInspection = true ∧ termListed .time .shipInspection = false ∧
      termListed .bareboat .maintenance = true ∧ termListed .time .maintenance = false ∧
        termListed .bareboat .insurance = true ∧ termListed .time .insurance = false ∧
          termListed .bareboat .termination = true ∧ termListed .time .termination = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 租金及其支付是两份事项表的共同项。 -/
theorem hire_is_common_term :
    termListed .time .hire = true ∧ termListed .bareboat .hire = true := ⟨rfl, rfl⟩

/-- 两份事项表的项数不同：十四与十六。 -/
theorem term_lists_differ : termCount .time ≠ termCount .bareboat := by
  decide

/-! ### 交船时间与四十八小时决定通知（第一百四十条） -/

/-- 第一百四十条第一款：出租人应当按约定时间交付船舶。 -/
@[legal_model]
def deliveredByDeadline (deadline actual : Nat) : Bool := decide (actual ≤ deadline)

/-- 逾约定时间交船即违反第一百四十条第一款。 -/
theorem late_delivery_breaches (d a : Nat) (h : d < a) :
    deliveredByDeadline d a = false := by
  unfold deliveredByDeadline
  exact decide_eq_false (Nat.not_le.mpr h)

/-- 在第一款下，迟延交船使承租人取得解除权。 -/
@[legal_model]
def mayTerminateOnLateDelivery (late : Bool) : Bool := late

/-- 迟延交船即产生解除权，条文未要求先催告。 -/
theorem late_delivery_gives_termination_right : mayTerminateOnLateDelivery true = true := rfl

/-- 第一百四十条第二款：承租人自接到通知时起四十八小时内作出决定。

复用 `MaritimeCore.hoursElapsed`，以小时为单位的闭区间口径。 -/
@[legal_model]
def decisionWindowRespected (noticeHour decisionHour : Nat) : Bool :=
  decide (decisionHour ≤ noticeHour + 48)

/-- 第四十八小时仍在期间内。 -/
theorem within_48_hours_respected : decisionWindowRespected 0 48 = true := by
  decide

/-- 第四十九小时已逾期。 -/
theorem beyond_48_hours_not_respected : decisionWindowRespected 0 49 = false := by
  decide

/-- 期间判据展开：在四十八小时内当且仅当决定不迟于通知后第四十八小时。

此处不用 `MaritimeCore.hoursElapsed`：该函数表达「已届满」（单调，届满后恒真），
而第一百四十条第二款要的是「是否在期间内」，两者在届满日当日重合、其后分岔。 -/
theorem decision_window_iff (n d : Nat) :
    decisionWindowRespected n d = true ↔ d ≤ n + 48 := by
  unfold decisionWindowRespected
  exact decide_eq_true_iff

/-- 第一百四十条第二款对四十八小时届满后仍未通知的后果未作规定。

此处并列三种读法，供登记解释空白使用。 -/
@[legal_auxiliary "第一百四十条第二款沉默后果的三种读法，本身不作出法律判断"]
inductive SilenceReading where
  /-- 解除权不因逾期而消灭，仍可解除。 -/
  | rightSurvives
  /-- 视为承租人选择继续租用，解除权消灭。 -/
  | deemedContinuation
  /-- 视为承租人选择解除，合同溯及解除。 -/
  | deemedTermination
  deriving DecidableEq, Repr

/-- 逾期未通知时承租人是否仍可解除。 -/
@[legal_model]
def mayStillTerminateOnSilence : SilenceReading → Bool
  | .rightSurvives => true
  | .deemedContinuation => false
  | .deemedTermination => true

/-- 逾期未通知时租金是否仍应支付。 -/
@[legal_model]
def hireStillDueOnSilence : SilenceReading → Bool
  | .rightSurvives => false
  | .deemedContinuation => true
  | .deemedTermination => false

/-- **解释空白（`interpretiveGap`）**：同一沉默事实在「解除权存续」与「视为继续租用」
两读下，对「能否解除」与「租金是否仍付」给出相反答案；条文未选其一。 -/
theorem silence_reading_gap :
    mayStillTerminateOnSilence .rightSurvives ≠
        mayStillTerminateOnSilence .deemedContinuation ∧
      hireStillDueOnSilence .rightSurvives ≠ hireStillDueOnSilence .deemedContinuation := by
  decide

/-! ### 交付时的适航义务与租期内的状态维持（第一百四十一、一百四十二条） -/

/-- 义务强度的枚举：谨慎处理、尽力措施、严格结果。 -/
@[legal_auxiliary "义务强度的枚举，本身不作出法律判断"]
inductive DutyShape where
  /-- 谨慎处理（due diligence）。 -/
  | dueDiligence
  /-- 采取可能采取的合理措施（best efforts）。 -/
  | bestEfforts
  /-- 保证结果（strict result）。 -/
  | strictResult
  deriving DecidableEq, Repr

/-- 第一百四十一条第一款：交付时的义务是「谨慎处理」，不是结果保证。 -/
@[legal_model]
def deliveryDutyShape : DutyShape := .dueDiligence

/-- 第一百四十二条第一款：租期内的义务是「采取可能采取的合理措施」，强于不作为、
弱于结果保证。 -/
@[legal_model]
def maintenanceDutyShape : DutyShape := .bestEfforts

/-- 第一百四十一条：交付时须谨慎处理使船舶适航，且适于约定用途。 -/
@[legal_model]
def deliverySeaworthinessOk (dueDiligence seaworthy fitPurpose : Bool) : Bool :=
  dueDiligence && seaworthy && fitPurpose

/-- 缺谨慎处理即违反交付义务，即使船舶事实上适航。 -/
theorem delivery_requires_due_diligence (s f : Bool) :
    deliverySeaworthinessOk false s f = false := by
  simp [deliverySeaworthinessOk]

/-- 交付时不适航即违反交付义务。 -/
theorem delivery_requires_seaworthiness (d f : Bool) :
    deliverySeaworthinessOk d false f = false := by
  simp [deliverySeaworthinessOk]

/-- 交付时不适于约定用途亦违反交付义务：第一百四十一条第二句是独立要件。 -/
theorem delivery_requires_fitness_for_purpose (d s : Bool) :
    deliverySeaworthinessOk d s false = false := by
  simp [deliverySeaworthinessOk]

/-- 第一百四十一条第二款：违反交付义务的救济是解除合同与赔偿损失。 -/
@[legal_model]
def deliveryBreachRemedy (breach : Bool) : Bool × Bool := (breach, breach)

/-- 违反交付义务同时产生解除权与赔偿请求权，两项之间不互相排斥。 -/
theorem delivery_breach_gives_termination_and_damages :
    deliveryBreachRemedy true = (true, true) := rfl

/-- 第一百四十二条第一款：违约以「未采取可能采取的合理措施」为要件，不以结果不适航
为要件。 -/
@[legal_model]
def maintenanceBreached (reasonableMeasuresTaken : Bool) : Bool := !reasonableMeasuresTaken

/-- 出租人已采取合理措施而船舶仍不适航的，第一款未被违反。 -/
theorem persisting_unfitness_is_not_maintenance_breach : maintenanceBreached true = false := rfl

/-- 未采取合理措施即违反第一款。 -/
theorem only_failure_to_take_measures_breaches : maintenanceBreached false = true := rfl

/-- 第一百四十二条第二款：船舶不符合约定状态不能正常营运连续满二十四小时的，损失的
营运时间不付租金，但状态由承租人造成的除外。 -/
@[legal_model]
def offHire (continuousHours : Nat) (causeByCharterer : Bool) : Bool :=
  decide (24 ≤ continuousHours) && !causeByCharterer

/-- **二十四小时门槛的双面**：二十三小时不停租，二十四小时停租——「连续满二十四小时」
含二十四小时本身。 -/
theorem off_hire_needs_full_24_hours :
    offHire 23 false = false ∧ offHire 24 false = true := by
  decide

/-- 状态由承租人造成的，不停租。 -/
theorem off_hire_excluded_by_charterer_cause (h : Nat) : offHire h true = false := by
  simp [offHire]

/-- 停租事实对营运时长单调：一旦成立，更长的连续时长同样成立。 -/
theorem off_hire_hours_monotone {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) (hc : Bool)
    (held : offHire h₁ hc = true) : offHire h₂ hc = true := by
  unfold offHire at held ⊢
  rw [Bool.and_eq_true] at held ⊢
  obtain ⟨h24, hno⟩ := held
  refine ⟨?_, hno⟩
  rw [decide_eq_true_iff] at h24 ⊢
  omega

/-- **停租不以出租人有过错为要件**：承租人原因之外，只要连续满二十四小时即停租。 -/
theorem off_hire_is_fault_independent (h : Nat) :
    offHire h false = decide (24 ≤ h) := by
  simp [offHire]

/-- 停租期间被免除的租金：租金率乘以停租小时数。 -/
@[legal_model]
def offHireDeductionFen (hireRateFenPerHour offHours : Nat) : Nat :=
  hireRateFenPerHour * offHours

/-- 停租后应付的租金：总小时数减去停租小时数再乘以租金率。 -/
@[legal_model]
def hireDueFen (totalHours offHours hireRateFenPerHour : Nat) : Nat :=
  (totalHours - offHours) * hireRateFenPerHour

/-- **停租只免除「因此而损失的营运时间」的租金**：应付租金与免除额之和恰为按总时长
计算的租金，条文未把停租读成全额免租。 -/
theorem off_hire_deduction_conserves_total {t o r : Nat} (h : o ≤ t) :
    hireDueFen t o r + offHireDeductionFen r o = t * r := by
  unfold hireDueFen offHireDeductionFen
  rw [Nat.sub_mul, Nat.mul_comm r o, Nat.sub_add_cancel (Nat.mul_le_mul_right r h)]

/-- 停租时长严格短于总时长且租金率为正时，应付租金仍为正：停租是部分免除。 -/
theorem off_hire_is_partial_not_full_waiver {t o r : Nat} (hr : 0 < r) (h : o < t) :
    0 < hireDueFen t o r := by
  unfold hireDueFen
  exact Nat.mul_pos (Nat.sub_pos_of_lt h) hr

/-- 第一百二十八条下的停租效力：法定结论只在没有不同约定时成立。 -/
@[legal_model]
def offHireEffective (applies : Bool) (agreedDifferent : Bool) : Bool :=
  chapterRuleEffective applies agreedDifferent

/-- **停租是法定的任意性规则**：无不同约定时法定成立，有不同约定时法定不适用。 -/
theorem off_hire_is_a_default_rule :
    offHireEffective true false = true ∧ offHireEffective true true = false := ⟨rfl, rfl⟩

/-! ### 航区与货物（第一百四十三、一百四十四条） -/

/-- 第一百四十三条第一款：承租人应保证船舶在约定航区内的安全港口或者地点之间从事约定
的海上运输。 -/
@[legal_model]
def tradingOk (safePorts withinAgreedRange : Bool) : Bool :=
  safePorts && withinAgreedRange

/-- 使用不安全港口即违反第一百四十三条第一款。 -/
theorem unsafe_port_breaches_warranty (w : Bool) : tradingOk false w = false := by
  simp [tradingOk]

/-- 第一百四十三条第二款：违反的救济是解除合同与赔偿损失。 -/
@[legal_model]
def unsafePortRemedies (breach : Bool) : Bool × Bool := (breach, breach)

/-- 航区违约同时产生解除权与赔偿请求权。 -/
theorem unsafe_port_gives_termination_and_damages :
    unsafePortRemedies true = (true, true) := rfl

/-- 第一百四十四条第一款：承租人应保证船舶用于运输约定的合法货物。 -/
@[legal_model]
def lawfulCargoOnly (lawful : Bool) : Bool := lawful


/-- 第一百四十四条第二款：运输活动物或者危险货物，应当事先征得出租人同意。 -/
@[legal_model]
def specialCargoNeedConsent (special consented : Bool) : Bool :=
  !special || consented

/-- 活动物与危险货物未经同意即不得运输。 -/
theorem dangerous_or_live_cargo_requires_consent :
    specialCargoNeedConsent true false = false ∧
      specialCargoNeedConsent true true = true := ⟨rfl, rfl⟩

/-- 非活动物、非危险货物无须事先同意。 -/
theorem ordinary_cargo_consent_free : specialCargoNeedConsent false false = true := rfl

/-- 第一百四十四条两款合成的一项判断：货物须合法，且特殊货物须事先同意。 -/
@[legal_model]
def cargoAcceptable (lawful special consented : Bool) : Bool :=
  lawful && specialCargoNeedConsent special consented

/-- 非法货物不因取得同意而变得可运。 -/
theorem unlawful_cargo_never_acceptable : cargoAcceptable false false true = false := by
  decide

/-- 合法但属活动物、危险货物而未取得同意的，仍不可运。 -/
theorem special_cargo_needs_consent_too : cargoAcceptable true true false = false := by
  decide

/-- 两项要件同时满足时货物可运。 -/
theorem cargo_acceptable_when_both_met : cargoAcceptable true true true = true := by
  decide

/-! ### 船长指示、转租、所有权转让与救助款项（第一百四十五至一百四十八条） -/

/-- 第一百四十五条：承租人有权就船舶的营运向船长发出指示，但不得违反定期租船合同。 -/
@[legal_model]
def instructionValid (withinCharter : Bool) : Bool := withinCharter

/-- 违反定期租船合同的指示无效。 -/
theorem instruction_bounded_by_charter : instructionValid false = false := rfl

/-- 第一百四十六条：承租人可以将租用的船舶转租，但应当及时通知出租人。转租不以出租人
同意为条件。 -/
@[legal_model]
def timeSubleaseAllowed (_notified : Bool) : Bool := true

/-- 及时通知是独立义务，不构成转租的许可要件。 -/
@[legal_model]
def subleaseNoticeDuty : Bool := true

/-- 未通知也不影响转租本身的效力：通知义务与转租许可是两件事。 -/
theorem sublease_does_not_need_consent : timeSubleaseAllowed false = true := rfl

/-- 及时通知是承租人的义务。 -/
theorem sublease_notice_is_a_duty : subleaseNoticeDuty = true := rfl

/-- 转租与转让的两种规则形态：仅须通知、须书面同意。 -/
@[legal_auxiliary "转租与转让的两种规则形态，本身不作出法律判断"]
inductive TransferRule where
  /-- 仅须及时通知（第一百四十六条）。 -/
  | noticeOnly
  /-- 须出租人书面同意（第一百五十九条）。 -/
  | writtenConsent
  deriving DecidableEq, Repr

/-- 各体系的转租、转让规则形态。 -/
@[legal_model]
def transferRule : HireRegime → TransferRule
  | .time => .noticeOnly
  | .bareboat => .writtenConsent

/-- 在给定规则形态与事实下，转租或者转让是否被允许。 -/
@[legal_model]
def transferAllowed (r : TransferRule) (consented _notified : Bool) : Bool :=
  match r with
  | .noticeOnly => true
  | .writtenConsent => consented

/-- **转租制度在两种租船下不同**：定期无须同意（仅通知），光船须书面同意。 -/
theorem transfer_regimes_differ :
    transferRule .time ≠ transferRule .bareboat ∧
      transferAllowed .writtenConsent false false = false ∧
        transferAllowed .noticeOnly false true = true := by
  decide

/-- 第一百四十七条：船舶所有人转让已经租出的船舶的所有权，定期租船合同约定的权利义务
不受影响。 -/
@[legal_model]
def charterSurvivesOwnershipTransfer (_transferred : Bool) : Bool := true

/-- 所有权转让是承租人的通知事项，不是合同的存续条件。 -/
@[legal_model]
def transferNoticeDuty : Bool := true

/-- 所有权转让不终止定期租船合同（买卖不破租赁）。 -/
theorem ownership_transfer_does_not_terminate (b : Bool) :
    charterSurvivesOwnershipTransfer b = true := by
  cases b <;> rfl

/-- 转让后由受让人与承租人继续履行。 -/
@[legal_model]
def performingOwnerIsAssignee : Bool := true

/-- 原合同由受让人和承租人继续履行。 -/
theorem assignee_performs_after_transfer : performingOwnerIsAssignee = true := rfl

/-- 第一百四十八条：船舶进行海难救助的，承租人有权获得扣除救助费用、损失赔偿、船员
应得部分以及其他费用后的救助款项的百分之五十。 -/
@[legal_model]
def salvageShareNumerator (award : Nat) (d₁ d₂ d₃ d₄ : Nat) : Nat :=
  award - d₁ - d₂ - d₃ - d₄

/-- 承租人的救助款份额：扣除后的余额的百分之五十，保存为整数除法以显性化取整。 -/
@[legal_model]
def salvageShare (award : Nat) (d₁ d₂ d₃ d₄ : Nat) : Nat :=
  salvageShareNumerator award d₁ d₂ d₃ d₄ / 2

/-- 份额的计算式与分子式一致，未引入其他扣减。 -/
theorem salvage_share_is_half (a d₁ d₂ d₃ d₄ : Nat) :
    salvageShare a d₁ d₂ d₃ d₄ = salvageShareNumerator a d₁ d₂ d₃ d₄ / 2 := rfl

/-- 四项扣除的先后顺序不影响余额：条文列举顺序只是条目，不是扣减次序。 -/
theorem deduction_order_irrelevant (a d₁ d₂ : Nat) :
    salvageShareNumerator a d₁ d₂ 0 0 = salvageShareNumerator a d₂ d₁ 0 0 := by
  unfold salvageShareNumerator
  omega

/-- 救助款项越高，承租人份额越高（扣除额固定时单调不减）。 -/
theorem salvage_share_monotone {a₁ a₂ : Nat} (h : a₁ ≤ a₂) (d₁ d₂ d₃ d₄ : Nat) :
    salvageShareNumerator a₁ d₁ d₂ d₃ d₄ ≤ salvageShareNumerator a₂ d₁ d₂ d₃ d₄ := by
  unfold salvageShareNumerator
  omega

/-- 扣除额用尽救助款项时，承租人份额为零。 -/
theorem salvage_share_zero_when_deductions_exhaust (a d₁ d₂ d₃ d₄ : Nat)
    (h : a ≤ d₁ + d₂ + d₃ + d₄) : salvageShare a d₁ d₂ d₃ d₄ = 0 := by
  unfold salvageShare salvageShareNumerator
  have hz : a - d₁ - d₂ - d₃ - d₄ = 0 := by omega
  rw [hz, Nat.zero_div]

/-- 扣除总额超过救助款项的部分。 -/
@[legal_model]
def excessDeduction (award : Nat) (d₁ d₂ d₃ d₄ : Nat) : Nat :=
  d₁ + d₂ + d₃ + d₄ - award

/-- **解释空白（`interpretiveGap`）**：扣除总额超过救助款项时，截断读法把余额记为零、
超过部分无人负担（`salvageShare = 0` 且 `excessDeduction > 0`）；条文未定该超过部分
由谁承担，也未定承租人是否分担。 -/
theorem excess_deduction_is_undetermined (a d₁ d₂ d₃ d₄ : Nat)
    (h : a < d₁ + d₂ + d₃ + d₄) :
    salvageShare a d₁ d₂ d₃ d₄ = 0 ∧ 0 < excessDeduction a d₁ d₂ d₃ d₄ := by
  refine ⟨?_, ?_⟩
  · exact salvage_share_zero_when_deductions_exhaust a d₁ d₂ d₃ d₄ (Nat.le_of_lt h)
  · unfold excessDeduction
    omega

/-! ### 欠租解除与留置权（第一百四十九、一百五十条） -/

/-- 第一百四十九条：承租人未按约定支付租金的，出租人有权解除合同并请求赔偿。 -/
@[legal_model]
def timeArrearsTermination (unpaidAgreed : Bool) : Bool := unpaidAgreed

/-- 定期租船的欠租解除不设宽限期：未按约定支付即产生解除权。 -/
theorem time_charter_termination_without_grace :
    timeArrearsTermination true = true := rfl

/-- 两个体系的宽限天数：定期 0，光船 7（第一百六十一条的「连续超过七日」）。 -/
@[legal_model]
def arrearsGraceDays : HireRegime → Nat
  | .time => 0
  | .bareboat => 7

/-- **同样的欠租事实在两个体系下产生不同的时间后果**：定期立刻解除，光船须连续欠租。 -/
theorem same_default_different_grace :
    arrearsGraceDays .time = 0 ∧ arrearsGraceDays .bareboat = 7 := ⟨rfl, rfl⟩

/-- 第一百五十条留置标的的枚举。 -/
@[legal_auxiliary "第一百五十条留置标的的枚举，本身不作出法律判断"]
inductive LienTarget where
  /-- 船上属于承租人的货物。 -/
  | chartererCargo
  /-- 船上属于承租人的财产。 -/
  | chartererProperty
  /-- 转租船舶的收入。 -/
  | subHireIncome
  /-- 船上属于出租人的财产。 -/
  | ownerProperty
  /-- 船上属于第三人的货物。 -/
  | thirdPartyCargo
  /-- 船舶本身。 -/
  | theShip
  deriving DecidableEq, Repr

/-- 第一百五十条的留置范围。 -/
@[legal_model]
def hireLienCovers : LienTarget → Bool
  | .chartererCargo => true
  | .chartererProperty => true
  | .subHireIncome => true
  | .ownerProperty => false
  | .thirdPartyCargo => false
  | .theShip => false

/-- 留置范围覆盖货物、财产与转租收入三项。 -/
theorem hire_lien_covers_three_targets :
    hireLienCovers .chartererCargo = true ∧
      hireLienCovers .chartererProperty = true ∧
        hireLienCovers .subHireIncome = true := ⟨rfl, rfl, rfl⟩

/-- 非承租人所有的货物不在留置范围：条文限定「属于承租人的」。 -/
theorem hire_lien_excludes_third_party_cargo :
    hireLienCovers .thirdPartyCargo = false := rfl

/-- 出租人自己的财产不在留置范围。 -/
theorem hire_lien_excludes_owner_property : hireLienCovers .ownerProperty = false := rfl

/-- 第一百五十条不留置船舶本身，与第三十条的船舶留置权标的不同。 -/
theorem hire_lien_is_not_ship_lien : hireLienCovers .theShip = false := rfl

/-- **与船舶物权模块的交叉**：第一百五十条的留置权不进入 `securityRank` 的四类位次，
因为其标的是船上属于承租人的货物、财产与转租收入，不是船舶。 -/
theorem hire_lien_outside_security_ranking :
    hireLienCovers .theShip = false ∧ securityRank .shipLien = 1 := ⟨rfl, rfl⟩

/-! ### 还船状态与最后航次（第一百五十一、一百五十二条） -/

/-- 第一百五十一条第一款：还船时应具有与交船时相同的良好状态，自然磨损除外。 -/
@[legal_model]
def redeliveryStateOk (wear naturalWear : Nat) : Bool := decide (wear ≤ naturalWear)

/-- 自然磨损范围内不构成违约。 -/
theorem natural_wear_excluded (w : Nat) : redeliveryStateOk w w = true := by
  unfold redeliveryStateOk
  exact decide_eq_true (Nat.le_refl w)

/-- 超出自然磨损即违反还船状态义务。 -/
theorem excessive_wear_breaches (w n : Nat) (h : n < w) :
    redeliveryStateOk w n = false := by
  unfold redeliveryStateOk
  exact decide_eq_false (Nat.not_le.mpr h)

/-- 第一百五十一条第二款：未保持状态的，承租人负责修复「或者」给予赔偿。 -/
@[legal_model]
def redeliveryRepairOrCompensate (repair compensate : Bool) : Bool :=
  repair || compensate

/-- 修复与赔偿是选择关系，两项择一即满足。 -/
theorem redelivery_remedies_are_alternative :
    redeliveryRepairOrCompensate true false = true ∧
      redeliveryRepairOrCompensate false true = true ∧
        redeliveryRepairOrCompensate false false = false := ⟨rfl, rfl, rfl⟩

/-- 第一百五十二条：经合理计算，完成最后航次的日期约为但可能超过约定还船日期的，承租人
有权超期用船。 -/
@[legal_model]
def overrunRight (reasonableCalculation mayExceed : Bool) : Bool :=
  reasonableCalculation && mayExceed

/-- 超期用船权须两项要件同时具备：合理计算的近似性、可能超过。 -/
theorem overrun_right_requires_both (a b : Bool) :
    overrunRight a b = true ↔ a = true ∧ b = true := by
  simp [overrunRight, Bool.and_eq_true]

/-- 第一百五十二条：超期期间按合同租金率支付；市场租金率高于合同租金率的，按市场租金率。 -/
@[legal_model]
def overrunHireRate (contractRate marketRate : Nat) : Nat := max contractRate marketRate

/-- 市场租金率高于合同租金率时按市场租金率支付。 -/
theorem market_rate_dominates {c m : Nat} (h : c < m) : overrunHireRate c m = m := by
  unfold overrunHireRate
  exact Nat.max_eq_right (Nat.le_of_lt h)

/-- 市场租金率不高于合同租金率时仍按合同租金率：合同租金率是下限。 -/
theorem contract_rate_is_floor {c m : Nat} (h : m ≤ c) : overrunHireRate c m = c := by
  unfold overrunHireRate
  exact Nat.max_eq_left h

/-- 超期租金率不低于合同约定的租金率。 -/
theorem overrun_rate_not_below_contract (c m : Nat) : c ≤ overrunHireRate c m := by
  unfold overrunHireRate
  exact Nat.le_max_left c m

/-- 市场租金率的确定时点未定：还船日与航次结束日两种基准。 -/
@[legal_auxiliary "第一百五十二条市场租金率的确定基准，本身不作出法律判断"]
inductive RateBasis where
  /-- 按还船日的市场租金率。 -/
  | redeliveryDay
  /-- 按超期航次结束日的市场租金率。 -/
  | voyageEndDay
  deriving DecidableEq, Repr

/-- 按指定基准日确定的超期租金率。 -/
@[legal_model]
def overrunRateAt (basis : RateBasis) (contract redeliveryMarket voyageEndMarket : Nat) : Nat :=
  match basis with
  | .redeliveryDay => overrunHireRate contract redeliveryMarket
  | .voyageEndDay => overrunHireRate contract voyageEndMarket

/-- **解释空白（`interpretiveGap`）**：合同租金率不高于还船日市场率、且还船日市场率低于
航次结束日市场率时，两个基准日给出不同的超期租金率；条文未选定基准日。 -/
theorem market_rate_basis_diverges {c r v : Nat} (h1 : c ≤ r) (h2 : r < v) :
    overrunRateAt .redeliveryDay c r v ≠ overrunRateAt .voyageEndDay c r v := by
  have h3 : c ≤ v := Nat.le_trans h1 (Nat.le_of_lt h2)
  show max c r ≠ max c v
  rw [Nat.max_eq_right h1, Nat.max_eq_right h3]
  omega

/-! ## 四、光船租赁合同（第一百五十三至一百六十三条） -/

/-- 第一百五十三条：光船租赁合同是出租人提供不配备船员的船舶，在约定期间内由承租人
占有、使用和营运并支付租金的合同。 -/
@[legal_model]
def bareboatCharterOk (noCrew possession operation hirePaid : Bool) : Bool :=
  noCrew && possession && operation && hirePaid

/-- 配备船员的合同不是光船租赁合同。 -/
theorem bareboat_requires_no_crew (p o h : Bool) :
    bareboatCharterOk false p o h = false := by
  simp [bareboatCharterOk]

/-- 不含占有的合同不是光船租赁合同：占有是该条的核心要素。 -/
theorem bareboat_requires_possession (n o h : Bool) :
    bareboatCharterOk n false o h = false := by
  simp [bareboatCharterOk]

/-- 光船租赁的构成要件是四项同时具备。 -/
theorem bareboat_requires_all_four (a b c d : Bool) :
    bareboatCharterOk a b c d = true ↔
      a = true ∧ b = true ∧ c = true ∧ d = true := by
  simp [bareboatCharterOk, Bool.and_eq_true, and_assoc]

/-- 两个体系在同一组事实上互不相同：定期要求配员、光船要求不配员。 -/
theorem time_versus_bareboat_differences :
    crewByOwner .time ≠ crewByOwner .bareboat ∧
      chartererPossesses .time ≠ chartererPossesses .bareboat ∧
        maintenanceBearer .time ≠ maintenanceBearer .bareboat ∧
          insuranceBearer .time ≠ insuranceBearer .bareboat ∧
            transferRule .time ≠ transferRule .bareboat ∧
              arrearsGraceDays .time ≠ arrearsGraceDays .bareboat ∧
                offHireStatutory .time ≠ offHireStatutory .bareboat := by
  decide

/-- 第一百五十五条：出租人应在约定港口或地点按约定时间向承租人交付船舶以及船舶证书，
交付时应当谨慎处理使船舶适航并适于约定用途。 -/
@[legal_model]
def bareboatDeliveryOk (certificates dueDiligence seaworthy fitPurpose : Bool) : Bool :=
  certificates && dueDiligence && seaworthy && fitPurpose

/-- **光船交付比定期交付多一项「船舶证书」**：缺少证书即违反第一百五十五条。 -/
theorem bareboat_delivery_adds_certificates :
    bareboatDeliveryOk false true true true = false ∧
      deliverySeaworthinessOk true true true = true := ⟨rfl, rfl⟩

/-- 第一百五十五条第二款：违反交付义务的救济是解除合同与赔偿损失。 -/
@[legal_model]
def bareboatDeliveryBreach (breach : Bool) : Bool × Bool := (breach, breach)

/-- 光船交付违约同样同时产生解除权与赔偿请求权。 -/
theorem bareboat_delivery_breach_gives_both :
    bareboatDeliveryBreach true = (true, true) := rfl

/-- 第一百五十六条：光船租赁期间由承租人负责船舶的保养、维修。 -/
@[legal_model]
def maintenanceOnCharterer : Bool := true

/-- 光船租赁的保养维修归承租人，与第一百四十二条把恢复义务放在出租人一侧相反。 -/
theorem bareboat_charterer_maintains : maintenanceOnCharterer = true := rfl

/-- 第一百五十七条：光船承租人应按约定船舶价值、以出租人同意的保险方式为船舶投保，
并负担保险费用。 -/
@[legal_model]
def bareboatInsuranceOk (valueAsContract ownerApprovedMethod premiumByCharterer : Bool) : Bool :=
  valueAsContract && ownerApprovedMethod && premiumByCharterer

/-- 保险方式须经出租人同意。 -/
theorem insurance_needs_owner_approved_method (v p : Bool) :
    bareboatInsuranceOk v false p = false := by
  simp [bareboatInsuranceOk]

/-- 保险费由承租人负担。 -/
theorem insurance_premium_on_charterer (v m : Bool) :
    bareboatInsuranceOk v m false = false := by
  simp [bareboatInsuranceOk]

/-- 保险价值是否与合同约定的船舶价值一致。 -/
@[legal_model]
def insuranceValueOk (contractValue insuredValue : Nat) : Bool :=
  decide (insuredValue = contractValue)

/-- 按约定价值投保即满足价值要件。 -/
theorem insurance_at_contract_value (c : Nat) : insuranceValueOk c c = true := by
  unfold insuranceValueOk
  exact decide_eq_true rfl

/-- 保额偏离约定价值即违反第一百五十七条：条文要求「按照合同约定的船舶价值」。 -/
theorem insurance_deviation_breaches (c v : Nat) (h : v ≠ c) :
    insuranceValueOk c v = false := by
  unfold insuranceValueOk
  exact decide_eq_false h

/-- 第一百五十八条第二款扣押事由的枚举。 -/
@[legal_auxiliary "第一百五十八条第二款扣押事由的枚举，本身不作出法律判断"]
inductive ArrestCause where
  /-- 船舶所有权争议。 -/
  | ownershipDispute
  /-- 出租人所负的债务。 -/
  | ownerDebt
  /-- 承租人占有、使用、营运的原因。 -/
  | chartererOperation
  deriving DecidableEq, Repr

/-- 扣押损失的承担主体按致扣事由分配。 -/
@[legal_model]
def arrestLossBearer : ArrestCause → Party
  | .ownershipDispute => .owner
  | .ownerDebt => .owner
  | .chartererOperation => .charterer

/-- **扣押风险按致扣事由归属**：所有权争议与出租人债务由出租人承担。 -/
theorem owner_bears_arrest_from_title_and_debt :
    arrestLossBearer .ownershipDispute = .owner ∧ arrestLossBearer .ownerDebt = .owner :=
  ⟨rfl, rfl⟩

/-- 因承租人占有、使用、营运被扣押的，由承租人承担。 -/
theorem charterer_bears_own_operation_arrest :
    arrestLossBearer .chartererOperation = .charterer := rfl

/-- 第一百五十八条第一款：因承租人的原因使出租人利益受影响或者受损的，承租人消除影响
或者赔偿。 -/
@[legal_model]
def chartererMustClearImpact (chartererCaused : Bool) : Bool := chartererCaused

/-- 承租人原因的扣押由承租人消除影响。 -/
theorem charterer_clears_own_impact : chartererMustClearImpact true = true := rfl

/-- 第一百五十八条第二款前半句：因所有权争议或者出租人债务被扣押的，出租人应保证承租人
利益不受影响。 -/
@[legal_model]
def ownerMustProtectCharterer (titleDisputeOrDebt : Bool) : Bool := titleDisputeOrDebt

/-- 出租人须对自身债务引起的扣押向承租人负责。 -/
theorem owner_protects_charterer_from_own_debts :
    ownerMustProtectCharterer true = true := rfl

/-- 光租期间的受偿序：与 `MaritimeShipSecurity.securityPrecedes` 同为秩比较。 -/
@[legal_model]
def charterSecurityOrder (a b : SecurityKind) : Bool := securityPrecedes a b

/-- **光船租赁不改变担保物权的受偿序**：本章无任何调整顺位的条款。 -/
theorem bareboat_does_not_alter_security_order (a b : SecurityKind) :
    charterSecurityOrder a b = securityPrecedes a b := rfl

/-- **复用船舶物权模块的秩**：四类担保物权的秩在光租期间原样保持。 -/
theorem security_rank_independent_of_charter :
    securityRank .maritimeLien = 0 ∧ securityRank .shipLien = 1 ∧
      securityRank .registeredMortgage = 2 ∧ securityRank .unregisteredMortgage = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 光租期间被扣押、拍卖时，优先权先于留置权、已登记抵押权先于未登记抵押权，位次不变。 -/
theorem lien_order_survives_bareboat :
    charterSecurityOrder .maritimeLien .shipLien = true ∧
      charterSecurityOrder .registeredMortgage .unregisteredMortgage = true := ⟨rfl, rfl⟩

/-- 第一百四十二条第二款「其他状态」的两种读法。 -/
@[legal_auxiliary "第一百四十二条「其他状态」是否涵盖扣押的两种读法，本身不作出法律判断"]
inductive UnfitnessReading where
  /-- 只指船舶自身的技术状态。 -/
  | equipmentOnly
  /-- 泛指一切不能正常营运的状态，含被扣押。 -/
  | anyUnavailability
  deriving DecidableEq, Repr

/-- 因出租人债务被扣押时，按各读法能否停租。 -/
@[legal_model]
def offHireOnArrest (r : UnfitnessReading) (continuousHours : Nat) : Bool :=
  match r with
  | .equipmentOnly => false
  | .anyUnavailability => decide (24 ≤ continuousHours)

/-- **解释空白（`interpretiveGap`）**：定期节没有类似第一百五十八条的扣押分配条款，
「其他状态」是否涵盖因出租人债务被扣押，两读对停租给出相反答案。 -/
theorem arrest_off_hire_readings_diverge :
    offHireOnArrest .equipmentOnly 48 ≠ offHireOnArrest .anyUnavailability 48 := by
  decide

/-- 第一百五十九条：光船租赁期间未经出租人书面同意，承租人不得转让合同的权利义务或者
以光船租赁的方式转租。 -/
@[legal_model]
def bareboatTransferAllowed (consentGiven writtenForm : Bool) : Bool :=
  consentGiven && writtenForm

/-- 口头同意不足以满足第一百五十九条的书面要求。 -/
theorem oral_consent_insufficient (c : Bool) :
    bareboatTransferAllowed c false = false := by
  simp [bareboatTransferAllowed]

/-- 有书面同意即满足许可要件。 -/
theorem written_consent_allows (w : Bool) : bareboatTransferAllowed true w = w := by
  simp [bareboatTransferAllowed]

/-- 第一百六十条：未经承租人事先书面同意，出租人不得在光船租赁期间对船舶设立抵押权。 -/
@[legal_model]
def ownerMortgageAllowed (chartererWrittenConsent : Bool) : Bool :=
  chartererWrittenConsent

/-- 无承租人书面同意即不得设立抵押权。 -/
theorem mortgage_needs_charterer_written_consent :
    ownerMortgageAllowed false = false := rfl

/-- **两条对称条款**：转租须出租人书面同意，设押须承租人书面同意，主体互换、形式相同。 -/
theorem cross_consent_is_mirrored :
    bareboatTransferAllowed false true = false ∧ ownerMortgageAllowed false = false :=
  ⟨rfl, rfl⟩

/-- 第一百六十条第二款只规定赔偿责任，未定违反所设抵押权的效力。 -/
@[legal_auxiliary "第一百六十条违反所设抵押权效力的两种读法，本身不作出法律判断"]
inductive MortgageValidityReading where
  /-- 未经承租人书面同意的抵押权无效。 -/
  | void
  /-- 抵押权有效，出租人另负赔偿责任。 -/
  | validWithDamages
  deriving DecidableEq, Repr

/-- 未经承租人书面同意设立的抵押权对承租人是否有效。 -/
@[legal_model]
def mortgageEffectiveAgainstCharterer : MortgageValidityReading → Bool
  | .void => false
  | .validWithDamages => true

/-- **解释空白（`interpretiveGap`）**：两读对抵押权效力给出相反答案，条文只写赔偿责任。 -/
theorem mortgage_without_consent_readings_diverge :
    mortgageEffectiveAgainstCharterer .void ≠
      mortgageEffectiveAgainstCharterer .validWithDamages := by
  decide

/-- 第一百六十一条第一款：承租人未按约定时间支付租金连续超过七日的，出租人有权解除。 -/
@[legal_model]
def bareArrearsTermination (startDay today : Nat) : Bool :=
  decide (startDay + 7 < today)

/-- 第七日仍不成立：条文写「超过七日」。 -/
theorem day_seven_insufficient (s : Nat) : bareArrearsTermination s (s + 7) = false := by
  unfold bareArrearsTermination
  exact decide_eq_false (Nat.lt_irrefl _)

/-- 第八日成立：宽限期恰为七日。 -/
theorem day_eight_sufficient (s : Nat) : bareArrearsTermination s (s + 8) = true := by
  unfold bareArrearsTermination
  exact decide_eq_true (by omega)

/-- 第一百六十一条第二款：船舶灭失或者失踪的，租金自灭失或者得知其最后消息之日起停止
支付。 -/
@[legal_model]
def hireStopsOnLoss (lossDay paymentDay : Nat) : Bool := decide (lossDay ≤ paymentDay)

/-- 灭失日之前的租金照付。 -/
theorem hire_accrues_until_loss (l p : Nat) (h : p < l) : hireStopsOnLoss l p = false := by
  unfold hireStopsOnLoss
  exact decide_eq_false (Nat.not_le.mpr h)

/-- 预付租金按比例退还的分子：预付额乘以未使用天数。 -/
@[legal_model]
def prepaidRefundNumerator (prepaid usedDays totalDays : Nat) : Nat :=
  prepaid * (totalDays - usedDays)

/-- 预付租金按比例退还：分子除以总天数。 -/
@[legal_model]
def prepaidRefund (prepaid usedDays totalDays : Nat) : Nat :=
  prepaidRefundNumerator prepaid usedDays totalDays / totalDays

/-- 完全未使用时，退还分子等于全额预付乘以总天数，即全额退还。 -/
theorem unused_days_refunded_in_full (p t : Nat) :
    prepaidRefundNumerator p 0 t = p * t := by
  unfold prepaidRefundNumerator
  rw [Nat.sub_zero]

/-- 期间已全部使用时不退还。 -/
theorem fully_used_prepayment_not_refunded (p t : Nat) :
    prepaidRefundNumerator p t t = 0 := by
  unfold prepaidRefundNumerator
  rw [Nat.sub_self, Nat.mul_zero]

/-- **比例退还的守恒式**：退还分子与已使用部分的分子之和恰为全额预付乘以总天数。 -/
theorem refund_and_used_are_complementary {p u t : Nat} (h : u ≤ t) :
    prepaidRefundNumerator p u t + p * u = p * t := by
  unfold prepaidRefundNumerator
  rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left p h)]

/-- 第一百六十二条准用清单的枚举（本章其余条文与两条外部条文的对照用）。 -/
@[legal_auxiliary "第一百六十二条准用清单的枚举，本身不作出法律判断"]
inductive ImportedArticle where
  /-- 第一百四十二条（租期内状态维持与停租）。 -/
  | art142
  /-- 第一百四十三条（航区与安全港口）。 -/
  | art143
  /-- 第一百四十四条第一款（合法货物）。 -/
  | art144Para1
  /-- 第一百四十四条第二款（活动物、危险货物须同意）。 -/
  | art144Para2
  /-- 第一百四十五条（船长指示）。 -/
  | art145
  /-- 第一百四十六条（转租与通知）。 -/
  | art146
  /-- 第一百四十七条（所有权转让不影响合同）。 -/
  | art147
  /-- 第一百四十八条（救助款项百分之五十）。 -/
  | art148
  /-- 第一百四十九条（欠租解除）。 -/
  | art149
  /-- 第一百五十条（留置权）。 -/
  | art150
  /-- 第一百五十一条（还船状态）。 -/
  | art151
  /-- 第一百五十二条（最后航次与超期租金）。 -/
  | art152
  deriving DecidableEq, Repr

/-- 准用清单的目录载体。 -/
@[legal_auxiliary "准用清单目录的载体，本身不作出法律判断"]
def allImportedArticles : List ImportedArticle :=
  [.art142, .art143, .art144Para1, .art144Para2, .art145, .art146, .art147, .art148,
   .art149, .art150, .art151, .art152]

/-- 第一百六十二条的准用清单：第一百四十三条、第一百四十四条第一款、第一百五十一条、
第一百五十二条四项。 -/
@[legal_model]
def importedByBareboat : ImportedArticle → Bool
  | .art143 => true
  | .art144Para1 => true
  | .art151 => true
  | .art152 => true
  | .art142 => false
  | .art144Para2 => false
  | .art145 => false
  | .art146 => false
  | .art147 => false
  | .art148 => false
  | .art149 => false
  | .art150 => false

/-- 准用清单恰为四项：第一百四十三条、第一百四十四条第一款、第一百五十一条、第一百五十二条。 -/
theorem bareboat_imports_four_rules :
    importedByBareboat .art143 = true ∧ importedByBareboat .art144Para1 = true ∧
      importedByBareboat .art151 = true ∧ importedByBareboat .art152 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 准用项数计数。 -/
@[legal_model]
def importedCount : Nat :=
  (allImportedArticles.filter importedByBareboat).length

/-- 准用清单只有四项，不是五项以上。 -/
theorem import_list_is_exactly_four : importedCount = 4 := by
  decide

/-- **第一百四十二条未被准用**：光船租赁没有二十四小时法定停租规则。 -/
theorem off_hire_rule_not_imported : importedByBareboat .art142 = false := rfl

/-- 第一百四十四条第二款未被准用：光船下运输危险货物的事先同意义务不在准用范围。 -/
theorem dangerous_cargo_consent_not_imported : importedByBareboat .art144Para2 = false := rfl

/-- 第一百四十七条未被准用：光船期间所有权转让的合同存续问题本章无明文。 -/
theorem ownership_transfer_rule_not_imported : importedByBareboat .art147 = false := rfl

/-- **停租的规范属性总表**：定期有法定二十四小时规则且该规则为任意性；光船无之，
光船唯一的法定停租是灭失或者失踪。 -/
theorem off_hire_legal_status :
    offHireStatutory .time = true ∧ offHireStatutory .bareboat = false ∧
      importedByBareboat .art142 = false := ⟨rfl, rfl, rfl⟩

/-- **光船唯一的法定停租**：船舶灭失或者失踪之日起停止支付租金。 -/
theorem bareboat_statutory_off_hire_only_on_loss :
    offHireStatutory .bareboat = false ∧ hireStopsOnLoss 10 10 = true := ⟨rfl, rfl⟩

/-- 第一百六十三条：订有租购条款的光船租赁合同，承租人付清租购费时船舶所有权即归承租人。 -/
@[legal_model]
def titleTransfersOnFullPayment (paidInFull : Bool) : Bool := paidInFull

/-- 付清租购费即发生所有权移转。 -/
theorem purchase_lease_title_transfer : titleTransfersOnFullPayment true = true := rfl

/-- 未付清租购费不发生所有权移转。 -/
theorem partial_payment_no_title : titleTransfersOnFullPayment false = false := rfl

/-- 第八条：船舶所有权的转让应当登记；未经登记不得对抗善意第三人。 -/
@[legal_model]
def ownershipRegistrationNeededAgainstThirdParty : Bool := true

/-- **第一百六十三条与第八条不是矛盾**：前者解决内部归属（付清即移转），后者解决对外
对抗（未登记不得对抗善意第三人），两个命题落在不同关系上。 -/
theorem title_transfer_and_registration_are_distinct_relations :
    titleTransfersOnFullPayment true = true ∧
      ownershipRegistrationNeededAgainstThirdParty = true := ⟨rfl, rfl⟩

/-! ### 光船租赁的登记：本章无条文（解释空白） -/

/-- 本章各节是否出现「登记」字样：逐条核对第一百二十七至一百六十三条的结果。 -/
@[legal_model]
def chapterSixMentionsRegistration : CharterSection → Bool
  | .general => false
  | .voyage => false
  | .time => false
  | .bareboat => false

/-- **本章无任何登记条款**：四节全为假。光船租赁登记不在本章射程内。 -/
theorem chapter_six_mentions_registration :
    chapterSixMentionsRegistration .general = false ∧
      chapterSixMentionsRegistration .voyage = false ∧
        chapterSixMentionsRegistration .time = false ∧
          chapterSixMentionsRegistration .bareboat = false := ⟨rfl, rfl, rfl, rfl⟩

/-- 光船租赁登记的两种填补读法。 -/
@[legal_auxiliary "光船租赁登记的两种填补读法，本身不作出法律判断"]
inductive BareboatRegistrationReading where
  /-- 登记是对抗要件：未登记的不得对抗善意第三人。 -/
  | opposabilityRequirement
  /-- 登记只是行政管理要求，不影响民事效力。 -/
  | administrativeOnly
  deriving DecidableEq, Repr

/-- 未登记是否影响光船租赁的对外效力。 -/
@[legal_model]
def bareboatRegistrationAffectsContract : BareboatRegistrationReading → Bool
  | .opposabilityRequirement => true
  | .administrativeOnly => false

/-- **解释空白（`interpretiveGap`）**：本章无登记条款，未登记的光船租赁能否对抗第三人
在两读下结论相反，须由船舶登记规则填补。 -/
theorem bareboat_registration_readings_diverge :
    bareboatRegistrationAffectsContract .opposabilityRequirement ≠
      bareboatRegistrationAffectsContract .administrativeOnly := by
  decide

/-- 本章对登记问题不提供判据：登记条款缺失与两读分歧同时成立。 -/
theorem no_chapter_six_basis_for_registration :
    chapterSixMentionsRegistration .bareboat = false ∧
      bareboatRegistrationAffectsContract .opposabilityRequirement ≠
        bareboatRegistrationAffectsContract .administrativeOnly := ⟨rfl, by decide⟩

/-! ## 五、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第一百四十二条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 142, "1-2"⟩
  quotation := "船舶在租期内不符合约定的适航状态或者其他状态，出租人应当采取可能采取的合理措施，使船舶状态尽快恢复。\n船舶不符合约定的适航状态或者其他状态，不能正常营运连续满二十四小时的，对因此而损失的营运时间，承租人不付租金，但是上述状态是由承租人造成的除外。"

/-- 第一百二十七条原文：租船合同的三种类型与书面形式。 -/
@[legal_source] def statuteText127 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 127, "0"⟩
  quotation := "本法规定的租船合同，包括航次租船合同、定期租船合同和光船租赁合同。租船合同应当采用书面形式订立。"

/-- 第一百二十八条原文：本章规定的补充性。 -/
@[legal_source] def statuteText128 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 128, "0"⟩
  quotation := "本章关于出租人和承租人之间权利义务的规定，仅在租船合同没有约定或者没有不同约定时适用。"

/-- 第一百三十八条原文：定期租船合同的定义。 -/
@[legal_source] def statuteText138 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 138, "0"⟩
  quotation := "定期租船合同，是指船舶出租人向承租人提供约定的由出租人配备船员的船舶，由承租人在约定的期间内按照约定的用途使用，并支付租金的合同。"

/-- 第一百三十九条原文：定期租船合同的约定事项。 -/
@[legal_source] def statuteText139 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 139, "0"⟩
  quotation := "定期租船合同的内容，主要包括出租人和承租人的名称、船名、船籍、船级、吨位、容积、船速、燃料消耗、航区、用途、租船期间、交船和还船的时间和地点以及条件、租金及其支付，以及其他有关事项。"

/-- 第一百四十条原文：交船时间、解除权与四十八小时决定通知。 -/
@[legal_source] def statuteText140 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 140, "1-3"⟩
  quotation := "出租人应当按照合同约定的时间交付船舶。\n出租人违反前款规定的，承租人有权解除合同。出租人将船舶延误情况和船舶预期抵达交船港的日期通知承租人的，承租人应当自接到通知时起四十八小时内，将解除合同或者继续租用船舶的决定通知出租人。\n因出租人的过错延误提供船舶致使承租人遭受损失的，出租人应当承担赔偿责任。"

/-- 第一百四十一条原文：交付时的适航义务与违约责任。 -/
@[legal_source] def statuteText141 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 141, "1-2"⟩
  quotation := "出租人交付船舶时，应当做到谨慎处理，使船舶处于适航状态。交付的船舶应当适于约定的用途。\n出租人违反前款规定的，承租人有权解除合同，并有权要求赔偿因此遭受的损失。"

/-- 第一百四十三条原文：航区与安全港口。 -/
@[legal_source] def statuteText143 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 143, "1-2"⟩
  quotation := "承租人应当保证船舶在约定航区内的安全港口或者地点之间从事约定的海上运输。\n承租人违反前款规定的，出租人有权解除合同，并有权要求赔偿因此遭受的损失。"

/-- 第一百四十四条原文：合法货物与活动物、危险货物的事先同意。 -/
@[legal_source] def statuteText144 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 144, "1-2"⟩
  quotation := "承租人应当保证船舶用于运输约定的合法货物。\n承租人将船舶用于运输活动物或者危险货物的，应当事先征得出租人同意。\n承租人违反本条规定致使出租人遭受损失的，应当承担赔偿责任。"

/-- 第一百四十五条原文：承租人对船长的营运指示权。 -/
@[legal_source] def statuteText145 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 145, "0"⟩
  quotation := "承租人有权就船舶的营运向船长发出指示，但是不得违反定期租船合同的约定。"

/-- 第一百四十六条原文：转租与及时通知。 -/
@[legal_source] def statuteText146 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 146, "0"⟩
  quotation := "承租人可以将租用的船舶转租，但是应当将转租的情况及时通知出租人。租用的船舶转租后，原租船合同约定的权利和义务不受影响。"

/-- 第一百四十七条原文：所有权转让不影响定期租船合同。 -/
@[legal_source] def statuteText147 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 147, "0"⟩
  quotation := "船舶所有人转让已经租出的船舶的所有权，定期租船合同约定的当事人的权利和义务不受影响，但是应当及时通知承租人。船舶所有权转让后，原租船合同由受让人和承租人继续履行。"

/-- 第一百四十八条原文：承租人分享救助款项的百分之五十。 -/
@[legal_source] def statuteText148 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 148, "0"⟩
  quotation := "在合同期间，船舶进行海难救助的，承租人有权获得扣除救助费用、损失赔偿、船员应得部分以及其他费用后的救助款项的百分之五十。"

/-- 第一百四十九条原文：欠租解除与赔偿。 -/
@[legal_source] def statuteText149 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 149, "0"⟩
  quotation := "承租人应当按照合同约定支付租金；未按照合同约定支付租金的，出租人有权解除合同，并有权要求赔偿因此遭受的损失。"

/-- 第一百五十条原文：出租人对承租人货物、财产与转租收入的留置权。 -/
@[legal_source] def statuteText150 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 150, "0"⟩
  quotation := "承租人未向出租人支付租金或者合同约定的其他款项的，出租人对船上属于承租人的货物和财产以及转租船舶的收入享有留置权。"

/-- 第一百五十一条原文：还船状态与修复或者赔偿。 -/
@[legal_source] def statuteText151 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 151, "1-2"⟩
  quotation := "承租人向出租人交还船舶时，该船舶应当具有与出租人交船时相同的良好状态，但是船舶本身的自然磨损除外。\n船舶未能保持与交船时相同的良好状态的，承租人应当负责修复或者给予赔偿。"

/-- 第一百五十二条原文：最后航次超期用船与超期租金率。 -/
@[legal_source] def statuteText152 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 152, "0"⟩
  quotation := "经合理计算，完成最后航次的日期约为合同约定的还船日期，但是可能超过合同约定的还船日期的，承租人有权超期用船以完成该航次。超期期间，承租人应当按照合同约定的租金率支付租金；市场租金率高于合同约定的租金率的，承租人应当按照市场租金率支付租金。"

/-- 第一百五十三条原文：光船租赁合同的定义。 -/
@[legal_source] def statuteText153 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 153, "0"⟩
  quotation := "光船租赁合同，是指船舶出租人向承租人提供不配备船员的船舶，在约定的期间内由承租人占有、使用和营运，并向出租人支付租金的合同。"

/-- 第一百五十四条原文：光船租赁合同的约定事项。 -/
@[legal_source] def statuteText154 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 154, "0"⟩
  quotation := "光船租赁合同的内容，主要包括出租人和承租人的名称、船名、船籍、船级、吨位、容积、航区、用途、租船期间、交船和还船的时间和地点以及条件、船舶检验、船舶的保养维修、租金及其支付、船舶保险、合同解除的时间和条件，以及其他有关事项。"

/-- 第一百五十五条原文：光船交付船舶及证书、适航义务与违约救济。 -/
@[legal_source] def statuteText155 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 155, "1-2"⟩
  quotation := "出租人应当在合同约定的港口或者地点，按照合同约定的时间，向承租人交付船舶以及船舶证书。交付船舶时，出租人应当做到谨慎处理，使船舶处于适航状态。交付的船舶应当适于合同约定的用途。\n出租人违反前款规定的，承租人有权解除合同，并有权要求赔偿因此遭受的损失。"

/-- 第一百五十六条原文：光租期间的保养维修义务。 -/
@[legal_source] def statuteText156 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 156, "0"⟩
  quotation := "在光船租赁期间，承租人负责船舶的保养、维修。"

/-- 第一百五十七条原文：光租期间的保险义务。 -/
@[legal_source] def statuteText157 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 157, "0"⟩
  quotation := "在光船租赁期间，承租人应当按照合同约定的船舶价值，以出租人同意的保险方式为船舶进行保险，并负担保险费用。"

/-- 第一百五十八条原文：双方原因的责任分配与扣押担保。 -/
@[legal_source] def statuteText158 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 158, "1-2"⟩
  quotation := "在光船租赁期间，因承租人对船舶占有、使用和营运的原因使出租人的利益受到影响或者遭受损失的，承租人应当负责消除影响或者赔偿损失。\n因船舶所有权争议或者出租人所负的债务致使船舶被扣押的，出租人应当保证承租人的利益不受影响；致使承租人遭受损失的，出租人应当承担赔偿责任。"

/-- 第一百五十九条原文：光租期间的转让与转租须书面同意。 -/
@[legal_source] def statuteText159 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 159, "0"⟩
  quotation := "在光船租赁期间，未经出租人书面同意，承租人不得转让合同的权利和义务或者以光船租赁的方式将船舶进行转租。"

/-- 第一百六十条原文：光租期间设立抵押权须承租人书面同意。 -/
@[legal_source] def statuteText160 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 160, "1-2"⟩
  quotation := "未经承租人事先书面同意，出租人不得在光船租赁期间对船舶设立抵押权。\n出租人违反前款规定，致使承租人遭受损失的，应当承担赔偿责任。"

/-- 第一百六十一条原文：欠租解除、灭失停租与预付租金退还。 -/
@[legal_source] def statuteText161 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 161, "1-2"⟩
  quotation := "承租人应当按照合同约定支付租金。承租人未按照合同约定的时间支付租金连续超过七日的，出租人有权解除合同，并有权要求赔偿因此遭受的损失。\n船舶灭失或者失踪的，租金应当自船舶灭失或者得知其最后消息之日起停止支付，预付租金应当按照比例退还。"

/-- 第一百六十二条原文：准用清单。 -/
@[legal_source] def statuteText162 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 162, "0"⟩
  quotation := "本法第一百四十三条、第一百四十四条第一款、第一百五十一条和第一百五十二条的规定，适用于光船租赁合同。"

/-- 第一百六十三条原文：租购条款下的所有权移转。 -/
@[legal_source] def statuteText163 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 163, "0"⟩
  quotation := "订有租购条款的光船租赁合同，承租人按照合同约定向出租人付清租购费时，船舶所有权即归于承租人。"

/-- 第八条原文：所有权登记的对抗效力（跨章引用）。 -/
@[legal_source] def statuteText8 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 8, "1-2"⟩
  quotation := "船舶所有权的设立、变更、转让和消灭，应当向船舶登记机关登记；未经登记，不得对抗善意第三人。\n船舶融资租赁合同出租人对融资租赁船舶享有的所有权，未经登记，不得对抗善意第三人。承租人应当按照船舶融资租赁合同支付租金。"

/-- 第三十条第三款原文：三类担保物权的位次（跨章引用，供光租交叉使用）。 -/
@[legal_source] def statuteText30 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 30, "3"⟩
  quotation := "船舶留置权先于船舶抵押权受偿，后于船舶优先权受偿。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterRuleEffective, charterFormOk, writingRequired, sectionArticleCount,
   coveredByThisBatch, voidClauses, voidClauseSection, crewByOwner, chartererPossesses,
   maintenanceBearer, insuranceBearer, offHireStatutory, timeCharterOk, termListed,
   termCount, deliveredByDeadline, mayTerminateOnLateDelivery, decisionWindowRespected,
   mayStillTerminateOnSilence, hireStillDueOnSilence, deliveryDutyShape,
   maintenanceDutyShape, deliverySeaworthinessOk, deliveryBreachRemedy, maintenanceBreached,
   offHire, offHireDeductionFen, hireDueFen, offHireEffective, tradingOk, unsafePortRemedies,
   lawfulCargoOnly, specialCargoNeedConsent, cargoAcceptable, instructionValid, timeSubleaseAllowed,
   subleaseNoticeDuty, transferRule, transferAllowed, charterSurvivesOwnershipTransfer,
   transferNoticeDuty, performingOwnerIsAssignee, salvageShareNumerator, salvageShare,
   excessDeduction, timeArrearsTermination, arrearsGraceDays, hireLienCovers,
   redeliveryStateOk, redeliveryRepairOrCompensate, overrunRight, overrunHireRate,
   overrunRateAt, bareboatCharterOk, bareboatDeliveryOk, bareboatDeliveryBreach,
   maintenanceOnCharterer, bareboatInsuranceOk, insuranceValueOk, arrestLossBearer,
   chartererMustClearImpact, ownerMustProtectCharterer, charterSecurityOrder,
   offHireOnArrest, bareboatTransferAllowed, ownerMortgageAllowed,
   mortgageEffectiveAgainstCharterer, bareArrearsTermination, hireStopsOnLoss,
   prepaidRefundNumerator, prepaidRefund, importedByBareboat, importedCount,
   titleTransfersOnFullPayment, ownershipRegistrationNeededAgainstThirdParty,
   chapterSixMentionsRegistration, bareboatRegistrationAffectsContract)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第六章船舶租用合同（第一百二十七、一百二十八条与第一百三十八至一百六十三条）：定期租船与光船租赁的八项结构差异、第一百四十二条第二款停租的二十四小时门槛与任意性、第一百六十二条准用清单的封闭性、光船扣押归属与担保物权位次的独立性"
      scopeNote := "覆盖第一百二十七、一百二十八条与第一百三十八至一百六十三条共 28 条；第一百二十九至一百三十七条航次租船不重建（其援引的第四章规则见 MaritimeCargoCarriage 与 MaritimeCargoDocuments），担保物权位次见 MaritimeShipSecurity，计算单位与期间代数见 MaritimeCore。行为标准与事实认定属外部事实"
      supporting :=
        [⟨statuteText127, .relatedProvision, "第一百二十七条提供三类租船合同的类型与书面形式要件"⟩,
         ⟨statuteText128, .relatedProvision, "第一百二十八条提供本章规定仅在无约定或者无不同约定时适用的补充性"⟩,
         ⟨statuteText138, .relatedProvision, "第一百三十八条提供定期租船合同的定义与由出租人配员要件"⟩,
         ⟨statuteText139, .relatedProvision, "第一百三十九条提供定期租船合同的十四项约定事项"⟩,
         ⟨statuteText140, .relatedProvision, "第一百四十条提供交船时间、解除权与四十八小时决定通知"⟩,
         ⟨statuteText141, .relatedProvision, "第一百四十一条提供交付时的谨慎处理、适航与适于用途义务"⟩,
         ⟨statuteText143, .relatedProvision, "第一百四十三条提供航区内的安全港口与地点保证"⟩,
         ⟨statuteText144, .relatedProvision, "第一百四十四条提供合法货物与活动物、危险货物的事先同意"⟩,
         ⟨statuteText145, .relatedProvision, "第一百四十五条提供承租人对船长的营运指示权及其合同限制"⟩,
         ⟨statuteText146, .relatedProvision, "第一百四十六条提供定期租船的转租自由与及时通知义务"⟩,
         ⟨statuteText147, .relatedProvision, "第一百四十七条提供所有权转让不影响定期租船合同"⟩,
         ⟨statuteText148, .relatedProvision, "第一百四十八条提供承租人分享救助款项百分之五十"⟩,
         ⟨statuteText149, .relatedProvision, "第一百四十九条提供定期租船欠租解除与赔偿"⟩,
         ⟨statuteText150, .relatedProvision, "第一百五十条提供对承租人货物、财产与转租收入的留置权"⟩,
         ⟨statuteText151, .relatedProvision, "第一百五十一条提供还船状态、自然磨损除外与修复或赔偿"⟩,
         ⟨statuteText152, .relatedProvision, "第一百五十二条提供最后航次超期用船权与超期租金率"⟩,
         ⟨statuteText153, .relatedProvision, "第一百五十三条提供光船租赁合同的定义与不配员、占有要件"⟩,
         ⟨statuteText154, .relatedProvision, "第一百五十四条提供光船租赁合同的十六项约定事项"⟩,
         ⟨statuteText155, .relatedProvision, "第一百五十五条提供光船交付船舶及证书与适航义务"⟩,
         ⟨statuteText156, .relatedProvision, "第一百五十六条提供光租期间承租人的保养维修义务"⟩,
         ⟨statuteText157, .relatedProvision, "第一百五十七条提供光租期间的保险义务与费用负担"⟩,
         ⟨statuteText158, .relatedProvision, "第一百五十八条提供扣押与影响消除的双向责任分配"⟩,
         ⟨statuteText159, .relatedProvision, "第一百五十九条提供光租期间转让与转租的书面同意要件"⟩,
         ⟨statuteText160, .relatedProvision, "第一百六十条提供光租期间设立抵押权须承租人书面同意"⟩,
         ⟨statuteText161, .relatedProvision, "第一百六十一条提供连续超过七日欠租解除、灭失停租与预付退还"⟩,
         ⟨statuteText162, .relatedProvision, "第一百六十二条提供四项准用清单及其封闭性"⟩,
         ⟨statuteText163, .relatedProvision, "第一百六十三条提供租购条款下的所有权移转"⟩,
         ⟨statuteText8, .relatedProvision, "第八条提供所有权登记的对抗效力，与第一百六十三条的移转规则分属不同关系"⟩,
         ⟨statuteText30, .relatedProvision, "第三十条第三款提供三类担保物权的位次，用于光租期间的受偿序"⟩]
      assumptions := ["金额以「分」为单位的自然数记录", "比例保存为分子／分母的精确整数，除法只用于显性化取整", "时间以整数序数记录，日与小时分别作单位，只比较先后", "定期条文未写占有，光船条文写明占有，此处按文本口径记录", "第一百二十九至一百三十七条不建模"]
      externalFacts := ["是否采用书面形式", "船舶是否适航、是否适于约定用途、是否处于约定的良好状态", "不符合约定状态的连续小时数与起算时点", "状态是否由承租人造成", "港口与地点是否安全、航区是否在约定范围", "货物是否合法、是否为活动物或者危险货物、出租人是否同意", "所有权转让、扣押与扣押事由的归属", "救助款项数额与四项扣除数额", "市场租金率及其确定基准日", "欠租的起算日与是否连续", "船舶是否灭失、失踪及得知最后消息之日", "是否办理光船租赁登记"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter
