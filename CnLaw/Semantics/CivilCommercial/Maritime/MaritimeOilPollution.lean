import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeOilPollution — 船舶油污损害责任

来源：`corpus/maritime_law.md` 第十二章「船舶油污损害责任」（第二百二十五条至第二百三十九条，
共 15 条，2025-10-28 修订本，2026-05-01 施行）。本章为 2025 年修订新增整章，分三节：第一节
一般规定（第二百二十五至二百三十条）、第二节船舶油类污染损害责任（第二百三十一至二百三十六条）、
第三节船舶燃油污染损害责任（第二百三十七至二百三十九条）。本模块覆盖第十二章全部 15 条。

## 一、适用范围与赔偿范围（第二百二十五条）

1. 地域范围：中华人民共和国管辖海域和与海相通的可航水域，`withinChapterScope` 记录。
2. 赔偿范围四项：船舶油污造成船舶之外的财产损害及由此引起的收入损失；预防措施费用及
   预防措施造成的损失；因油污造成生态环境损害所引起的收入损失；对受污染的生态环境已
   采取或者将要采取合理恢复措施的费用。`OilDamageHead` 四项枚举，`oilDamageHeadList` 为
   封闭清单，`oil_damage_head_list_has_four` 与 `every_oil_damage_head_listed` 证明封闭性。

## 二、严格责任与三项免责（第二百二十六条）

1. **严格责任**：漏油船舶的船舶所有人承担船舶油污损害赔偿责任，不以过错为要件；
   `ownerLiableForOilDamage` 对所有人有无过错都返回真（`owner_liable_regardless_of_fault`）。
2. **三项免责事由**：`OilExemptionGround` 枚举—战争、武装冲突、恐怖活动或者不可抗拒的
   自然灾害；第三人故意；负责灯塔或者其他助航设备管理部门执行职责时的疏忽或者其他过错。
   清单恰为三项（`exemption_ground_list_has_three`），且穷尽所有事由
   （`every_exemption_ground_listed`），**封闭列举、无兜底条款**。
3. **免责要件与「完全由于」的归因认定**：法条以「完全由于下列情形之一造成」「对生态环境
   造成损害」「经过及时采取合理措施仍然不能避免」限定，且由船舶所有人负证明责任。
   `OilCausationProof` 以 proved / refuted / unknown 三值记录每一因果命题的证明状态；
   `OilCausationEvidence` 分别记录三项列举事由的因果贡献与列举之外其他原因（如船方维护
   过失）的因果贡献。`oilDamageFullyAttributedTo ev g` 要求 `g` 的贡献已证明、另外两项
   列举事由与列举外其他原因**均已证明不成立**（「成立 + 排斥其余一切原因」）；
   `oilDamageFullyAttributed` 对封闭列举清单逐项核查。归因审查结论
   `oilAttributionFinding` 分为四类：`fullyAttributed g`（完全归因）、`concurrentCauses`
   （共同致因：两个以上原因已证明成立）、`nonListedCauseOnly`（仅列举外原因）、
   `insufficientEvidence`（证据不足）。局部三要件仍保留为独立合取
   `ownerOilExemptionLocalConditions`；最终免责判断 `ownerExemptFromOilLiability` 同时
   消费归因认定与局部三要件。
   - 充分且必要：`owner_exempt_iff_full_attribution_and_local_conditions` 证明免责当且
     仅当「完全归因于某一列举事由」且局部三要件全真；
     `owner_exempt_iff_finding_fully_attributed_and_local` 证明免责当且仅当归因审查结论
     为某一列举事由的完全归因且局部三要件全真。`exemption_implies_full_attribution`
     （必要性）与 `full_attribution_and_local_conditions_imply_exemption`（充分性）分别
     给出两个方向；`fully_attributed_requires_listed_cause_proved`、
     `fully_attributed_requires_other_cause_refuted`、
     `fully_attributed_requires_other_listed_causes_refuted` 给出完全归因的构成要件。
   - 否定面：`concurrent_causes_not_exempt`、`insufficient_evidence_not_exempt`、
     `non_listed_cause_only_not_exempt` 证明共同致因、证据不足、仅列举外原因不论局部
     三要件如何均不得免责；`exemption_implies_finding_fully_attributed` 证明免责为真
     时归因审查结论必为完全归因。
   - 对照与反例：`third_party_intent_sole_cause_exempt_but_concurrent_owner_fault_not_exempt`
     固定两组局部三要件输入同为真，仅有第三人故意单独致害且其余原因均排除时可免责，
     第三人故意叠加船方维护过失（`otherCause := .proved`）属共同致因、不得免责；
     `third_party_intent_unknown_not_exempt` 与
     `third_party_intent_with_unknown_other_cause_not_exempt` 证明所主张事由真伪不明或
     未能排除其他原因（证据不足）时不得免责；`war_and_third_party_intent_concurrent_not_exempt`
     覆盖两项列举事由并存；`sole_non_listed_cause_not_exempt` 覆盖仅列举外原因；
     `every_listed_ground_can_ground_exemption` 证明三项列举事由各自单独致害均可支持免责。
   局部三要件仍分别为必要条件：`exemption_requires_ecological_damage`、
   `exemption_requires_timely_reasonable_measures`、`exemption_requires_unavoidable`。
   即三项事由只在「完全归因于该列举事由」且针对生态环境损害、已采取及时合理措施的范围内
   才成立；上述定理均为对判断函数的命题，未对任何个案作责任认定。
4. **受害人过错**：损害全部或者部分因受害人过错造成的，可以全部或者部分免除对该受害人的
   赔偿责任；`VictimFaultDegree` 三档与 `victimFaultReducesLiability` 承载。

## 三、第233条的独立吨位限额（`oilTonnageLimit`）

1. **两个数字**：5000 总吨以下为 **4,510,000 计算单位**（`oilLimitBase`）；5001 总吨以上，
   5000 总吨以下部分适用前项，超过 5000 总吨的部分每总吨增加 **631 计算单位**
   （`oilLimitPerTon`），且任何情况下不超过 **89,770,000 计算单位**（`oilLimitCap`）。
   即 451 万是**起算基数**，8977 万是**责任限额封顶值**；两者不是两档限额，而是同一累加式
   的起点与天花板。
2. `oilTonnageLimit tons = min (4510000 + 631 * (tons - 5000)) 89770000`，以 `Nat` 截断减法
   对任意总吨位定义：5000 总吨以下这部分自然为零，仍得基数。
3. **封顶阈值**：`oil_limit_140119_cap` 证明 140,119 总吨时限额恰为 89,770,000；
   `oil_limit_140118_below_cap` 证明 140,118 总吨时仍为 89,769,458；两者合成
   `oil_limit_cap_threshold_is_tight` 证明 140,119 总吨是封顶的**首个**吨位。
   `oil_limit_capped_from_threshold` 证明自 140,119 总吨起一律封顶。
4. **单调与分段线性**：`oil_limit_monotone` 证明限额随总吨位单调不减；
   `oil_limit_linear_within_tier` 证明 5000 至 140,118 总吨段内
   `limit b = limit a + 631 * (b - a)`。
5. **与第十一章一般限额的独立性**：第二百一十七条第二项把第十二章第二节的油类污染损害
   请求排除在第十一章一般责任限制之外（`section_two_oil_claim_excluded_from_general_limit`），
   油污损害另按第二百三十三条计算限额。`oil_limit_independent_of_general_limit` 给出数值对照：
   5000 总吨时油污限额 4,510,000、第二百一十九条非人身伤亡限额 2,200,000；140,119 总吨时
   油污限额封顶 89,770,000、一般限额 38,223,800，均不相等。
   `general_limit_can_exceed_oil_cap` 以 500,000 总吨为例：一般限额 110,200,000 已超过油污
   封顶 89,770,000，证明两者是**两套各自独立的限额体系**，不可相互替代。
6. **SDR 换算**：`oilLimitRmbFen` 复用 `MaritimeCore.sdrToRmbFen`，限额随吨位增加经换算后
   仍单调不减（`oil_limit_rmb_monotone`）。

## 四、失权与连带责任（第二百二十七条、第二百二十八条）

1. 第二百二十七条：船舶所有人可以依照本章规定限制赔偿责任，但油污损害因所有人故意或者
   明知可能造成损害而轻率地作为或者不作为造成的，不得限制。`ownerOilLimitationAvailable`
   以「故意或者轻率」为失权要件（`oil_limitation_bar_iff`）。
2. 第二百二十八条：两艘及以上船舶造成油污损害，对无法合理分开的损害承担连带责任
   （`jointAndSeveralOilLiability`）；连带责任不影响被索赔所有人依照本章限制赔偿责任
   （`liableOwnerOilCap` 与 `joint_liability_keeps_oil_limitation`）。

## 五、第229条的强制保险与直接诉权

1. **强制保险**：国家建立船舶油污损害责任保险制度，船舶所有人应当按照国家有关规定投保
   船舶油污损害民事责任保险或者取得相应财务保证（`ownerMustInsureOrGuarantee`）。
2. **直接诉权**：油污损害赔偿请求可以直接向船舶所有人的责任保险人或者财务保证人提出
   （`directActionAgainstInsurer`）。
3. **保险人责任上限**：不超过第二百三十三条、第二百三十九条规定的赔偿责任限额。
   `insurerOilLiabilityCap` 按损害类型选择油污独立限额或者第十一章一般限额。
4. **所有人失权不影响保险人**：所有人丧失本章限制赔偿责任权利的，不影响其责任保险人或者
   财务保证人援用本章规定限制赔偿责任（`insurerMayInvokeOilLimitation` 对所有人是否失权
   都返回真）。
5. **保险人的抗辩限制**：保险人、财务保证人有权以损害是因船舶所有人的故意造成的进行抗辩
   （`insurerIntentDefence`），并有权援用船舶所有人除破产或者清算之外的理由进行抗辩。
   `OwnerDefenceReason` 三情形中，破产、清算不得援用
   （`insurer_cannot_invoke_bankruptcy_or_liquidation`），其他理由可以援用
   （`insurer_may_invoke_other_owner_defences`）。该处与《保险法》第五十六条重复保险的
   比例分摊结构可比：保险人以被保险人的抗辩对抗第三人，但被法律明文排除的破产、清算理由
   除外。

## 六、责任限制基金与分配（第二百三十四至二百三十六条）

1. 第二百三十四条：援用本节赔偿责任限制的，应当在有管辖权的法院设立责任限制基金；
   任一责任人（所有人、责任保险人、财务保证人）设立的基金，认定为由所有责任人设立
   （`OilFundEstablisher` 与 `fundDeemedByAll`，`any_responsible_party_fund_deemed_by_all`）。
2. 第二百三十五条：基金设立且所有人有权限制赔偿责任的，请求人不得申请对所有人财产保全；
   已采取的保全解除、已提供的担保退还（`securityBarred`，
   `fund_bars_security_when_owner_entitled`）。
3. 第二百三十六条：请求人按照损害赔偿额的比例分配基金；分配前已赔付的，在赔付数额内
   代位取得请求人权利（`subrogatedClaim`）；所有人采取预防措施的费用以及因采取预防措施
   造成的损失与其他请求人在基金分配中处于同等地位（`fundDistributionRank`，
   `prevention_measures_equal_standing`）。基金分配复用 `MaritimeCore.proRataNumerator`
   与 `numerator_conserve`（`oil_fund_distribution_numerators_conserve`）。
4. `oilFundAmount limit interest = limit + interest`（第二百三十四条第二款的利息并入），
   `oil_fund_exceeds_limit` 证明利息为正时基金高于限额。

## 七、第二、三节的范围、免责人员与第239条合流

1. **第二节（油类污染）**：船舶载运散装油类造成的油污损害责任适用第二节
   （`sectionTwoCoversBulkOilCarriage`）；油类指作为运输货物或者船舶燃料的任何持久性
   烃类矿物油，包括润滑油（`isSectionTwoOil`）。
2. **第三节（燃油污染）**：第二节船舶装载的非持久性燃油，以及第二节船舶以外的其他船舶
   装载的燃油造成的油污损害责任适用第三节（`sectionThreeCoversFuelOil`）；本节关于船舶
   所有人的规定适用于光船承租人、船舶经营人和船舶管理人（`fuelOilOwnerProvisionsApply`）。
3. **免责人员封闭列举**：第二百三十二条（第二节）与第二百三十八条（第三节）各列举六类
   不承担赔偿责任的人员，分别以 `SectionTwoExemptPerson`、`SectionThreeExemptPerson` 枚举，
   两个清单各恰为六项且穷尽（`section_two_exempt_person_list_has_six`、
   `every_section_two_exempt_person_listed`、
   `section_two_exempt_person_list_has_six` 等）。两节但书一致：损害因本人故意或者明知
   可能造成损害而轻率地作为或者不作为造成的除外（`exemptPersonShielded` 与三个判定定理）。
4. **第239条合流（`fuelOilLimitFusion`）**：燃油污染损害赔偿限额适用第十一章的规定
   （`fuelOilLimitUsesChapter11`）；同一事故造成燃油污染损害与第二百一十六条规定的其他
   可限制损害赔偿的，责任人有权依据第二百一十九条在**同一赔偿责任限额内**限制赔偿责任。
   `fuelOilPropertyLimit tons = nonPersonalInjuryTonnageLimit tons`，
   `fusedLimitPayout limit fuelOilClaims otherClaims = min limit (fuelOilClaims + otherClaims)`，
   `fuel_oil_and_other_claims_fuse_into_same_limit` 证明两类请求合并在同一限额内受偿；
   `fuel_oil_claim_not_under_oil_tonnage_limit` 证明燃油污染不适用第二百三十三条的油污
   独立限额（5000 总吨：一般限额 2,200,000 对油污限额 4,510,000，不相等）。
   即：**燃油污染（第三节）不进入第二百三十三条的油污独立限额，而是与第十一章其他可限制
   请求合流于第二百一十九条的同一限额**。

## 八、建模口径与解释空白

1. 金额以计算单位（SDR）整数记录；吨位以总吨整数记录。油污限额累加式对任意自然数吨位
   定义，5000 总吨以下沿用基数只作函数完备化；条文「5000 总吨以下」「5001 总吨以上」在
   5000 与 5001 之间的整数吨位没有缺口，累加式从 5001 起每吨增加 631。
2. 第二百二十六条第二款「完全由于」的归因事实（三项列举事由各自的因果贡献、列举之外
    其他原因如船方维护过失的因果贡献，以及各命题是已证明、已排除还是真伪不明）、
    「第三人故意」「管理部门疏忽或者其他过错」、第二百二十八条「无法合理分开」、
    第二百二十九条「国家有关规定」、第二百三十六条「已经赔付」「第三人赔付」等属外部
    事实或者授权立法，以 `OilCausationEvidence` 三值证明状态、布尔项或者外部输入记录。
    归因事实一旦输入，`oilDamageFullyAttributed`／`oilAttributionFinding` 与
    `ownerExemptFromOilLiability` 在模型内确定地消费它们；真伪不明（`unknown`）不按已证明
    处理，不能得出免责。
3. 第二百三十二条、第二百三十八条所列人员的身份、是否「经船舶所有人同意或者按照政府
   主管部门的指令」进行救助、是否「为船舶提供服务」等属外部事实。
4. 第二百三十三条的 4,510,000 与 89,770,000 分别对应第（一）项的**基数**与第（二）项的
   **封顶**，已由 `oilLimitBase`、`oilLimitCap` 与阈值 140,119 总吨的定理刻画。
5. **解释空白（`interpretiveGap`）**：第二百二十九条第二款括号「不超过本法第二百三十三条、
   第二百三十九条规定的赔偿责任限额」中，第二百三十九条本身仅转致第十一章而未指明人身
   伤亡限额与非人身伤亡限额如何在燃油污染请求中分配；本模块以非人身伤亡限额承载燃油污染
   财产性损害（`fuelOilPropertyLimit`），人身伤亡请求另受第二百一十九条第一项限额约束，
   不并列为第二种读法，仅登记为口径待解释。
6. 第二百三十六条第二款「在赔付的数额内代位取得该请求人所具有的权利」只建支付额与请求额
   的较小值结构（`subrogatedClaim`），不展开代位权行使程序。
7. 第二百二十九条第三款保险人「援用船舶所有人除破产或者清算之外的理由进行抗辩」按
   `OwnerDefenceReason` 三分，仅记录破产、清算被排除、其他理由可援用的结构，不列举其他
   理由的具体内容。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeOilPollution

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation

/-! ## 一、条文覆盖与章数核算 -/

/-- 第十二章的条文数：十五条（第二百二十五至二百三十九条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 15

/-- 第十二章共十五条。 -/
theorem chapter_article_count : chapterArticleCount = 15 := rfl

/-- 条号是否落在本模块覆盖的第二百二十五至二百三十九条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (225 ≤ n ∧ n ≤ 239)

/-- 边界：第二百二十五条在覆盖内。 -/
theorem article_225_covered : coveredArticle 225 = true := by decide

/-- 边界：第二百三十九条在覆盖内。 -/
theorem article_239_covered : coveredArticle 239 = true := by decide

/-- 边界：第二百二十四条不在覆盖内。 -/
theorem article_224_excluded : coveredArticle 224 = false := by decide

/-! ## 二、第二百二十五条：适用范围与赔偿范围 -/

/-- 第二百二十五条第一款：本章适用于中华人民共和国管辖海域和与海相通的可航水域的
    船舶油污损害赔偿。 -/
@[legal_model]
def withinChapterScope (inJurisdictionWaters : Bool) : Bool := inJurisdictionWaters

/-- 第二百二十五条第二款列举的四类船舶油污损害赔偿范围。 -/
@[legal_auxiliary "第二百二十五条第二款四项赔偿范围的枚举载体，本身不作出法律判断"]
inductive OilDamageHead where
  /-- 第一项：船舶油污造成该船舶之外的财产损害以及由此引起的收入损失。 -/
  | propertyAndIncomeLoss
  /-- 第二项：为防止或者减轻船舶油污损害采取预防措施所发生的费用，以及预防措施造成的损失。 -/
  | preventionMeasures
  /-- 第三项：因油污造成生态环境损害所引起的收入损失。 -/
  | ecologyIncomeLoss
  /-- 第四项：对受污染的生态环境已采取或者将要采取合理恢复措施的费用。 -/
  | restorationMeasures
  deriving DecidableEq, Repr

/-- 第二百二十五条第二款的封闭列举：四项赔偿范围。 -/
@[legal_model]
def oilDamageHeadList : List OilDamageHead :=
  [.propertyAndIncomeLoss, .preventionMeasures, .ecologyIncomeLoss, .restorationMeasures]

/-- 清单恰为四项。 -/
theorem oil_damage_head_list_has_four : oilDamageHeadList.length = 4 := rfl

/-- 四项赔偿范围穷尽第二百二十五条第二款的列举。 -/
theorem every_oil_damage_head_listed (h : OilDamageHead) : h ∈ oilDamageHeadList := by
  cases h <;> decide

/-! ## 三、第二百二十六条：严格责任、三项免责与受害人过错 -/

/-- 第二百二十六条第一款：漏油船舶的船舶所有人承担船舶油污损害赔偿责任。
    责任不以所有人的过错为要件，故对有无过错两种情形都返回真。 -/
@[legal_model]
def ownerLiableForOilDamage (_ownerAtFault : Bool) : Bool := true

/-- **严格责任**：无论船舶所有人有无过错，均承担油污损害赔偿责任。 -/
theorem owner_liable_regardless_of_fault :
    ownerLiableForOilDamage true = true ∧ ownerLiableForOilDamage false = true := by
  decide

/-- 第二百二十六条第二款列举的三项免责事由。 -/
@[legal_auxiliary "第二百二十六条第二款三项免责事由的枚举载体，本身不作出法律判断"]
inductive OilExemptionGround where
  /-- 第一项：战争、武装冲突、恐怖活动或者不可抗拒的自然灾害。 -/
  | warArmedConflictTerrorOrForceMajeure
  /-- 第二项：第三人故意。 -/
  | thirdPartyIntent
  /-- 第三项：负责灯塔或者其他助航设备的管理部门，在执行职责时的疏忽，或者其他过错行为。 -/
  | lighthouseAuthorityFault
  deriving DecidableEq, Repr

/-- 第二百二十六条第二款的封闭列举：三项免责事由。 -/
@[legal_model]
def oilExemptionGroundList : List OilExemptionGround :=
  [.warArmedConflictTerrorOrForceMajeure, .thirdPartyIntent, .lighthouseAuthorityFault]

/-- 免责事由恰为三项。 -/
theorem exemption_ground_list_has_three : oilExemptionGroundList.length = 3 := rfl

/-- 三项免责事由穷尽第二百二十六条第二款的列举（封闭列举，无兜底条款）。 -/
theorem every_exemption_ground_listed (g : OilExemptionGround) :
    g ∈ oilExemptionGroundList := by
  cases g <;> decide

/-- 对某一因果命题的证明状态。船舶所有人依第二百二十六条第二款负证明责任：
    `proved` 已证明成立；`refuted` 已证明不成立；`unknown` 证据不足、真伪不明。
    真伪不明不得按已证明处理。 -/
@[legal_auxiliary "第二百二十六条第二款「完全由于」归因证据的三值证明状态载体"]
inductive OilCausationProof where
  /-- 已证明成立。 -/
  | proved
  /-- 已证明不成立。 -/
  | refuted
  /-- 证据不足，真伪不明。 -/
  | unknown
  deriving DecidableEq, Repr

/-- 第二百二十六条第二款「完全由于下列情形之一造成」的归因证据：
    对三项列举事由各自的因果贡献以及列举事由之外的其他原因（如船舶所有人维护过失）
    的因果贡献，分别记录证明状态。归因事实由外部认定，本结构只承载其证明状态。 -/
@[legal_auxiliary "第二百二十六条第二款三项列举事由与列举外其他原因的因果贡献证明状态载体"]
structure OilCausationEvidence where
  /-- 战争、武装冲突、恐怖活动或者不可抗拒的自然灾害的因果贡献。 -/
  warCause : OilCausationProof
  /-- 第三人故意的因果贡献。 -/
  thirdPartyCause : OilCausationProof
  /-- 灯塔或者其他助航设备管理部门过错的因果贡献。 -/
  lighthouseCause : OilCausationProof
  /-- 三项列举事由之外的其他原因（如船舶所有人维护过失）的因果贡献。 -/
  otherCause : OilCausationProof
  deriving DecidableEq, Repr

/-- 某一列举事由自身的因果贡献证明状态（固定对应三项封闭列举）。 -/
@[legal_model]
def oilCausationOfGround (ev : OilCausationEvidence) : OilExemptionGround → OilCausationProof
  | .warArmedConflictTerrorOrForceMajeure => ev.warCause
  | .thirdPartyIntent => ev.thirdPartyCause
  | .lighthouseAuthorityFault => ev.lighthouseCause

/-- 第二百二十六条第二款「完全由于」某一列举事由造成：该事由的因果贡献已证明，
    其余两项列举事由以及列举之外的其他原因均已证明不成立。
    「完全」同时要求所主张事由成立与排斥其余一切原因，二者缺一不可。 -/
@[legal_model]
def oilDamageFullyAttributedTo (ev : OilCausationEvidence) : OilExemptionGround → Bool
  | .warArmedConflictTerrorOrForceMajeure =>
      decide (ev.warCause = .proved ∧ ev.thirdPartyCause = .refuted ∧
        ev.lighthouseCause = .refuted ∧ ev.otherCause = .refuted)
  | .thirdPartyIntent =>
      decide (ev.thirdPartyCause = .proved ∧ ev.warCause = .refuted ∧
        ev.lighthouseCause = .refuted ∧ ev.otherCause = .refuted)
  | .lighthouseAuthorityFault =>
      decide (ev.lighthouseCause = .proved ∧ ev.warCause = .refuted ∧
        ev.thirdPartyCause = .refuted ∧ ev.otherCause = .refuted)

/-- 是否存在某一列举事由，使损害被认定为「完全由于」该事由造成。
    对 `oilExemptionGroundList` 的三项封闭列举逐项核查，穷尽性进入归因判断。 -/
@[legal_model]
def oilDamageFullyAttributed (ev : OilCausationEvidence) : Bool :=
  oilExemptionGroundList.any (fun g => oilDamageFullyAttributedTo ev g)

/-- 已证明成立因果贡献的列举事由数目。 -/
@[legal_model]
def provedListedCauseCount (ev : OilCausationEvidence) : Nat :=
  (if ev.warCause = .proved then 1 else 0) +
    (if ev.thirdPartyCause = .proved then 1 else 0) +
      (if ev.lighthouseCause = .proved then 1 else 0)

/-- 第二百二十六条第二款因果归因审查的结论。 -/
@[legal_auxiliary "第二百二十六条第二款完全归因、共同致因、仅列举外原因与证据不足四类归因审查结论枚举"]
inductive OilAttributionFinding where
  /-- 已证明损害完全由列举事由 `g` 造成。 -/
  | fullyAttributed (g : OilExemptionGround)
  /-- 共同致因：两个以上原因（两个以上列举事由，或一列举事由加列举外原因）已证明有因果贡献。 -/
  | concurrentCauses
  /-- 三项列举事由均已排除，损害已证明仅由列举之外的原因造成。 -/
  | nonListedCauseOnly
  /-- 证据不足：不能认定完全归因，也不能认定共同致因或仅列举外原因。 -/
  | insufficientEvidence
  deriving DecidableEq, Repr

/-- 第二百二十六条第二款因果归因的分类核查，逐项区分完全归因、共同致因、仅列举外原因与证据不足：
    - 某一列举事由被完全归因 → `fullyAttributed g`；
    - 至少两个原因已证明有因果贡献 → `concurrentCauses`；
    - 列举事由均未证明成立、仅列举外原因已证明成立 → `nonListedCauseOnly`；
    - 其余（含所主张事由真伪不明、其他原因真伪不明）→ `insufficientEvidence`。 -/
@[legal_model]
def oilAttributionFinding (ev : OilCausationEvidence) : OilAttributionFinding :=
  if oilDamageFullyAttributedTo ev .warArmedConflictTerrorOrForceMajeure then
    .fullyAttributed .warArmedConflictTerrorOrForceMajeure
  else if oilDamageFullyAttributedTo ev .thirdPartyIntent then
    .fullyAttributed .thirdPartyIntent
  else if oilDamageFullyAttributedTo ev .lighthouseAuthorityFault then
    .fullyAttributed .lighthouseAuthorityFault
  else if 2 ≤ provedListedCauseCount ev ||
      (1 ≤ provedListedCauseCount ev && ev.otherCause = .proved) then
    .concurrentCauses
  else if provedListedCauseCount ev = 0 && ev.otherCause = .proved then
    .nonListedCauseOnly
  else
    .insufficientEvidence

/-- 「完全归因」的封闭列举展开：完全归因于三项列举事由之一，当且仅当清单中存在
    一项被认定为完全归因。 -/
theorem oil_damage_fully_attributed_iff_exists_listed (ev : OilCausationEvidence) :
    oilDamageFullyAttributed ev = true ↔
      ∃ g ∈ oilExemptionGroundList, oilDamageFullyAttributedTo ev g = true := by
  unfold oilDamageFullyAttributed
  rw [List.any_eq_true]

/-- 第二百二十六条第二款的局部免责要件合取（不含「完全由于」归因认定）：
    针对生态环境损害、已经及时采取合理措施、仍不能避免。
    本定义只承载三要件合取，不单独作出免责判断。 -/
@[legal_model]
def ownerOilExemptionLocalConditions (ecologicalDamage : Bool)
    (timelyReasonableMeasures : Bool) (stillUnavoidable : Bool) : Bool :=
  ecologicalDamage && timelyReasonableMeasures && stillUnavoidable

/-- 第二百二十六条第二款：免责以「完全由于」某一列举事由造成（`oilDamageFullyAttributed`）
    与三项局部要件（针对生态环境损害、已及时采取合理措施、仍不能避免，
    `ownerOilExemptionLocalConditions`）同时具备为条件。完全归因认定已接入最终判断：
    共同致因、仅列举外原因或者证据不足均不得认定为免责。 -/
@[legal_model]
def ownerExemptFromOilLiability (ev : OilCausationEvidence)
    (ecologicalDamage : Bool) (timelyReasonableMeasures : Bool)
    (stillUnavoidable : Bool) : Bool :=
  oilDamageFullyAttributed ev &&
    ownerOilExemptionLocalConditions ecologicalDamage timelyReasonableMeasures stillUnavoidable

/-- **免责的充分必要条件**：船舶所有人依第二百二十六条第二款免责，当且仅当损害被认定为
    完全由于三项封闭列举事由之一造成，且局部三要件（生态环境损害、及时合理措施、
    仍不能避免）同时具备。 -/
theorem owner_exempt_iff_full_attribution_and_local_conditions (ev : OilCausationEvidence)
    (e m u : Bool) :
    ownerExemptFromOilLiability ev e m u = true ↔
      oilDamageFullyAttributed ev = true ∧
        ownerOilExemptionLocalConditions e m u = true := by
  unfold ownerExemptFromOilLiability
  cases oilDamageFullyAttributed ev <;> cases ownerOilExemptionLocalConditions e m u <;>
    decide

/-- **必要性（免责 ⇒ 完全归因）**：免责判断为真，则清单中必有某一列举事由被认定为
    损害完全由其造成。 -/
theorem exemption_implies_full_attribution (ev : OilCausationEvidence) (e m u : Bool)
    (h : ownerExemptFromOilLiability ev e m u = true) :
    ∃ g ∈ oilExemptionGroundList, oilDamageFullyAttributedTo ev g = true := by
  rw [owner_exempt_iff_full_attribution_and_local_conditions] at h
  exact (oil_damage_fully_attributed_iff_exists_listed ev).mp h.1

/-- **充分性（完全归因 + 局部三要件 ⇒ 免责）**：损害完全归因于某一列举事由，且局部
    三要件同时具备，则所有人依本款免责。 -/
theorem full_attribution_and_local_conditions_imply_exemption (ev : OilCausationEvidence)
    (e m u : Bool)
    (hg : ∃ g ∈ oilExemptionGroundList, oilDamageFullyAttributedTo ev g = true)
    (hl : ownerOilExemptionLocalConditions e m u = true) :
    ownerExemptFromOilLiability ev e m u = true := by
  rw [owner_exempt_iff_full_attribution_and_local_conditions]
  exact ⟨(oil_damage_fully_attributed_iff_exists_listed ev).mpr hg, hl⟩

/-- 完全归因于某一列举事由，必以该事由自身的因果贡献已证明为必要条件。 -/
theorem fully_attributed_requires_listed_cause_proved (ev : OilCausationEvidence)
    (g : OilExemptionGround) (h : oilDamageFullyAttributedTo ev g = true) :
    oilCausationOfGround ev g = .proved := by
  cases g <;> simp [oilDamageFullyAttributedTo, oilCausationOfGround] at h ⊢ <;> exact h.1

/-- 完全归因要求排斥其余一切原因：列举之外的其他原因必须已被证明不成立。 -/
theorem fully_attributed_requires_other_cause_refuted (ev : OilCausationEvidence)
    (g : OilExemptionGround) (h : oilDamageFullyAttributedTo ev g = true) :
    ev.otherCause = .refuted := by
  cases g <;> simp [oilDamageFullyAttributedTo] at h <;> exact h.2.2.2

/-- 完全归因要求其余列举事由均已被证明不成立。 -/
theorem fully_attributed_requires_other_listed_causes_refuted (ev : OilCausationEvidence)
    (g : OilExemptionGround) (h : oilDamageFullyAttributedTo ev g = true) :
    ∀ h' : OilExemptionGround, h' ≠ g → oilCausationOfGround ev h' = .refuted := by
  cases g <;> simp [oilDamageFullyAttributedTo, oilCausationOfGround] at h ⊢ <;>
    intro h' hne <;> cases h' <;> simp_all

/-- 归因审查结论为「完全归因于 `g`」，则确实存在 `g` 的完全归因认定（结论可靠性）。 -/
theorem finding_fully_attributed_sound (ev : OilCausationEvidence)
    (g : OilExemptionGround) (h : oilAttributionFinding ev = .fullyAttributed g) :
    oilDamageFullyAttributedTo ev g = true := by
  obtain ⟨w, t, l, o⟩ := ev
  cases w <;> cases t <;> cases l <;> cases o <;>
    cases g <;> simp_all [oilAttributionFinding, oilDamageFullyAttributedTo, provedListedCauseCount]

/-- 若 `g` 的完全归因认定成立，则归因审查结论必为「完全归因于 `g`」（结论完备性）。 -/
theorem fully_attributed_implies_finding (ev : OilCausationEvidence)
    (g : OilExemptionGround) (h : oilDamageFullyAttributedTo ev g = true) :
    oilAttributionFinding ev = .fullyAttributed g := by
  obtain ⟨w, t, l, o⟩ := ev
  cases w <;> cases t <;> cases l <;> cases o <;>
    cases g <;> simp_all [oilAttributionFinding, oilDamageFullyAttributedTo]

/-- 归因审查结论为「共同致因」时，不论局部三要件如何，均不得认定为免责。 -/
theorem concurrent_causes_not_exempt (ev : OilCausationEvidence) (e m u : Bool)
    (h : oilAttributionFinding ev = .concurrentCauses) :
    ownerExemptFromOilLiability ev e m u = false := by
  obtain ⟨w, t, l, o⟩ := ev
  cases w <;> cases t <;> cases l <;> cases o <;>
    simp_all [oilAttributionFinding, provedListedCauseCount, oilDamageFullyAttributed,
      oilDamageFullyAttributedTo, oilExemptionGroundList, ownerExemptFromOilLiability,
      ownerOilExemptionLocalConditions]

/-- 归因审查结论为「证据不足」时，不论局部三要件如何，均不得认定为免责。 -/
theorem insufficient_evidence_not_exempt (ev : OilCausationEvidence) (e m u : Bool)
    (h : oilAttributionFinding ev = .insufficientEvidence) :
    ownerExemptFromOilLiability ev e m u = false := by
  obtain ⟨w, t, l, o⟩ := ev
  cases w <;> cases t <;> cases l <;> cases o <;>
    simp_all [oilAttributionFinding, provedListedCauseCount, oilDamageFullyAttributed,
      oilDamageFullyAttributedTo, oilExemptionGroundList, ownerExemptFromOilLiability,
      ownerOilExemptionLocalConditions]

/-- 归因审查结论为「仅列举外原因」时，不论局部三要件如何，均不得依本款免责。 -/
theorem non_listed_cause_only_not_exempt (ev : OilCausationEvidence) (e m u : Bool)
    (h : oilAttributionFinding ev = .nonListedCauseOnly) :
    ownerExemptFromOilLiability ev e m u = false := by
  obtain ⟨w, t, l, o⟩ := ev
  cases w <;> cases t <;> cases l <;> cases o <;>
    simp_all [oilAttributionFinding, provedListedCauseCount, oilDamageFullyAttributed,
      oilDamageFullyAttributedTo, oilExemptionGroundList, ownerExemptFromOilLiability,
      ownerOilExemptionLocalConditions]

/-- 免责判断为真，则归因审查结论必为某一列举事由的「完全归因」。 -/
theorem exemption_implies_finding_fully_attributed (ev : OilCausationEvidence) (e m u : Bool)
    (h : ownerExemptFromOilLiability ev e m u = true) :
    ∃ g : OilExemptionGround, oilAttributionFinding ev = .fullyAttributed g := by
  have hfull := (owner_exempt_iff_full_attribution_and_local_conditions ev e m u).mp h |>.1
  obtain ⟨g, _, hg⟩ := (oil_damage_fully_attributed_iff_exists_listed ev).mp hfull
  exact ⟨g, fully_attributed_implies_finding ev g hg⟩

/-- **接入归因审查结论后的免责充要条件**：免责为真，当且仅当归因审查结论为某一列举
    事由的完全归因，且局部三要件同时具备。 -/
theorem owner_exempt_iff_finding_fully_attributed_and_local (ev : OilCausationEvidence)
    (e m u : Bool) :
    ownerExemptFromOilLiability ev e m u = true ↔
      (∃ g : OilExemptionGround, oilAttributionFinding ev = .fullyAttributed g) ∧
        ownerOilExemptionLocalConditions e m u = true := by
  constructor
  · intro h
    exact ⟨exemption_implies_finding_fully_attributed ev e m u h,
      ((owner_exempt_iff_full_attribution_and_local_conditions ev e m u).mp h).2⟩
  · rintro ⟨⟨g, hg⟩, hl⟩
    rw [owner_exempt_iff_full_attribution_and_local_conditions]
    exact ⟨(oil_damage_fully_attributed_iff_exists_listed ev).mpr
      ⟨g, every_exemption_ground_listed g, finding_fully_attributed_sound ev g hg⟩, hl⟩

/-- 免责仅在生态环境损害的范围内成立：非生态环境损害不得引用三项事由免责。 -/
theorem exemption_requires_ecological_damage (ev : OilCausationEvidence) (m u : Bool) :
    ownerExemptFromOilLiability ev false m u = false := by
  simp [ownerExemptFromOilLiability, ownerOilExemptionLocalConditions]

/-- 免责以已及时采取合理措施为前提。 -/
theorem exemption_requires_timely_reasonable_measures (ev : OilCausationEvidence)
    (e u : Bool) :
    ownerExemptFromOilLiability ev e false u = false := by
  simp [ownerExemptFromOilLiability, ownerOilExemptionLocalConditions]

/-- 免责以采取合理措施后仍不能避免损害为前提。 -/
theorem exemption_requires_unavoidable (ev : OilCausationEvidence) (e m : Bool) :
    ownerExemptFromOilLiability ev e m false = false := by
  simp [ownerExemptFromOilLiability, ownerOilExemptionLocalConditions]

/-- 单独由某一列举事由造成（其余原因均已排除）的归因证据。 -/
@[legal_auxiliary "三项列举事由分别单独致害的归因证据样例载体"]
def soleListedCauseEvidence : OilExemptionGround → OilCausationEvidence
  | .warArmedConflictTerrorOrForceMajeure =>
      { warCause := .proved, thirdPartyCause := .refuted, lighthouseCause := .refuted,
        otherCause := .refuted }
  | .thirdPartyIntent =>
      { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
        otherCause := .refuted }
  | .lighthouseAuthorityFault =>
      { warCause := .refuted, thirdPartyCause := .refuted, lighthouseCause := .proved,
        otherCause := .refuted }

/-- 三项列举事由中的任一项，在单独致害且其余原因均已排除、局部三要件全为真时，
    均可支持免责。 -/
theorem every_listed_ground_can_ground_exemption (g : OilExemptionGround) :
    oilDamageFullyAttributed (soleListedCauseEvidence g) = true ∧
      ownerExemptFromOilLiability (soleListedCauseEvidence g) true true true = true := by
  cases g <;> decide

/-- **反例对照（第三人故意单独致害 对 第三人故意叠加船方维护过失）**：
    两者局部三要件输入同为真（针对生态环境损害、已经及时采取合理措施、仍不能避免），
    仅有第三人故意已证明且其余原因均排除的，可依本款免责；第三人故意已证明但船方
    维护过失（列举之外的其他原因）也已证明的，属共同致因，不得免责。 -/
theorem third_party_intent_sole_cause_exempt_but_concurrent_owner_fault_not_exempt :
    ownerExemptFromOilLiability
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .refuted } true true true = true ∧
      ownerExemptFromOilLiability
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .proved } true true true = false ∧
      oilAttributionFinding
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .refuted } = .fullyAttributed .thirdPartyIntent ∧
      oilAttributionFinding
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .proved } = .concurrentCauses := by
  decide

/-- **缺证不得免责（所主张事由真伪不明）**：第三人故意的因果贡献真伪不明，即使其余
    原因均已排除、局部三要件全为真，也不得认定为免责。 -/
theorem third_party_intent_unknown_not_exempt :
    ownerExemptFromOilLiability
        { warCause := .refuted, thirdPartyCause := .unknown, lighthouseCause := .refuted,
          otherCause := .refuted } true true true = false ∧
      oilAttributionFinding
        { warCause := .refuted, thirdPartyCause := .unknown, lighthouseCause := .refuted,
          otherCause := .refuted } = .insufficientEvidence := by
  decide

/-- **缺证不得免责（未能排除其他原因）**：第三人故意已证明，但列举之外的其他原因
    真伪不明（不能排除共同致因），同样不得认定为免责。 -/
theorem third_party_intent_with_unknown_other_cause_not_exempt :
    ownerExemptFromOilLiability
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .unknown } true true true = false ∧
      oilAttributionFinding
        { warCause := .refuted, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .unknown } = .insufficientEvidence := by
  decide

/-- **共同致因（两项列举事由并存）**：战争与第三人故意同时被证明有因果贡献的，
    不得依本款免责。 -/
theorem war_and_third_party_intent_concurrent_not_exempt :
    ownerExemptFromOilLiability
        { warCause := .proved, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .refuted } true true true = false ∧
      oilAttributionFinding
        { warCause := .proved, thirdPartyCause := .proved, lighthouseCause := .refuted,
          otherCause := .refuted } = .concurrentCauses := by
  decide

/-- **仅列举外原因**：三项列举事由均已排除，损害已被证明仅由列举之外的原因造成的，
    不属于本款免责范围。 -/
theorem sole_non_listed_cause_not_exempt :
    ownerExemptFromOilLiability
        { warCause := .refuted, thirdPartyCause := .refuted, lighthouseCause := .refuted,
          otherCause := .proved } true true true = false ∧
      oilAttributionFinding
        { warCause := .refuted, thirdPartyCause := .refuted, lighthouseCause := .refuted,
          otherCause := .proved } = .nonListedCauseOnly := by
  decide

/-- 第二百二十六条第三款：油污损害全部或者部分因受害人过错造成的，可以全部或者部分
    免除对该受害人的赔偿责任。 -/
@[legal_auxiliary "受害人过错程度（无过错、部分过错、全部过错）的枚举载体"]
inductive VictimFaultDegree where
  /-- 受害人无过错。 -/
  | noFault
  /-- 受害人部分过错。 -/
  | partialFault
  /-- 受害人全部过错。 -/
  | fullFault
  deriving DecidableEq, Repr

/-- 第二百二十六条第三款：受害人部分或者全部过错均可导致对受害人责任的减免。 -/
@[legal_model]
def victimFaultReducesLiability : VictimFaultDegree → Bool
  | .noFault => false
  | .partialFault => true
  | .fullFault => true

/-- 受害人部分过错或者全部过错都可以减免所有人的赔偿责任。 -/
theorem victim_fault_full_or_partial_reduces :
    victimFaultReducesLiability .partialFault = true ∧
      victimFaultReducesLiability .fullFault = true := by
  decide

/-- 受害人无过错时不得减免赔偿责任。 -/
theorem no_victim_fault_no_reduction :
    victimFaultReducesLiability .noFault = false := rfl

/-! ## 四、第二百三十三条：油污损害的独立吨位限额 -/

/-- 第二百三十三条第一项：5000 总吨以下船舶的赔偿责任限额基数（4,510,000 计算单位）。 -/
@[legal_model]
def oilLimitBase : Nat := 4510000

/-- 第二百三十三条第二项：超过 5000 总吨的部分每增加 1 总吨增加的数额（631 计算单位）。 -/
@[legal_model]
def oilLimitPerTon : Nat := 631

/-- 第二百三十三条第二项：赔偿责任限额在任何情况下的封顶值（89,770,000 计算单位）。 -/
@[legal_model]
def oilLimitCap : Nat := 89770000

/-- 第二百三十三条第一项与第二项的分界吨位：5000 总吨。 -/
@[legal_model]
def oilLimitThresholdTonnage : Nat := 5000

/-- 第二百三十三条：船舶载运油类造成油污损害的，船舶所有人对每一次事故的赔偿责任限额。
    5000 总吨以下为 4,510,000 计算单位；超过 5000 总吨的部分每总吨增加 631 计算单位，
    但任何情况下不超过 89,770,000 计算单位。公式对任意总吨位以截断减法定义，
    5000 总吨以下部分自然为零。 -/
@[legal_model]
def oilTonnageLimit (tons : Nat) : Nat :=
  min (oilLimitBase + oilLimitPerTon * (tons - oilLimitThresholdTonnage)) oilLimitCap

/-- 第二百三十三条的数值锚点：451 万基数、631 每吨、8977 万封顶、5000 总吨分界。 -/
theorem oil_limit_base_values :
    oilLimitBase = 4510000 ∧ oilLimitPerTon = 631 ∧
      oilLimitCap = 89770000 ∧ oilLimitThresholdTonnage = 5000 := by
  decide

/-- 5000 总吨（分界吨位）：限额为 4,510,000 计算单位。 -/
theorem oil_limit_5000 : oilTonnageLimit 5000 = 4510000 := by
  decide

/-- 5001 总吨（进入累加段第一吨）：限额为 4,510,631 计算单位。 -/
theorem oil_limit_5001 : oilTonnageLimit 5001 = 4510631 := by
  decide

/-- 封顶阈值下界：140,118 总吨时限额 89,769,458，尚未封顶。 -/
theorem oil_limit_140118_below_cap : oilTonnageLimit 140118 = 89769458 := by
  decide

/-- 封顶阈值首吨：140,119 总吨时限额恰为 89,770,000 计算单位。 -/
theorem oil_limit_140119_cap : oilTonnageLimit 140119 = 89770000 := by
  decide

/-- **封顶阈值是紧的**：140,118 总吨尚未封顶、140,119 总吨恰好达到封顶，
    即 140,119 总吨是限额封顶的首个总吨位。 -/
theorem oil_limit_cap_threshold_is_tight :
    oilTonnageLimit 140118 < oilLimitCap ∧ oilTonnageLimit 140119 = oilLimitCap := by
  decide

/-- 5000 总吨以下的船舶一律按基数 4,510,000 计算单位。 -/
theorem oil_limit_at_or_below_threshold {tons : Nat} (h : tons ≤ 5000) :
    oilTonnageLimit tons = oilLimitBase := by
  unfold oilTonnageLimit
  have h0 : tons - oilLimitThresholdTonnage = 0 := by
    unfold oilLimitThresholdTonnage
    omega
  rw [h0]
  unfold oilLimitBase oilLimitPerTon oilLimitCap
  decide

/-- 自 140,119 总吨起限额一律封顶于 89,770,000 计算单位。 -/
theorem oil_limit_capped_from_threshold {tons : Nat} (h : 140119 ≤ tons) :
    oilTonnageLimit tons = oilLimitCap := by
  unfold oilTonnageLimit
  have hcap : oilLimitCap ≤
      oilLimitBase + oilLimitPerTon * (tons - oilLimitThresholdTonnage) := by
    unfold oilLimitCap oilLimitBase oilLimitPerTon oilLimitThresholdTonnage
    omega
  rw [Nat.min_eq_right hcap]

/-- 油污限额随总吨位单调不减。 -/
theorem oil_limit_monotone {a b : Nat} (h : a ≤ b) :
    oilTonnageLimit a ≤ oilTonnageLimit b := by
  unfold oilTonnageLimit
  have hsub : a - oilLimitThresholdTonnage ≤ b - oilLimitThresholdTonnage := by
    unfold oilLimitThresholdTonnage
    omega
  have hm : oilLimitBase + oilLimitPerTon * (a - oilLimitThresholdTonnage) ≤
      oilLimitBase + oilLimitPerTon * (b - oilLimitThresholdTonnage) := by
    unfold oilLimitBase oilLimitPerTon
    omega
  rcases Nat.le_total
      (oilLimitBase + oilLimitPerTon * (a - oilLimitThresholdTonnage)) oilLimitCap with ha | ha
  · rw [Nat.min_eq_left ha]
    exact Nat.le_min.mpr ⟨hm, ha⟩
  · rw [Nat.min_eq_right ha]
    have hb : oilLimitCap ≤
        oilLimitBase + oilLimitPerTon * (b - oilLimitThresholdTonnage) :=
      Nat.le_trans ha hm
    rw [Nat.min_eq_right hb]
    exact Nat.le_refl _

/-- 在 5000 至 140,118 总吨的未封顶段内，油污限额为斜率 631 的线性函数：
    `limit b = limit a + 631 * (b - a)`。 -/
theorem oil_limit_linear_within_tier {a b : Nat} (ha : 5000 ≤ a)
    (hb : b ≤ 140118) (hab : a ≤ b) :
    oilTonnageLimit b = oilTonnageLimit a + 631 * (b - a) := by
  have hca : oilLimitBase + oilLimitPerTon * (a - oilLimitThresholdTonnage) ≤ oilLimitCap := by
    unfold oilLimitBase oilLimitPerTon oilLimitCap oilLimitThresholdTonnage
    omega
  have hcb : oilLimitBase + oilLimitPerTon * (b - oilLimitThresholdTonnage) ≤ oilLimitCap := by
    unfold oilLimitBase oilLimitPerTon oilLimitCap oilLimitThresholdTonnage
    omega
  unfold oilTonnageLimit
  rw [Nat.min_eq_left hcb, Nat.min_eq_left hca]
  unfold oilLimitBase oilLimitPerTon oilLimitThresholdTonnage
  omega

/-- 第二百三十三条限额可按第三百零六条第二款换算为人民币分。 -/
@[legal_model]
def oilLimitRmbFen (rate : SdrRate) (tons : Nat) : Nat :=
  sdrToRmbFen rate (oilTonnageLimit tons)

/-- 油污限额的 SDR 换算随总吨位单调不减（复用 `MaritimeCore.sdr_monotone`）。 -/
theorem oil_limit_rmb_monotone (rate : SdrRate) {a b : Nat} (h : a ≤ b) :
    oilLimitRmbFen rate a ≤ oilLimitRmbFen rate b :=
  sdr_monotone rate (oil_limit_monotone h)

/-- 第二百一十七条第二项：第十二章第二节的船舶油类污染损害责任请求不适用
    第十一章的一般责任限制。 -/
@[legal_model]
def generalLimitationCoversOilPollution (isSectionTwoOilClaim : Bool) : Bool :=
  !isSectionTwoOilClaim

/-- 第二节的油类污染损害请求被排除在第十一章一般责任限制之外（第二百一十七条第二项）。 -/
theorem section_two_oil_claim_excluded_from_general_limit :
    generalLimitationCoversOilPollution true = false := rfl

/-- **两套独立限额体系**：油污限额（第233条）与一般限额（第219条第二项）在不同吨位
    上数值不同，且 500,000 总吨时一般限额已超过油污封顶值，二者不可相互替代。 -/
theorem oil_limit_independent_of_general_limit :
    oilTonnageLimit 5000 = 4510000 ∧
      nonPersonalInjuryTonnageLimit 5000 = 2200000 ∧
      oilTonnageLimit 140119 = 89770000 ∧
      nonPersonalInjuryTonnageLimit 140119 = 38223800 ∧
      oilTonnageLimit 500000 = 89770000 ∧
      nonPersonalInjuryTonnageLimit 500000 = 110200000 ∧
      oilTonnageLimit 5000 ≠ nonPersonalInjuryTonnageLimit 5000 := by
  decide

/-- 一般限额在超大吨位时可以高于油污限额的封顶值：两套限额各有其计算式。 -/
theorem general_limit_can_exceed_oil_cap :
    oilTonnageLimit 500000 < nonPersonalInjuryTonnageLimit 500000 := by
  decide

/-! ## 五、第二百二十七条失权与第二百二十八条连带责任 -/

/-- 第二百二十七条：油污损害因船舶所有人故意或者明知可能造成损害而轻率地作为或者
    不作为造成的，所有人不得限制赔偿责任。 -/
@[legal_model]
def ownerOilLimitationAvailable (intentionalOrReckless : Bool) : Bool :=
  !intentionalOrReckless

/-- 失权与可限制的对照：故意或者轻率时不得限制，否则可以限制。 -/
theorem oil_limitation_bar_iff :
    ownerOilLimitationAvailable true = false ∧
      ownerOilLimitationAvailable false = true := by
  decide

/-- 第二百二十八条第一款：两艘及以上船舶造成油污损害，对无法合理分开的损害承担
    连带责任；单船或者损害可以合理分开时不适用连带责任。 -/
@[legal_model]
def jointAndSeveralOilLiability (shipCount : Nat) (indivisible : Bool) : Bool :=
  decide (2 ≤ shipCount) && indivisible

/-- 两艘及以上船舶且损害无法合理分开时成立连带责任。 -/
theorem two_or_more_ships_joint_liability :
    jointAndSeveralOilLiability 2 true = true ∧
      jointAndSeveralOilLiability 1 true = false := by
  decide

/-- 第二百二十八条第二款：连带责任不改变被索赔船舶所有人依照本章享有的油污限额。 -/
@[legal_model]
def liableOwnerOilCap (_jointLiability : Bool) (tons : Nat) : Nat :=
  oilTonnageLimit tons

/-- 无论是否成立连带责任，被索赔所有人的油污限额均为第二百三十三条的限额。 -/
theorem joint_liability_keeps_oil_limitation (tons : Nat) :
    liableOwnerOilCap true tons = oilTonnageLimit tons ∧
      liableOwnerOilCap false tons = oilTonnageLimit tons := by
  exact ⟨rfl, rfl⟩

/-! ## 六、第二百三十一、二百三十二条：第二节的适用范围、油类定义与免责人员 -/

/-- 第二百三十一条第一款：船舶载运散装油类造成的油污损害责任适用第二节。 -/
@[legal_model]
def sectionTwoCoversBulkOilCarriage (bulkOilCarriage : Bool) : Bool := bulkOilCarriage

/-- 载运散装油类的船舶适用第二节；非散装油类运输不适用。 -/
theorem section_two_covers_bulk_oil_carriage :
    sectionTwoCoversBulkOilCarriage true = true ∧
      sectionTwoCoversBulkOilCarriage false = false := by
  decide

/-- 第二百三十一条第三款：本节所称油类，是指作为运输货物或者船舶燃料的任何持久性
    烃类矿物油，包括润滑油。 -/
@[legal_model]
def isSectionTwoOil (isPersistentHydrocarbonMineralOilCargoOrFuel : Bool) : Bool :=
  isPersistentHydrocarbonMineralOilCargoOrFuel

/-- 持久性烃类矿物油（作货物或者船舶燃料）属于本节油类，包括润滑油。 -/
theorem section_two_oil_defined_by_persistence :
    isSectionTwoOil true = true ∧ isSectionTwoOil false = false := by
  decide

/-- 第二百三十二条列举的六类对船舶油类污染损害不承担赔偿责任的人员。 -/
@[legal_auxiliary "第二百三十二条六类免责人员的枚举载体，本身不作出法律判断"]
inductive SectionTwoExemptPerson where
  /-- 第一项：船舶所有人的受雇人或者代理人。 -/
  | ownerEmployeeOrAgent
  /-- 第二项：引航员或者除船员外为船舶提供服务的其他任何人。 -/
  | pilotOrServiceProvider
  /-- 第三项：船舶承租人、船舶经营人或者船舶管理人。 -/
  | chartererOperatorOrManager
  /-- 第四项：经船舶所有人同意或者按照政府主管部门的指令进行救助作业的任何人。 -/
  | consentedSalvor
  /-- 第五项：除船舶所有人外，采取预防措施的任何人。 -/
  | preventionMeasuresTaker
  /-- 第六项：本条第三项至第五项规定人员的受雇人或者代理人。 -/
  | employeesOrAgentsOfThreeToFive
  deriving DecidableEq, Repr

/-- 第二百三十二条的封闭列举：六类免责人员。 -/
@[legal_model]
def sectionTwoExemptPersonList : List SectionTwoExemptPerson :=
  [.ownerEmployeeOrAgent, .pilotOrServiceProvider, .chartererOperatorOrManager,
   .consentedSalvor, .preventionMeasuresTaker, .employeesOrAgentsOfThreeToFive]

/-- 清单恰为六类。 -/
theorem section_two_exempt_person_list_has_six :
    sectionTwoExemptPersonList.length = 6 := rfl

/-- 六类人员穷尽第二百三十二条的列举。 -/
theorem every_section_two_exempt_person_listed (p : SectionTwoExemptPerson) :
    p ∈ sectionTwoExemptPersonList := by
  cases p <;> decide

/-- 第二百三十二条、第二百三十八条的但书：损害因本人故意或者明知可能造成损害而轻率地
    作为或者不作为造成的，不受免责保护；其他情形下列举人员受免责保护。 -/
@[legal_model]
def exemptPersonShielded (isListed : Bool) (ownIntentOrReckless : Bool) : Bool :=
  isListed && !ownIntentOrReckless

/-- 列举人员无本人故意或者轻率行为的，受免责保护。 -/
theorem listed_person_without_own_intent_is_shielded :
    exemptPersonShielded true false = true := rfl

/-- 列举人员有本人故意或者轻率行为的，不受免责保护。 -/
theorem listed_person_with_own_intent_or_recklessness_bears_liability :
    exemptPersonShielded true true = false := rfl

/-- 不在清单内的人员不适用该条免责保护。 -/
theorem unlisted_person_not_shielded :
    exemptPersonShielded false false = false := rfl

/-! ## 七、第二百三十七、二百三十九条：第三节燃油污染与第239条合流 -/

/-- 第二百三十七条第一款：第二节船舶装载的非持久性燃油，以及第二节船舶以外的其他
    船舶装载的燃油造成的油污损害责任，适用第三节。 -/
@[legal_model]
def sectionThreeCoversFuelOil (isFuelOil : Bool) (nonPersistent : Bool)
    (sectionTwoShip : Bool) : Bool :=
  isFuelOil && (nonPersistent || !sectionTwoShip)

/-- 第三节覆盖：第二节船舶的非持久性燃油、其他船舶的燃油；第二节船舶的持久性燃油
    不落入第三节。 -/
theorem section_three_covers_non_persistent_or_other_ship_fuel :
    sectionThreeCoversFuelOil true true true = true ∧
      sectionThreeCoversFuelOil true false false = true ∧
      sectionThreeCoversFuelOil true false true = false := by
  decide

/-- 第二百三十七条第三款：本节关于船舶所有人的规定，适用于光船承租人、船舶经营人和
    船舶管理人。 -/
@[legal_model]
def fuelOilOwnerProvisionsApply (isShipowner isBareboatCharterer isOperator isManager : Bool) : Bool :=
  isShipowner || isBareboatCharterer || isOperator || isManager

/-- 所有人的规定延伸适用于光船承租人、船舶经营人和船舶管理人。 -/
theorem fuel_oil_owner_provisions_extend_to_charterer_operator_manager :
    fuelOilOwnerProvisionsApply true false false false = true ∧
      fuelOilOwnerProvisionsApply false true false false = true ∧
      fuelOilOwnerProvisionsApply false false true false = true ∧
      fuelOilOwnerProvisionsApply false false false true = true := by
  decide

/-- 第二百三十七条第二款：本节所称燃油，是指作为船舶燃料的烃类矿物油，包括润滑油。 -/
@[legal_model]
def isFuelOil (isHydrocarbonMineralOilShipFuel : Bool) : Bool :=
  isHydrocarbonMineralOilShipFuel

/-- 作为船舶燃料的烃类矿物油属于燃油，包括润滑油。 -/
theorem fuel_oil_defined_by_ship_fuel :
    isFuelOil true = true ∧ isFuelOil false = false := by
  decide

/-- 第二百三十八条列举的六类对燃油污染损害不承担赔偿责任的人员。 -/
@[legal_auxiliary "第二百三十八条六类免责人员的枚举载体，本身不作出法律判断"]
inductive SectionThreeExemptPerson where
  /-- 第一项：船舶所有人的受雇人或者代理人。 -/
  | ownerEmployeeOrAgent
  /-- 第二项：引航员或者除船员外为船舶提供服务的其他任何人。 -/
  | pilotOrServiceProvider
  /-- 第三项：船舶航次承租人或者定期承租人。 -/
  | voyageOrTimeCharterer
  /-- 第四项：经船舶所有人同意或者按照政府主管部门的指令进行救助作业的任何人。 -/
  | consentedSalvor
  /-- 第五项：除船舶所有人外，采取预防措施的任何人。 -/
  | preventionMeasuresTaker
  /-- 第六项：本条第三项至第五项规定人员的受雇人或者代理人。 -/
  | employeesOrAgentsOfThreeToFive
  deriving DecidableEq, Repr

/-- 第二百三十八条的封闭列举：六类免责人员。 -/
@[legal_model]
def sectionThreeExemptPersonList : List SectionThreeExemptPerson :=
  [.ownerEmployeeOrAgent, .pilotOrServiceProvider, .voyageOrTimeCharterer,
   .consentedSalvor, .preventionMeasuresTaker, .employeesOrAgentsOfThreeToFive]

/-- 清单恰为六类。 -/
theorem section_three_exempt_person_list_has_six :
    sectionThreeExemptPersonList.length = 6 := rfl

/-- 六类人员穷尽第二百三十八条的列举。 -/
theorem every_section_three_exempt_person_listed (p : SectionThreeExemptPerson) :
    p ∈ sectionThreeExemptPersonList := by
  cases p <;> decide

/-- 第二百三十九条第一款：本节规定的燃油污染损害赔偿责任限额适用第十一章的规定。 -/
@[legal_model]
def fuelOilLimitUsesChapter11 : Bool := true

/-- 燃油污染损害赔偿责任限额适用第十一章。 -/
theorem fuel_oil_limit_uses_chapter11_rule : fuelOilLimitUsesChapter11 = true := rfl

/-- 燃油污染损害赔偿限额以第十一章第二百一十九条非人身伤亡限额为对照口径
    （财产性油污损害；人身伤亡请求另受第二百一十九条第一项限额约束）。 -/
@[legal_model]
def fuelOilPropertyLimit (tons : Nat) : Nat :=
  nonPersonalInjuryTonnageLimit tons

/-- 以 5000 总吨为例：燃油污染适用一般限额 2,200,000，不适用油污独立限额
    4,510,000，两者不相等。 -/
theorem fuel_oil_claim_not_under_oil_tonnage_limit :
    fuelOilPropertyLimit 5000 = 2200000 ∧
      oilTonnageLimit 5000 = 4510000 ∧
      fuelOilPropertyLimit 5000 ≠ oilTonnageLimit 5000 := by
  decide

/-- 第二百三十九条第二款：同一事故的燃油污染损害与第二百一十六条规定的其他可限制
    损害赔偿，责任人在同一赔偿责任限额内限制赔偿责任。 -/
@[legal_model]
def fusedLimitPayout (limit fuelOilClaims otherClaims : Nat) : Nat :=
  min limit (fuelOilClaims + otherClaims)

/-- **第239条合流**：燃油污染损害与其他可限制损害赔偿合并计算，共用第二百一十九条的
    同一限额；两类请求之和超过限额时按限额受偿。 -/
theorem fuel_oil_and_other_claims_fuse_into_same_limit (limit f o : Nat) :
    fusedLimitPayout limit f o = min limit (f + o) ∧
      (limit < f + o → fusedLimitPayout limit f o = limit) := by
  constructor
  · rfl
  · intro h
    unfold fusedLimitPayout
    exact Nat.min_eq_left (Nat.le_of_lt h)

/-! ## 八、第二百二十九条：强制保险、直接诉权与保险人抗辩 -/

/-- 第二百二十九条第一款：国家建立船舶油污损害责任保险制度，船舶所有人应当按照
    国家有关规定投保船舶油污损害民事责任保险或者取得相应财务保证。 -/
@[legal_model]
def ownerMustInsureOrGuarantee : Bool := true

/-- 船舶所有人负有为油污损害投保责任保险或者取得财务保证的义务。 -/
theorem mandatory_oil_pollution_insurance : ownerMustInsureOrGuarantee = true := rfl

/-- 第二百二十九条第二款：油污损害赔偿请求可以直接向船舶所有人的责任保险人或者
    财务保证人提出。 -/
@[legal_model]
def directActionAgainstInsurer (isOilPollutionClaim : Bool) : Bool := isOilPollutionClaim

/-- 油污损害赔偿请求人对责任保险人或者财务保证人享有直接诉权。 -/
theorem direct_action_available : directActionAgainstInsurer true = true := rfl

/-- 第二百二十九条第二款后段：责任保险人、财务保证人承担的赔偿责任不超过
    第二百三十三条、第二百三十九条规定的赔偿责任限额。 -/
@[legal_model]
def insurerOilLiabilityCap (isSectionTwoOil : Bool) (tons : Nat) : Nat :=
  if isSectionTwoOil then oilTonnageLimit tons else fuelOilPropertyLimit tons

/-- 保险人对第二节油类污染按油污独立限额、对第三节燃油污染按第十一章一般限额承担
    直接诉权责任。 -/
theorem insurer_liable_within_oil_or_fuel_limit (tons : Nat) :
    insurerOilLiabilityCap true tons = oilTonnageLimit tons ∧
      insurerOilLiabilityCap false tons = nonPersonalInjuryTonnageLimit tons := by
  constructor
  · simp [insurerOilLiabilityCap]
  · simp [insurerOilLiabilityCap, fuelOilPropertyLimit]

/-- 第二百二十九条第二款末句：船舶所有人丧失本章限制赔偿责任权利的，不影响其责任
    保险人或者财务保证人援用本章规定限制赔偿责任。 -/
@[legal_model]
def insurerMayInvokeOilLimitation (_ownerLostLimitationRight : Bool) : Bool := true

/-- 所有人失权不影响保险人、财务保证人援用限额。 -/
theorem owner_lost_limitation_insurer_still_can_limit :
    insurerMayInvokeOilLimitation true = true ∧
      insurerMayInvokeOilLimitation false = true := by
  decide

/-- 第二百二十九条第三款：保险人、财务保证人有权以损害是因船舶所有人的故意造成的
    进行抗辩。 -/
@[legal_model]
def insurerIntentDefence (ownerIntent : Bool) : Bool := ownerIntent

/-- 保险人的故意抗辩以损害系船舶所有人故意造成为要件。 -/
theorem insurer_intent_defence_requires_owner_intent :
    insurerIntentDefence true = true ∧ insurerIntentDefence false = false := by
  decide

/-- 第二百二十九条第三款：保险人、财务保证人可援用船舶所有人的理由进行抗辩，
    但破产或者清算除外。 -/
@[legal_auxiliary "船舶所有人可供保险人援用的抗辩理由三分（破产、清算、其他）的枚举载体"]
inductive OwnerDefenceReason where
  /-- 船舶所有人破产。 -/
  | bankruptcy
  /-- 船舶所有人清算。 -/
  | liquidation
  /-- 破产、清算之外的其他所有人抗辩理由。 -/
  | otherOwnerDefence
  deriving DecidableEq, Repr

/-- 第二百二十九条第三款后段：破产与清算之外的船舶所有人理由，保险人可以援用。 -/
@[legal_model]
def insurerMayInvokeOwnerDefence : OwnerDefenceReason → Bool
  | .bankruptcy => false
  | .liquidation => false
  | .otherOwnerDefence => true

/-- 保险人、财务保证人不得援用所有人的破产或者清算理由进行抗辩。 -/
theorem insurer_cannot_invoke_bankruptcy_or_liquidation :
    insurerMayInvokeOwnerDefence .bankruptcy = false ∧
      insurerMayInvokeOwnerDefence .liquidation = false := by
  decide

/-- 破产、清算之外的其他所有人抗辩理由，保险人可以援用。 -/
theorem insurer_may_invoke_other_owner_defences :
    insurerMayInvokeOwnerDefence .otherOwnerDefence = true := rfl

/-! ## 九、第二百三十四至二百三十六条：责任限制基金、保全与分配 -/

/-- 第二百三十四条第二款：基金数额为第二百三十三条的限额加上利息。 -/
@[legal_model]
def oilFundAmount (limit interest : Nat) : Nat := limit + interest

/-- 利息为正时，基金数额高于限额本身。 -/
theorem oil_fund_exceeds_limit (limit interest : Nat) (h : 0 < interest) :
    limit < oilFundAmount limit interest := by
  unfold oilFundAmount
  omega

/-- 第二百三十四条第一款：船舶所有人或者其责任保险人、财务保证人援用本节赔偿责任限制
    的，应当在有管辖权的法院设立责任限制基金。 -/
@[legal_model]
def oilFundRequiredToInvokeLimitation (invokesSectionTwoLimit : Bool) : Bool :=
  invokesSectionTwoLimit

/-- 援用第二节油污赔偿责任限制以设立责任限制基金为条件。 -/
theorem invoking_oil_limitation_requires_fund :
    oilFundRequiredToInvokeLimitation true = true := rfl

/-- 第二百三十四条第二款：任一责任人设立基金的主体类别。 -/
@[legal_auxiliary "第二百三十四条第二款有权设立基金的责任人三类（所有人、保险人、财务保证人）的枚举载体"]
inductive OilFundEstablisher where
  /-- 船舶所有人。 -/
  | owner
  /-- 责任保险人。 -/
  | insurer
  /-- 财务保证人。 -/
  | financialGuarantor
  deriving DecidableEq, Repr

/-- 第二百三十四条第二款：任一责任人设立的基金应当认定为由所有责任人设立。 -/
@[legal_model]
def fundDeemedByAll : OilFundEstablisher → Bool := fun _ => true

/-- 所有人、责任保险人、财务保证人中任一人设立的基金均视为全体责任人设立。 -/
theorem any_responsible_party_fund_deemed_by_all (e : OilFundEstablisher) :
    fundDeemedByAll e = true := by
  cases e <;> rfl

/-- 第二百三十五条：基金已经设立且船舶所有人有权限制赔偿责任的，请求人不得申请对
    所有人财产行使保全措施（已采取的解除、已提供的担保退还）。 -/
@[legal_model]
def securityBarred (fundEstablished ownerEntitledToLimit : Bool) : Bool :=
  fundEstablished && ownerEntitledToLimit

/-- 基金设立且所有人有权限制时保全措施被禁止；所有人无权限制时该禁止不成立。 -/
theorem fund_bars_security_when_owner_entitled :
    securityBarred true true = true ∧ securityBarred true false = false := by
  decide

/-- 第二百三十六条第二款：基金分配前已经赔付的，在赔付的数额内代位取得请求人权利。 -/
@[legal_model]
def subrogatedClaim (paidAmount claimAmount : Nat) : Nat :=
  min paidAmount claimAmount

/-- 赔付额不超过请求额时，代位取得的数额等于已赔付数额。 -/
theorem subrogation_limited_to_paid_amount {paid claimAmount : Nat} (h : paid ≤ claimAmount) :
    subrogatedClaim paid claimAmount = paid := by
  unfold subrogatedClaim
  exact Nat.min_eq_left h

/-- 第二百三十六条第三款：船舶所有人采取预防措施的费用以及因采取预防措施造成的损失，
    与其他油污损害赔偿请求人在基金分配中处于同等地位（同一受偿顺位）。 -/
@[legal_model]
def fundDistributionRank (isPreventionMeasures : Bool) : Nat :=
  if isPreventionMeasures then 0 else 0

/-- 预防措施费用请求与其余油污损害赔偿请求在基金分配中顺位相同。 -/
theorem prevention_measures_equal_standing :
    fundDistributionRank true = fundDistributionRank false := by
  decide

/-- 油污责任限制基金按损害赔偿额比例分配，沿用内核 `proRataNumerator` 的分子守恒。 -/
theorem oil_fund_distribution_numerators_conserve (fund : Nat) (claims : List Weighted) :
    ((proRataNumerator fund claims).map Prod.snd).sum = fund * totalWeight claims :=
  numerator_conserve fund claims

/-! ## 十、第二百三十条：追偿权 -/

/-- 第二百三十条：本章规定不影响船舶所有人向第三人追偿的权利。 -/
@[legal_model]
def ownerRecourseAgainstThirdPartyPreserved : Bool := true

/-- 本章的油污责任规定不影响船舶所有人向第三人追偿的权利。 -/
theorem chapter_does_not_affect_recourse :
    ownerRecourseAgainstThirdPartyPreserved = true := rfl

/-! ## 十一、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百三十三条原文与版本定位（主法源：油污损害独立吨位限额）。引文逐字取自
    `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 233, "0"⟩
  quotation := "船舶载运油类造成油污损害的，船舶所有人对每一次事故按照下列规定计算赔偿责任限额：\n（一）5000总吨以下的船舶，赔偿责任限额为4510000计算单位；\n（二）5001总吨以上的船舶，5000总吨以下部分适用前项的规定，5001总吨以上的部分，每增加1总吨，增加631计算单位，但是赔偿责任限额在任何情况下不超过89770000计算单位。"

/-- 第二百二十五条原文：适用范围与赔偿范围。 -/
@[legal_source] def statuteText225 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 225, "0"⟩
  quotation := "在中华人民共和国管辖海域和与海相通的可航水域的船舶油污损害赔偿，适用本章规定。\n船舶油污损害赔偿范围包括：\n（一）船舶油污造成该船舶之外的财产损害以及由此引起的收入损失；\n（二）为防止或者减轻船舶油污损害采取预防措施所发生的费用，以及预防措施造成的损失；\n（三）因油污造成生态环境损害所引起的收入损失；\n（四）对受污染的生态环境已采取或者将要采取合理恢复措施的费用。"

/-- 第二百二十六条原文：严格责任、三项免责与受害人过错。 -/
@[legal_source] def statuteText226 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 226, "0"⟩
  quotation := "漏油船舶的船舶所有人承担船舶油污损害赔偿责任。\n船舶所有人证明油污损害完全由于下列情形之一造成，经过及时采取合理措施，仍然不能避免对生态环境造成损害的，不承担赔偿责任：\n（一）战争、武装冲突、恐怖活动或者不可抗拒的自然灾害；\n（二）第三人故意；\n（三）负责灯塔或者其他助航设备的管理部门，在执行职责时的疏忽，或者其他过错行为。\n船舶所有人证明油污损害全部或者部分是因受害人的过错造成的，可以全部或者部分免除船舶所有人对该受害人所承担的赔偿责任。"

/-- 第二百二十七条原文：故意或者轻率导致的失权。 -/
@[legal_source] def statuteText227 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 227, "0"⟩
  quotation := "船舶所有人可以依照本章规定限制赔偿责任。但是，船舶油污损害是因船舶所有人故意或者明知可能造成损害而轻率地作为或者不作为造成的，船舶所有人不得依照本章规定限制其赔偿责任。"

/-- 第二百二十八条原文：两船以上连带责任与限额的保留。 -/
@[legal_source] def statuteText228 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 228, "0"⟩
  quotation := "两艘及以上船舶造成油污损害的，各船舶所有人应当对无法合理分开的损害承担连带责任。\n前款规定不影响被索赔的船舶所有人依照本章规定限制赔偿责任。"

/-- 第二百二十九条原文：强制保险、直接诉权与保险人抗辩。 -/
@[legal_source] def statuteText229 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 229, "0"⟩
  quotation := "国家建立船舶油污损害责任保险制度。船舶所有人应当按照国家有关规定投保船舶油污损害民事责任保险或者取得相应的财务保证。\n船舶油污损害赔偿请求可以直接向船舶所有人的责任保险人或者财务保证人提出，但是责任保险人、财务保证人承担的赔偿责任不超过本法第二百三十三条、第二百三十九条规定的赔偿责任限额。船舶所有人丧失本章规定的限制赔偿责任权利的，不影响其责任保险人或者财务保证人援用本章规定限制赔偿责任。\n对于前款规定的船舶油污损害赔偿请求，责任保险人或者财务保证人有权以损害是因船舶所有人的故意造成的进行抗辩，并有权援用船舶所有人除破产或者清算之外的理由进行抗辩。\n国家依法完善并实施船舶油污损害赔偿基金制度。"

/-- 第二百三十条原文：对第三人的追偿权。 -/
@[legal_source] def statuteText230 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 230, "0"⟩
  quotation := "本章规定不影响船舶所有人向第三人追偿的权利。"

/-- 第二百三十一条原文：第二节适用范围与油类定义。 -/
@[legal_source] def statuteText231 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 231, "0"⟩
  quotation := "船舶载运散装油类造成的油污损害责任适用本节规定。\n为运输散装油类货物而建造或者改建的船舶，以及能够运输散装油类和其他货物的船舶，在实际运输散装油类货物及之后的任何航行期间，除能够证明船上没有散装油类货物的残余物外，适用本节规定。\n本节所称油类，是指作为运输货物或者船舶燃料的任何持久性烃类矿物油，包括润滑油。"

/-- 第二百三十二条原文：六类免责人员与本人故意、轻率的除外。 -/
@[legal_source] def statuteText232 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 232, "0"⟩
  quotation := "下列人员对船舶油类污染损害不承担赔偿责任，但是损害是因其本人故意或者明知可能造成损害而轻率地作为或者不作为造成的除外：\n（一）船舶所有人的受雇人或者代理人；\n（二）引航员或者除船员外为船舶提供服务的其他任何人；\n（三）船舶承租人、船舶经营人或者船舶管理人；\n（四）经船舶所有人同意或者按照政府主管部门的指令进行救助作业的任何人；\n（五）除船舶所有人外，采取预防措施的任何人；\n（六）本条第三项至第五项规定人员的受雇人或者代理人。"

/-- 第二百三十四条原文：责任限制基金的设立与拟制。 -/
@[legal_source] def statuteText234 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 234, "0"⟩
  quotation := "船舶所有人或者其责任保险人、财务保证人援用本节赔偿责任限制的规定的，应当在有管辖权的法院设立责任限制基金。\n前款规定的任一责任人设立的基金，应当认定为由所有责任人设立。"

/-- 第二百三十五条原文：基金设立后禁止保全与解除、退还担保。 -/
@[legal_source] def statuteText235 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 235, "0"⟩
  quotation := "责任限制基金已经设立且船舶所有人有权限制其赔偿责任的，油污损害赔偿请求人不得申请法院对船舶所有人的财产行使保全措施；已经采取的财产保全措施应当解除，船舶所有人为避免或者解除保全措施已经提供的保证金或者其他担保应当退还。"

/-- 第二百三十六条原文：基金按比例分配、代位与预防措施同等地位。 -/
@[legal_source] def statuteText236 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 236, "0"⟩
  quotation := "油污损害赔偿请求人应当按照损害赔偿额的比例分配责任限制基金。\n责任限制基金分配之前，船舶所有人或者其责任保险人、财务保证人已经向油污损害赔偿请求人作出赔付的，或者由第三人作出赔付的，在赔付的数额内代位取得该请求人所具有的权利。\n船舶所有人采取预防措施的费用以及因采取预防措施而造成的损失，与其他油污损害赔偿请求人在责任限制基金分配中处于同等地位。"

/-- 第二百三十七条原文：第三节适用范围、燃油定义与所有人的外延。 -/
@[legal_source] def statuteText237 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 237, "0"⟩
  quotation := "本章第二节规定的船舶装载的非持久性燃油以及除第二节规定的船舶之外的其他船舶装载的燃油造成的油污损害责任适用本节规定。\n本节所称燃油，是指作为船舶燃料的烃类矿物油，包括润滑油。\n本节关于船舶所有人的规定，适用于光船承租人、船舶经营人和船舶管理人。"

/-- 第二百三十八条原文：六类免责人员与本人故意、轻率的除外。 -/
@[legal_source] def statuteText238 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 238, "0"⟩
  quotation := "下列人员对本节规定的燃油污染损害不承担赔偿责任，但是损害是因其本人故意或者明知可能造成损害而轻率地作为或者不作为造成的除外：\n（一）船舶所有人的受雇人或者代理人；\n（二）引航员或者除船员外为船舶提供服务的其他任何人；\n（三）船舶航次承租人或者定期承租人；\n（四）经船舶所有人同意或者按照政府主管部门的指令进行救助作业的任何人；\n（五）除船舶所有人外，采取预防措施的任何人；\n（六）本条第三项至第五项规定人员的受雇人或者代理人。"

/-- 第二百三十九条原文：燃油污染适用第十一章限额与同一事故的合流。 -/
@[legal_source] def statuteText239 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 239, "0"⟩
  quotation := "本节规定的燃油污染损害赔偿责任限额适用本法第十一章的规定。\n同一事故造成燃油污染损害和本法第二百一十六条规定的可以限制赔偿责任的其他损害的，责任人有权依据本法第二百一十九条的规定在同一赔偿责任限额内限制赔偿责任。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, withinChapterScope, oilDamageHeadList,
   ownerLiableForOilDamage, oilExemptionGroundList, oilCausationOfGround,
   oilDamageFullyAttributedTo, oilDamageFullyAttributed, provedListedCauseCount,
   oilAttributionFinding, ownerOilExemptionLocalConditions, ownerExemptFromOilLiability,
   victimFaultReducesLiability, oilLimitBase, oilLimitPerTon, oilLimitCap,
   oilLimitThresholdTonnage, oilTonnageLimit, oilLimitRmbFen,
   generalLimitationCoversOilPollution, ownerOilLimitationAvailable,
   jointAndSeveralOilLiability, liableOwnerOilCap, sectionTwoCoversBulkOilCarriage,
   isSectionTwoOil, sectionTwoExemptPersonList, exemptPersonShielded,
   sectionThreeCoversFuelOil, isFuelOil, fuelOilOwnerProvisionsApply,
   sectionThreeExemptPersonList, fuelOilLimitUsesChapter11, fuelOilPropertyLimit,
   fusedLimitPayout, ownerMustInsureOrGuarantee, directActionAgainstInsurer,
   insurerOilLiabilityCap, insurerMayInvokeOilLimitation, insurerIntentDefence,
   insurerMayInvokeOwnerDefence, oilFundAmount, oilFundRequiredToInvokeLimitation,
   fundDeemedByAll, securityBarred, subrogatedClaim, fundDistributionRank,
   ownerRecourseAgainstThirdPartyPreserved)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十二章船舶油污损害责任（第二百二十五至二百三十九条）：第二百二十五条管辖海域和可航水域适用与四项赔偿范围封闭列举；第二百二十六条漏油船舶所有人严格责任，三项免责事由（战争、武装冲突、恐怖活动或者不可抗拒的自然灾害，第三人故意，灯塔或者助航设备管理部门执行职责的疏忽或者其他过错）封闭列举无兜底；免责判断同时消费「完全由于」的归因认定与局部三要件：以三值证明状态记录各列举事由及列举外其他原因的因果贡献，完全归因要求所主张事由已证明且其余列举事由与列举外其他原因均已被证明排除，归因审查结论区分完全归因、共同致因、仅列举外原因与证据不足，免责当且仅当完全归因于某一列举事由且针对生态环境损害、已及时采取合理措施仍不能避免，共同致因、证据不足、仅列举外原因均不免责，受害人过错可全部或者部分减免；第二百二十七条故意或者轻率失权；第二百二十八条两船以上对无法合理分开损害的连带责任不影响限额；第二百三十三条独立油污限额 5000 总吨以下 4,510,000 计算单位，超过 5000 总吨每吨增加 631，封顶 89,770,000，封顶首个吨位为 140,119 总吨，限额单调不减且未封顶段斜率为 631，与第二百一十九条一般限额为两套独立体系且数值不同；第二百二十九条强制保险、对责任保险人与财务保证人的直接诉权、保险人责任不超过第二百三十三条与第二百三十九条限额、所有人失权不影响保险人援用限额、保险人可主张所有人故意抗辩并可援用除破产清算之外的所有人理由；第二百三十二条与第二百三十八条各六类免责人员封闭列举，本人故意或者轻率除外；第二百三十七至二百三十九条燃油污染适用第十一章限额并与第二百一十六条其他可限制损害在同一赔偿责任限额内合流；第二百三十四至二百三十六条基金设立、任一责任人设立视为全体设立、基金设立禁止保全、按比例分配并代位、预防措施请求同等顺位；第二百三十条追偿权不受影响"
      scopeNote := "覆盖第二百二十五至二百三十九条共 15 条。油污限额按计算单位整数记录；第二百二十六条「完全由于」的归因事实（三项列举事由各自的因果贡献、列举之外其他原因如船方维护过失的因果贡献及其证明状态）、第三人故意、受害人过错等属外部事实，由 OilCausationEvidence 与相应布尔项输入，模型确定地消费归因认定与局部三要件；真伪不明按证据不足处理、不得免责。第二百二十九条保险关系、第二百三十五条担保退还程序与第二百三十六条代位权行使程序不展开。第239条合流以第二百一十九条非人身伤亡限额承载燃油污染财产性损害，人身伤亡请求另受第二百一十九条第一项限额约束，此口径登记为解释空白"
      supporting :=
        [⟨statuteText225, .relatedProvision, "第二百二十五条提供管辖海域与可航水域适用范围及四项赔偿范围"⟩,
         ⟨statuteText226, .relatedProvision, "第二百二十六条提供严格责任、三项免责与受害人过错"⟩,
         ⟨statuteText227, .relatedProvision, "第二百二十七条提供故意或者轻率导致的失权"⟩,
         ⟨statuteText228, .relatedProvision, "第二百二十八条提供两船以上连带责任及限额保留"⟩,
         ⟨statuteText229, .relatedProvision, "第二百二十九条提供强制保险、直接诉权与保险人抗辩"⟩,
         ⟨statuteText230, .relatedProvision, "第二百三十条提供对第三人的追偿权"⟩,
         ⟨statuteText231, .relatedProvision, "第二百三十一条提供第二节适用范围与油类定义"⟩,
         ⟨statuteText232, .relatedProvision, "第二百三十二条提供六类油类污染免责人员"⟩,
         ⟨statuteText234, .relatedProvision, "第二百三十四条提供基金设立与任一责任人设立拟制"⟩,
         ⟨statuteText235, .relatedProvision, "第二百三十五条提供基金设立后禁止保全与解除担保"⟩,
         ⟨statuteText236, .relatedProvision, "第二百三十六条提供基金按比例分配、代位与预防措施同等地位"⟩,
         ⟨statuteText237, .relatedProvision, "第二百三十七条提供第三节适用范围、燃油定义与所有人的外延"⟩,
         ⟨statuteText238, .relatedProvision, "第二百三十八条提供六类燃油污染免责人员"⟩,
         ⟨statuteText239, .relatedProvision, "第二百三十九条提供燃油污染适用第十一章限额与同一事故合流"⟩]
      assumptions := ["金额以计算单位（SDR）整数记录，吨位以总吨整数记录；油污限额按截断减法对任意自然数吨位定义，5000 总吨以下沿用基数只作函数完备化", "第二百三十二条、第二百三十八条所列人员身份与本人故意、轻率要件，管理人部门过错、第二百二十八条「无法合理分开」属外部事实", "第二百二十六条「完全由于」的归因事实由外部认定并输入：三项列举事由各自的因果贡献与列举之外其他原因（如船方维护过失）的因果贡献分别记为已证明、已排除或真伪不明；模型不自行取证，但由 oilDamageFullyAttributedTo、oilDamageFullyAttributed、oilAttributionFinding 与 ownerExemptFromOilLiability 确定地消费这些证明状态，真伪不明按证据不足处理、不得免责", "第二百二十九条「国家有关规定」、第二百三十五条担保退还程序与第二百三十六条代位权行使程序不在模块中展开", "第二百三十九条燃油污染以第二百一十九条非人身伤亡限额承载财产性损害，人身伤亡请求另受第二百一十九条第一项限额约束", "第二百三十三条的 4,510,000 与 89,770,000 分别为起算基数与封顶值，封顶阈值为 140,119 总吨"]
      externalFacts := ["是否在中华人民共和国管辖海域和与海相通的可航水域", "损害是否属于第二百二十五条第二款四项赔偿范围之一", "漏油船舶的船舶所有人身份及其是否有过错", "对每一项列举事由（战争等、第三人故意、灯塔等管理部门过错）以及列举之外其他原因（如船方维护过失），其与油污损害的因果贡献是已证明、已排除还是真伪不明；是否针对生态环境、是否及时采取合理措施仍不能避免", "受害人的过错程度（无、部分、全部）", "船舶总吨位以及是否在 5000 总吨以下或者 5001 总吨以上", "损害是否由船舶所有人故意或者明知可能造成损害而轻率地作为或者不作为造成", "造成油污损害的船舶数量以及损害能否合理分开", "船舶是否载运散装油类，油类是否为持久性烃类矿物油（含润滑油）", "油污损害是否属于第二百三十二条、第二百三十八条所列六类人员之一、是否有本人故意或者轻率", "是否投保船舶油污损害民事责任保险或者取得相应财务保证", "船舶所有人是否丧失限制赔偿责任权利", "损害是否因船舶所有人故意造成，以及所有人抗辩理由是否属于破产或者清算", "责任限制基金是否设立、船舶所有人是否有权限制、请求人的损害赔偿额与已赔付数额", "事故是否同时造成燃油污染损害与第二百一十六条规定的其他可限制损害赔偿及其金额"]
      }
    MaritimeOilPollution.moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeOilPollution
