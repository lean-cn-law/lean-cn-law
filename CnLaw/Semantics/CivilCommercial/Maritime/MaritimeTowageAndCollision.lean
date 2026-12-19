import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision — 海上拖航合同与船舶碰撞

来源：`corpus/maritime_law.md` 第七章「海上拖航合同」（第一百六十四条至第一百七十三条，共 10 条）
与第八章「船舶碰撞」（第一百七十四条至第一百七十九条，共 6 条），2025-10-28 修订本，
2026-05-01 施行。本模块覆盖两章全部 16 条。

## 一、拖航合同（第七章）

1. **定义与排除（第一百六十四条）**：承拖方用拖轮将被拖物经海路从一地拖至另一地、由被拖方
   支付拖航费；港区内对船舶提供的拖轮服务不适用本章（`harborTugCovered`）。
2. **形式与内容（第一百六十五条）**：书面形式；七项约定事项（`towageTerms` 长度为 7）。
3. **双向适拖义务（第一百六十六条）**：承拖方七项事实项（`tugDutiesOk`），被拖方五项
   事实项（`towedDutiesOk`），逐项都是合取要件。
4. **起拖前后的终止与费用（第一百六十七、一百六十八、一百六十九条）**：不可归责于双方
   的原因致合同不能履行或者不能继续履行的，双方均可解除、互不赔偿；起拖前已付拖航费
   全额退还，起拖后按实际完成的拖航部分确定；被拖物不能拖至目的地时，在目的地的邻近
   地点或者拖轮船长选定的安全港口、锚泊地交付并移交给被拖方或者其代理人的，视为已经
   履行合同。
5. **留置权（第一百七十条）**：被拖方未按照约定支付拖航费和其他合理费用的，承拖方对
   被拖物享有留置权。
6. **拖航内部过错责任（第一百七十一条）**：一方过错由该方赔偿，双方过错按过错程度的
   比例承担；承拖方经证明可主张两项免责（驾驶管理拖轮中的航海过错、海上救助或者企图
   救助人命财产时的过错），且本条只在合同没有约定或者没有不同约定时适用。
7. **拖航对第三人责任（第一百七十二条）**：承拖方与被拖方对第三人**连带**赔偿，不论
   第三人的损害是人身伤亡还是财产损失；除合同另有约定外，超过自己应当承担的比例的
   一方对另一方有追偿权。
8. **定性转换（第一百七十三条）**：拖轮所有人拖带其所有的或者经营的驳船载运货物、
   经海路由一港运至另一港的，**视为海上货物运输**（`requalifyAsCarriage`）。

## 二、船舶碰撞（第八章）

1. **定义（第一百七十四条）**：船舶在海上或者与海相通的可航水域发生接触造成损害的事故；
   非用于军事或者政府公务的非船舶船艇与船舶碰撞，同样适用。
2. **救助与通知义务（第一百七十五条）**：不严重危及本船及船上人员安全时尽力施救；尽可能
   通知船名、船籍港、出发港和目的港（`collisionNoticeItems` 长度为 4）。
3. **责任四分（第一百七十六、一百七十七、一百七十八条第一款）**（`collisionOwnShare`）：
   - 不可抗力或者其他不能归责于任何一方的原因 → 0；
   - 无法查明的原因 → 0；
   - 一船的过错 → 有过错船舶承担全部；
   - 互有过错 → 按过错程度的比例；过错程度相当或者比例无法判定的 → 平均（各二分之一）。
   其中「无法查明的原因」（第一百七十六条）与「互有过错但比例无法判定」（第一百七十八条）
   是**两个不同的事实前提**：前者连是否存在过错都无法查明，后果是互不赔偿；后者已经
   查明双方均有过错，只是比例不明，后果是平均承担。本模块以
   `unknown_cause_vs_ratio_unknown` 把两个后果的差异证成。
4. **对第三人财产与人身二分（第一百七十八条第二、三款）**（`collisionThirdPartyLiability`、
   `collisionContribution`）：
   - 对**第三人财产**：按份责任，各船赔偿责任不超过其应当承担的比例，无内部追偿；
   - 对**第三人的人身伤亡**：连带责任，任一方对外负担全额，内部再按比例追偿。
   同一次碰撞、同一组过错比例，两个损害类型的对外责任不同（`liability_dichotomy`），
   追偿规则也不同（`property_no_contribution`、`injury_contribution_after_full_payment`）。
   连带赔付后的内部追偿守恒于 `full_payer_net_burden_is_own_share`：全额付款方追偿
   对方的份额后，净负担恰好是自己的份额。
5. **无接触的扩展（第一百七十九条）**：船舶因操纵不当或者不遵守航行规章，虽未实际碰撞，
   但使其他船舶以及船上人员、货物或者其他财产遭受损失的，适用本章。

## 三、与船舶担保物权的交叉

碰撞产生的损害赔偿请求进入船舶优先权。本模块只复用 `MaritimeShipSecurity.securityPrecedes`
证明「碰撞中的比例责任不改变四类担保物权的受偿序」（`collision_does_not_change_security_order`），
具体哪项请求在优先权内部排第几，由第二十二条、第二十三条处理，不在本章建模。

## 四、发现的解释空白（均登记为 `interpretiveGap`，不作立法缺陷）

1. **平均责任的取整（第一百七十八条第一款末句）**。「过错程度相当或者过错程度的比例无法
   判定」时平均承担；损失以分为单位的奇数时，floor 与 ceiling 两种读法得出不同金额
   （`average_rounding_readings_diverge`）。条文未定取整口径。
2. **「无法查明的原因」与「比例无法判定」之间的证明状态（第一百七十六条与第一百七十八条）**。
   查明一船有过错、但无法查明另一船是否也有过错，条文没有说这属于哪一条，两条后果相反
   （`unclear_mutual_fault_classification_changes_outcome`）。
3. **第一百七十三条重新定性的合同范围**。「视为海上货物运输」是指整个拖航合同转为货物
   运输合同，还是只把驳船载货段视为货物运输，条文没有限定；两种读法对托运人可否向
   拖轮所有人主张第四章承运人责任给出不同答案（`requalification_scope_readings_differ`）。
4. **第一百七十二条「除合同另有约定外」的射程**。该句紧接第二句追偿权；拖航合同能否
   通过约定削弱第一句对第三人的连带赔偿责任，涉及合同相对性，条文未明。本模块采用
   外部连带不因合同而变、内部追偿可另约的读法（`towage_external_joint_not_derogable_by_contract`、
   `towage_contribution_default_only`），把另一读法留作解释争议。

## 五、建模口径

1. 金额以自然数记录，不指定单位（按损失的同一计量单位按份分配）；除法是 `Nat` 整除，
   涉及整除的守恒定理显式给出可整除前提 `(a + b) ∣ loss`。
2. 「过错程度」「适拖状态」「谨慎处理」「安全港口」等事实认定属外部事实，用布尔项记录；
   第 166、171 条的义务与免责是这些事实项的合取或者条件命题，不对事实本身下判断。
3. 第 173 条的「视为海上货物运输」在模型内是定性的制度转换，货物运输章的具体规则由
   `MaritimeCargoCarriage` 与 `MaritimeCargoDocuments` 承担，本模块不重复展开。
4. 第 178 条第二款所称「碰撞造成的船舶以及船上货物和其他财产的损失」，模型以两船之间的
   按比例分担表示（`bothShipsPropertyLiability`）；第三款所称「第三人」不区分是否在船上，
   只要不是互有过错的碰撞船舶本身，即适用连带规则。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity

/-! ## 一、条文覆盖与章数核算 -/

/-- 第七章（海上拖航合同）与第八章（船舶碰撞）。 -/
@[legal_auxiliary "第七章与第八章两部分的枚举，本身不作出法律判断"]
inductive ChapterPart where
  /-- 第七章。 -/
  | towage
  /-- 第八章。 -/
  | collision
  deriving DecidableEq, Repr

/-- 两部分各自的条文数：第七章十条、第八章六条。 -/
@[legal_model]
def partArticleCount : ChapterPart → Nat
  | .towage => 10
  | .collision => 6

/-- 第七章十条：第一百六十四至一百七十三条。 -/
theorem towage_part_article_count : partArticleCount .towage = 10 := rfl

/-- 第八章六条：第一百七十四至一百七十九条。 -/
theorem collision_part_article_count : partArticleCount .collision = 6 := rfl

/-- 两章合计十六条。 -/
theorem module_article_count :
    partArticleCount .towage + partArticleCount .collision = 16 := rfl

/-- 条号是否落在本模块覆盖的第一百六十四至一百七十九条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (164 ≤ n ∧ n ≤ 179)

/-- 边界：第一百六十四条在覆盖内。 -/
theorem article_164_covered : coveredArticle 164 = true := by decide

/-- 边界：第一百七十九条在覆盖内。 -/
theorem article_179_covered : coveredArticle 179 = true := by decide

/-- 边界：第一百六十三条不在覆盖内。 -/
theorem article_163_excluded : coveredArticle 163 = false := by decide

/-- 边界：第一百八十条不在覆盖内。 -/
theorem article_180_excluded : coveredArticle 180 = false := by decide

/-! ## 二、第七章 海上拖航合同（第一百六十四至一百七十三条） -/

/-! ### 第一百六十四条：定义与港区拖轮服务的排除 -/

/-- 第二百六十四条的构成要件：承拖方用拖轮、经海路、从一地拖至另一地、被拖方支付拖航费。 -/
@[legal_model]
def towageContractOk (byTug seaRoute onePlaceToAnother feePaid : Bool) : Bool :=
  byTug && seaRoute && onePlaceToAnother && feePaid

/-- 四要件齐备时成立海上拖航合同。 -/
theorem towage_contract_all_elements : towageContractOk true true true true = true := rfl

/-- 有偿性是要件：不支付拖航费的，不成立本章的海上拖航合同。 -/
theorem towage_without_fee_not_towage : towageContractOk true true true false = false := rfl

/-- 须经海路：不经海路的拖带不成立本章的海上拖航合同。 -/
theorem towage_without_sea_leg_not_towage : towageContractOk true false true true = false := rfl

/-- 须由拖轮拖带。 -/
theorem towage_without_tug_not_towage : towageContractOk false true true true = false := rfl

/-- 须从一地拖至另一地。 -/
theorem towage_same_place_not_towage : towageContractOk true true false true = false := rfl

/-- 第一百六十四条第二款：港区内对船舶提供的拖轮服务是否受本章调整。 -/
@[legal_model]
def harborTugCovered (inHarbourTugService : Bool) : Bool := !inHarbourTugService

/-- 港区内对船舶的拖轮服务被排除。 -/
theorem harbour_tug_service_excluded : harborTugCovered true = false := rfl

/-- 港区外的海上拖航受本章调整。 -/
theorem sea_towage_included : harborTugCovered false = true := rfl

/-! ### 第一百六十五条：书面形式与七项约定事项 -/

/-- 第一百六十五条的七项约定事项。 -/
@[legal_auxiliary "第一百六十五条七项约定事项的枚举，本身不作出法律判断"]
inductive TowageTerm where
  /-- 承拖方和被拖方的名称和住所。 -/
  | parties
  /-- 拖轮和被拖物的名称和主要尺度。 -/
  | tugAndTowed
  /-- 拖轮马力。 -/
  | tugPower
  /-- 起拖地和目的地。 -/
  | places
  /-- 起拖日期。 -/
  | startDate
  /-- 拖航费及其支付方式。 -/
  | feeAndPayment
  /-- 其他有关事项。 -/
  | other
  deriving DecidableEq, Repr

/-- 七项约定事项的清单。 -/
@[legal_model]
def towageTerms : List TowageTerm :=
  [.parties, .tugAndTowed, .tugPower, .places, .startDate, .feeAndPayment, .other]

/-- 清单长度为七项。 -/
theorem towage_terms_count : towageTerms.length = 7 := rfl

/-- 拖轮马力是法定列举的事项之一。 -/
theorem towage_terms_include_tug_power : TowageTerm.tugPower ∈ towageTerms := by
  simp [towageTerms]

/-- 拖航费及其支付方式是法定列举的事项之一。 -/
theorem towage_terms_include_fee : TowageTerm.feeAndPayment ∈ towageTerms := by
  simp [towageTerms]

/-- 第一百六十五条的书面形式要件。 -/
@[legal_model]
def towageWrittenOk (written : Bool) : Bool := written

/-- 口头拖航合同不满足书面形式要件。 -/
theorem oral_towage_fails : towageWrittenOk false = false := rfl

/-- 书面拖航合同满足形式要件。 -/
theorem written_towage_ok : towageWrittenOk true = true := rfl

/-! ### 第一百六十六条：承拖方与被拖方的适拖义务 -/

/-- 承拖方在起拖前和起拖当时的七项事实项。第 0 项为「谨慎处理」，后六项为状态与配备。 -/
@[legal_auxiliary "承拖方起拖前与起拖当时的七项事实项，本身不作出法律判断"]
structure TugDuties where
  /-- 谨慎处理。 -/
  care : Bool
  /-- 拖轮适航。 -/
  seaworthy : Bool
  /-- 拖轮适拖。 -/
  towWorthy : Bool
  /-- 妥善配备船员。 -/
  crewed : Bool
  /-- 配置拖航索具。 -/
  tackle : Bool
  /-- 配备供应品。 -/
  supplies : Bool
  /-- 配备该航次必备的其他装置、设备。 -/
  equipment : Bool
  deriving DecidableEq, Repr

/-- 承拖方义务的合取判据。 -/
@[legal_model]
def tugDutiesOk (d : TugDuties) : Bool :=
  d.care && d.seaworthy && d.towWorthy && d.crewed && d.tackle && d.supplies && d.equipment

/-- 承拖方七项全部成立时义务履行。 -/
theorem tug_duties_all_required (d : TugDuties) :
    tugDutiesOk d = true ↔
      (d.care = true ∧ d.seaworthy = true ∧ d.towWorthy = true ∧ d.crewed = true ∧
       d.tackle = true ∧ d.supplies = true ∧ d.equipment = true) := by
  simp [tugDutiesOk, and_assoc]

/-- 缺少谨慎处理的，义务不履行。 -/
theorem tug_missing_care_fails :
    tugDutiesOk { care := false, seaworthy := true, towWorthy := true, crewed := true,
                  tackle := true, supplies := true, equipment := true } = false := rfl

/-- 缺少供应品的，义务不履行。 -/
theorem tug_missing_supplies_fails :
    tugDutiesOk { care := true, seaworthy := true, towWorthy := true, crewed := true,
                  tackle := true, supplies := false, equipment := true } = false := rfl

/-- 缺少必备装置的，义务不履行。 -/
theorem tug_missing_equipment_fails :
    tugDutiesOk { care := true, seaworthy := true, towWorthy := true, crewed := true,
                  tackle := true, supplies := true, equipment := false } = false := rfl

/-- 被拖方在起拖前和起拖当时的五项事实项。 -/
@[legal_auxiliary "被拖方起拖前与起拖当时的五项事实项，本身不作出法律判断"]
structure TowedDuties where
  /-- 做好被拖物的拖航准备。 -/
  preparation : Bool
  /-- 谨慎处理。 -/
  care : Bool
  /-- 被拖物处于适拖状态。 -/
  towWorthy : Bool
  /-- 向承拖方如实说明被拖物的情况。 -/
  disclosure : Bool
  /-- 按照规定提供检验机构签发的适拖证书和有关文件。 -/
  certificates : Bool
  deriving DecidableEq, Repr

/-- 被拖方义务的合取判据。 -/
@[legal_model]
def towedDutiesOk (d : TowedDuties) : Bool :=
  d.preparation && d.care && d.towWorthy && d.disclosure && d.certificates

/-- 被拖方五项全部成立时义务履行。 -/
theorem towed_duties_all_required (d : TowedDuties) :
    towedDutiesOk d = true ↔
      (d.preparation = true ∧ d.care = true ∧ d.towWorthy = true ∧ d.disclosure = true ∧
       d.certificates = true) := by
  simp [towedDutiesOk, and_assoc]

/-- 未提供适拖证书的，义务不履行。 -/
theorem towed_missing_certificates_fails :
    towedDutiesOk { preparation := true, care := true, towWorthy := true, disclosure := true,
                    certificates := false } = false := rfl

/-- 未如实说明被拖物情况的，义务不履行。 -/
theorem towed_omitting_disclosure_fails :
    towedDutiesOk { preparation := true, care := true, towWorthy := true, disclosure := false,
                    certificates := true } = false := rfl

/-- 双方义务在同一「起拖前和起拖当时」时点同时成立。 -/
@[legal_model]
def towageDutiesBothOk (tug : TugDuties) (towed : TowedDuties) : Bool :=
  tugDutiesOk tug && towedDutiesOk towed

/-- 双方义务并立：任何一方不履行，整体义务状态即不成立。 -/
theorem both_parties_duties_required (tug : TugDuties) (towed : TowedDuties) :
    towageDutiesBothOk tug towed = true ↔
      (tugDutiesOk tug = true ∧ towedDutiesOk towed = true) := by
  simp [towageDutiesBothOk]

/-! ### 第一百六十七至一百六十九条：不可归责原因、终止与费用 -/

/-- 第一百六十七条、第一百六十八条的「不可抗力或者其他不能归责于双方的原因」。 -/
@[legal_model]
def nonBlameworthyCause (forceMajeure otherNonAttributable : Bool) : Bool :=
  forceMajeure || otherNonAttributable

/-- 不可抗力属于不可归责原因。 -/
theorem force_majeure_qualifies : nonBlameworthyCause true false = true := rfl

/-- 其他不能归责于双方的原因同样属于。 -/
theorem other_nonattributable_qualifies : nonBlameworthyCause false true = true := rfl

/-- 可归责的原因不属于。 -/
theorem attributable_cause_not_qualifying : nonBlameworthyCause false false = false := rfl

/-- 拖航阶段：起拖前与起拖后（第一百六十七、一百六十八条的分界）。 -/
@[legal_auxiliary "起拖前与起拖后两个阶段的枚举，本身不作出法律判断"]
inductive TowPhase where
  /-- 起拖前。 -/
  | beforeStart
  /-- 起拖后。 -/
  | afterStart
  deriving DecidableEq, Repr

/-- 合同解除权：以不可归责原因为条件。 -/
@[legal_model]
def terminationAllowed (qualifyingCause : Bool) : Bool := qualifyingCause

/-- 无可归责原因时不得据此解除。 -/
theorem no_cause_no_termination : terminationAllowed false = false := rfl

/-- 有不可归责原因时可以解除。 -/
theorem qualifying_cause_permits_termination : terminationAllowed true = true := rfl

/-- 因不可归责原因解除时，双方互相不承担赔偿责任。 -/
@[legal_model]
def terminationMutualExemption (qualifyingCause : Bool) : Bool := qualifyingCause

/-- 解除同时免除双方赔偿责任。 -/
theorem mutual_exemption_on_termination : terminationMutualExemption true = true := rfl

/-- 第一百六十七条起拖前已付拖航费的处理：全额退还。 -/
@[legal_model]
def refundBeforeStart (paid : Nat) : Nat := paid

/-- 起拖前解除的退还额等于已付额。 -/
theorem prestart_refund_full (paid : Nat) : refundBeforeStart paid = paid := rfl

/-- 第一百六十八条起拖后按实际完成的拖航部分确定拖航费：fee × completed / total。 -/
@[legal_model]
def earnedFee (fee completed total : Nat) : Nat := fee * completed / total

/-- 完成零部分时拖航费为零。 -/
theorem earned_fee_zero_completed (fee total : Nat) : earnedFee fee 0 (total + 1) = 0 := by
  simp [earnedFee]

/-- 全部完成时拖航费为全额。 -/
theorem earned_fee_full_completed (fee total : Nat) :
    earnedFee fee (total + 1) (total + 1) = fee := by
  unfold earnedFee
  exact Nat.mul_div_left fee (Nat.succ_pos total)

/-- 依阶段选择费用处理规则：前段全退，后段按完成比例。 -/
@[legal_model]
def terminationFeeByPhase (phase : TowPhase) (paid fee completed total : Nat) : Nat :=
  match phase with
  | .beforeStart => refundBeforeStart paid
  | .afterStart => earnedFee fee completed total

/-- 同一组金额在起拖前解除与起拖后解除给出不同的应付额。 -/
theorem termination_fee_differs_by_phase :
    terminationFeeByPhase .beforeStart 100 100 50 100 ≠
      terminationFeeByPhase .afterStart 100 100 50 100 := by
  decide

/-- 第一百六十九条：被拖物不能拖至目的地时的替代交付与拟制履行。 -/
@[legal_model]
def alternativeDelivery (destinationUnreachable qualifiedHandover : Bool) : Bool :=
  destinationUnreachable && qualifiedHandover

/-- 不能拖至目的地、已在目的地的邻近地点或者拖轮船长选定的安全港口、锚泊地交付并
移交被拖方或者其代理人的，视为已经履行合同。 -/
theorem deemed_performed_on_alternative_delivery :
    alternativeDelivery true true = true := rfl

/-- 目的地仍可到达时，替代交付规则不适用。 -/
theorem alternative_delivery_without_unreachable_fails :
    alternativeDelivery false true = false := rfl

/-- 交付地点或者对象不合条件时，替代交付规则不成立。 -/
theorem alternative_delivery_unqualified_fails :
    alternativeDelivery true false = false := rfl

/-! ### 第一百七十条：被拖物上的留置权 -/

/-- 拖航费或者其他合理费用未按约定支付时的留置权成立判据。 -/
@[legal_model]
def towageLienExists (feeUnpaid otherReasonableUnpaid : Bool) : Bool :=
  feeUnpaid || otherReasonableUnpaid

/-- 未付拖航费即成立留置权。 -/
theorem unpaid_fee_creates_towage_lien : towageLienExists true false = true := rfl

/-- 未付其他合理费用亦成立留置权。 -/
theorem unpaid_other_reasonable_fee_creates_towage_lien :
    towageLienExists false true = true := rfl

/-- 两项均已支付的，不成立留置权。 -/
theorem full_payment_no_towage_lien : towageLienExists false false = false := rfl

/-- 留置权的标的为被拖物（不是拖轮，也不是承运货物之外的他人财产）。 -/
@[legal_model]
def towageLienObjectIsTowed (_unpaid : Bool) : Bool := true

/-- 留置权附着于被拖物。 -/
theorem towage_lien_attaches_to_towed_object : towageLienObjectIsTowed true = true := rfl

/-! ### 第一百七十一条：拖航内部过错责任与承拖方免责 -/

/-- 按过错程度比例的份额：loss × own / (own + other)。分母为零时 Nat 除法取零，
对应「无过错即无责任」。 -/
@[legal_model]
def proportionalShare (loss ownDegree otherDegree : Nat) : Nat :=
  loss * ownDegree / (ownDegree + otherDegree)

/-- 自己过错程度为零的，不分担损失。 -/
theorem share_zero_own_degree (loss other : Nat) : proportionalShare loss 0 other = 0 := by
  simp [proportionalShare]

/-- 单方过错：过错方按比例承担全部损失。 -/
theorem single_fault_bears_full_loss (loss degree : Nat) (h : 0 < degree) :
    proportionalShare loss degree 0 = loss := by
  unfold proportionalShare
  rw [Nat.add_zero]
  exact Nat.mul_div_left loss h

/-- 份额不超过损失总额。 -/
theorem share_capped_by_loss (loss own other : Nat) (h : 0 < own + other) :
    proportionalShare loss own other ≤ loss := by
  unfold proportionalShare
  have hle : loss * own ≤ loss * (own + other) :=
    Nat.mul_le_mul_left loss (Nat.le_add_right own other)
  have h1 : loss * own / (own + other) ≤ loss * (own + other) / (own + other) :=
    Nat.div_le_div_right hle
  have h2 : loss * (own + other) / (own + other) = loss := Nat.mul_div_left loss h
  omega

/-- 双方过错份额之和守恒于损失：可整除时不多分也不少分。 -/
theorem both_fault_shares_conserved (loss a b : Nat) (hab : 0 < a + b)
    (hdvd : (a + b) ∣ loss) :
    proportionalShare loss a b + proportionalShare loss b a = loss := by
  rcases hdvd with ⟨k, hk⟩
  have ha : proportionalShare loss a b = k * a := by
    unfold proportionalShare
    rw [hk, Nat.mul_assoc, Nat.mul_comm (a + b) (k * a)]
    exact Nat.mul_div_left (k * a) hab
  have hb : proportionalShare loss b a = k * b := by
    unfold proportionalShare
    rw [Nat.add_comm b a, hk, Nat.mul_assoc, Nat.mul_comm (a + b) (k * b)]
    exact Nat.mul_div_left (k * b) hab
  rw [ha, hb, ← Nat.mul_add k a b, Nat.mul_comm k (a + b), ← hk]

/-- 按过错程度的具体核算：损失 100、过错 30 比 70，前者承担 30。 -/
theorem share_30_of_100 : proportionalShare 100 30 70 = 30 := by decide

/-- 按过错程度的具体核算：损失 100、过错 70 比 30，前者承担 70。 -/
theorem share_70_of_100 : proportionalShare 100 70 30 = 70 := by decide

/-- 第一百七十一条第二款的两项免责事由。 -/
@[legal_auxiliary "拖轮一方两项免责事由的枚举，本身不作出法律判断"]
inductive TugExemptGround where
  /-- 拖轮船长、船员、引航员或者承拖方的其他受雇人、代理人在驾驶拖轮或者管理拖轮中的过错。 -/
  | nauticalFault
  /-- 拖轮在海上救助或者企图救助人命或者财产时的过错。 -/
  | salvageFault
  deriving DecidableEq, Repr

/-- 承拖方免责须由承拖方证明。 -/
@[legal_model]
def tugExemptForToweeLoss (ground : TugExemptGround) (tugProves : Bool) : Bool :=
  match ground with
  | .nauticalFault => tugProves
  | .salvageFault => tugProves

/-- 未经承拖方证明，任何免责事由均不成立。 -/
theorem tug_exemption_requires_proof (g : TugExemptGround) :
    tugExemptForToweeLoss g false = false := by
  cases g <;> rfl

/-- 驾驶管理中过错经证明的，承拖方免责。 -/
theorem nautical_fault_exempts_tug_when_proved :
    tugExemptForToweeLoss .nauticalFault true = true := rfl

/-- 海上救助或者企图救助中的过错经证明的，承拖方免责。 -/
theorem salvage_fault_exempts_tug_when_proved :
    tugExemptForToweeLoss .salvageFault true = true := rfl

/-- 拖航合同双方：承拖方与被拖方。 -/
@[legal_auxiliary "拖航合同双方主体的枚举，本身不作出法律判断"]
inductive TowParty where
  /-- 承拖方（拖轮一方）。 -/
  | tugOwner
  /-- 被拖方。 -/
  | towed
  deriving DecidableEq, Repr

/-- 免责只适用于「被拖方的损失」这一方向。 -/
@[legal_model]
def tugExemptionApplies (claimant : TowParty) (ground : TugExemptGround)
    (tugProves : Bool) : Bool :=
  match claimant with
  | .towed => tugExemptForToweeLoss ground tugProves
  | .tugOwner => false

/-- 同样经证明的免责事由，被拖方向承拖方索赔时成立，承拖方主张自身损失时则否。 -/
theorem exemption_only_against_towed_party_claim (g : TugExemptGround) :
    tugExemptionApplies .towed g true = true ∧
      tugExemptionApplies .tugOwner g true = false := by
  cases g <;> simp [tugExemptionApplies, tugExemptForToweeLoss]

/-- 第一百七十一条第三款：本条仅在合同没有约定或者没有不同约定时适用。 -/
@[legal_model]
def towageRuleEffective (statutoryConclusion agreedDifferent : Bool) : Bool :=
  statutoryConclusion && !agreedDifferent

/-- 有不同约定时，法定结论让位（任意性）。 -/
theorem towage_rules_default_only (c : Bool) : towageRuleEffective c true = false := by
  cases c <;> rfl

/-- 无不同约定时，法定结论原样生效。 -/
theorem towage_rules_apply_without_agreement (c : Bool) :
    towageRuleEffective c false = c := by
  cases c <;> rfl

/-! ### 第一百七十二条：拖航对第三人的连带责任 -/

/-- 第三人损害类型：财产损失与人身伤亡。 -/
@[legal_auxiliary "第三人损害类型的枚举，本身不作出法律判断"]
inductive HarmKind where
  /-- 财产损失。 -/
  | propertyLoss
  /-- 人身伤亡。 -/
  | personalInjury
  deriving DecidableEq, Repr

/-- 第一百七十二条的对外责任：连带，故不论财产还是人身，任一方对外均负担全额。 -/
@[legal_model]
def towageThirdPartyLiability (kind : HarmKind) (loss : Nat) : Nat :=
  match kind with
  | .propertyLoss => loss
  | .personalInjury => loss

/-- 拖航对第三人的财产损失承担连带责任。 -/
theorem towage_joint_liability_property :
    towageThirdPartyLiability .propertyLoss 500 = 500 := rfl

/-- 拖航对第三人的人身伤亡承担连带责任。 -/
theorem towage_joint_liability_injury :
    towageThirdPartyLiability .personalInjury 500 = 500 := rfl

/-- 对外全额对两种损害类型一致。 -/
theorem towage_external_liability_full (kind : HarmKind) (loss : Nat) :
    towageThirdPartyLiability kind loss = loss := by
  cases kind <;> rfl

/-- 内部追偿权：实际支付的赔偿减去自己应当承担的比例。 -/
@[legal_model]
def towageContributionRight (paid ownShare : Nat) : Nat := paid - ownShare

/-- 支付额等于自己份额时，无追偿权。 -/
theorem towage_no_contribution_at_own_share (share : Nat) :
    towageContributionRight share share = 0 := by
  simp [towageContributionRight]

/-- 按过错比例计算自己份额之后的实际追偿额。 -/
@[legal_model]
def towageContributionAfterPayment (paid loss ownDegree otherDegree : Nat) : Nat :=
  towageContributionRight paid (proportionalShare loss ownDegree otherDegree)

/-- 连带赔付全额后的追偿额等于对方的份额（可整除时守恒）。 -/
theorem towage_contribution_conservation (loss a b : Nat) (hab : 0 < a + b)
    (hdvd : (a + b) ∣ loss) :
    towageContributionAfterPayment loss loss a b = proportionalShare loss b a := by
  unfold towageContributionAfterPayment towageContributionRight
  have hcons := both_fault_shares_conserved loss a b hab hdvd
  omega

/-- 具体核算：损失 100、过错 30 比 70，全额赔付 100 后追偿 70。 -/
theorem towage_contribution_30_70 :
    towageContributionAfterPayment 100 100 30 70 = 70 := by decide

/-- 第一百七十二条第二句「除合同另有约定外」的追偿权默认性。 -/
@[legal_model]
def towageContributionDefault (agreedDifferent : Bool) : Bool := !agreedDifferent

/-- 有不同约定的，法定追偿权不适用。 -/
theorem towage_contribution_default_only :
    towageContributionDefault true = false := rfl

/-- 无不同约定的，法定追偿权适用。 -/
theorem towage_contribution_applies_without_agreement :
    towageContributionDefault false = true := rfl

/-- 本模块采用的读法：合同约定只调整内部追偿，不改变对第三人的连带责任。 -/
@[legal_model]
def towageExternalJointAlways (_agreedDifferent : Bool) : Bool := true

/-- 约定不同也不改变对第三人的连带赔偿责任。 -/
theorem towage_external_joint_not_derogable_by_contract :
    towageExternalJointAlways true = true := rfl

/-! ### 第一百七十三条：拖航的定性转换（视为海上货物运输） -/

/-- 重新定性为海上货物运输的三个要件：拖轮所有人拖带其所有的或者经营的驳船、
载运货物、经海路由一港运至另一港。 -/
@[legal_model]
def requalifyAsCarriage (ownerTowsOwnOrOperatedBarge carriesCargo seaFromPortToPort : Bool) :
    Bool :=
  ownerTowsOwnOrOperatedBarge && carriesCargo && seaFromPortToPort

/-- 三个要件齐备的，视为海上货物运输。 -/
theorem all_three_conditions_requalify : requalifyAsCarriage true true true = true := rfl

/-- 驳船未载运货物的，仍是海上拖航合同。 -/
theorem no_cargo_stays_towage : requalifyAsCarriage true false true = false := rfl

/-- 拖轮所有人未拖带其所有的或者经营的驳船的，仍是海上拖航合同。 -/
theorem unrelated_barge_stays_towage : requalifyAsCarriage false true true = false := rfl

/-- 未经海路由一港运至另一港的，仍是海上拖航合同。 -/
theorem same_port_not_requalified : requalifyAsCarriage true true false = false := rfl

/-- 拖航的制度归属。 -/
@[legal_auxiliary "拖航制度归属的枚举：海上拖航合同与海上货物运输，本身不作出法律判断"]
inductive TowageRegime where
  /-- 海上拖航合同（第七章）。 -/
  | towage
  /-- 海上货物运输（第四章）。 -/
  | goodsCarriage
  deriving DecidableEq, Repr

/-- 由三个要件决定该次拖带适用哪一制度。 -/
@[legal_model]
def regimeOfTowage (requalified : Bool) : TowageRegime :=
  if requalified then .goodsCarriage else .towage

/-- 要件齐备的，进入海上货物运输制度。 -/
theorem requalified_is_carriage : regimeOfTowage true = .goodsCarriage := rfl

/-- 要件不齐备的，保留在海上拖航合同制度。 -/
theorem nonrequalified_is_towage : regimeOfTowage false = .towage := rfl

/-- 第一百七十三条「视为海上货物运输」的合同范围读法：整份合同转为货物运输（真）
还是仅拖轮所有人自身拖带段转为货物运输（假）。 -/
@[legal_model]
def requalificationScope (wholeContract : Bool) (towageFee carriageFee : Nat) : Nat :=
  if wholeContract then towageFee + carriageFee else towageFee

/-- 整份合同读法：两段费用合并。 -/
theorem whole_contract_requalification : requalificationScope true 30 70 = 100 := by decide

/-- 仅拖带段读法：只计拖航费。 -/
theorem towage_leg_only_requalification : requalificationScope false 30 70 = 30 := rfl

/-- 两种读法给出不同金额，故第 173 条的合同范围是需要司法解释填补的口径。 -/
theorem requalification_scope_readings_differ :
    requalificationScope true 30 70 ≠ requalificationScope false 30 70 := by
  decide

/-! ## 三、第八章 船舶碰撞（第一百七十四至一百七十九条） -/

/-! ### 第一百七十四条：碰撞的定义与船艇的扩展适用 -/

/-- 船舶碰撞的四个要件：接触、损害、海上或者与海相通的可航水域、船舶。 -/
@[legal_model]
def collisionOccurrenceOk (contact damage navigableWaters vessel : Bool) : Bool :=
  contact && damage && navigableWaters && vessel

/-- 没有接触的，不构成第一百七十四条的船舶碰撞。 -/
theorem contact_required_for_collision :
    collisionOccurrenceOk false true true true = false := rfl

/-- 没有损害的，不构成船舶碰撞。 -/
theorem damage_required_for_collision :
    collisionOccurrenceOk true false true true = false := rfl

/-- 须发生在海上或者与海相通的可航水域。 -/
theorem navigable_waters_required :
    collisionOccurrenceOk true true false true = false := rfl

/-- 四要件齐备的，构成船舶碰撞。 -/
theorem collision_established : collisionOccurrenceOk true true true true = true := rfl

/-- 第一百七十四条第二款：船舶与船舶以外的非军事、非政府公务船艇之间的碰撞。 -/
@[legal_model]
def nonMilitaryCraftCovered (nonMilitaryNonGovernment : Bool) : Bool := nonMilitaryNonGovernment

/-- 军事或者政府公务船艇的碰撞被排除。 -/
theorem military_or_government_craft_excluded :
    nonMilitaryCraftCovered false = false := rfl

/-- 非军事、非政府公务的船艇碰撞适用本章。 -/
theorem non_military_craft_collision_covered :
    nonMilitaryCraftCovered true = true := rfl

/-! ### 第一百七十五条：船长施救义务与通知义务 -/

/-- 船长施救义务以「不严重危及本船和船上人员安全」为条件。 -/
@[legal_model]
def collisionRescueDuty (notSeriouslyEndangering : Bool) : Bool := notSeriouslyEndangering

/-- 施救将严重危及本船或者船上人员安全时，尽力施救义务不成立。 -/
theorem rescue_duty_conditioned_on_safety : collisionRescueDuty false = false := rfl

/-- 不存在严重危及时，船长应尽力施救。 -/
theorem rescue_duty_when_safe : collisionRescueDuty true = true := rfl

/-- 第一百七十五条第二款的四项通知事项。 -/
@[legal_auxiliary "碰撞通知四项事项的枚举，本身不作出法律判断"]
inductive CollisionNoticeItem where
  /-- 船舶名称。 -/
  | shipName
  /-- 船籍港。 -/
  | homePort
  /-- 出发港。 -/
  | departurePort
  /-- 目的港。 -/
  | destinationPort
  deriving DecidableEq, Repr

/-- 四项通知事项的清单。 -/
@[legal_model]
def collisionNoticeItems : List CollisionNoticeItem :=
  [.shipName, .homePort, .departurePort, .destinationPort]

/-- 通知清单恰为四项。 -/
theorem collision_notice_four_items : collisionNoticeItems.length = 4 := rfl

/-- 通知义务的内容：尽可能通知；不能通知时无违反。 -/
@[legal_model]
def collisionNoticeDuty (canNotify : Bool) : Bool := canNotify

/-- 事实上无法通知时，通知义务不成立。 -/
theorem notice_duty_not_required_when_impossible :
    collisionNoticeDuty false = false := rfl

/-- 可以通知时，应通知四项事项。 -/
theorem notice_duty_when_possible : collisionNoticeDuty true = true := rfl

/-! ### 第一百七十六至一百七十八条：碰撞责任的四类情形 -/

/-- 碰撞的过错形态，覆盖第一百七十六条、第一百七十七条与第一百七十八条第一款。 -/
@[legal_auxiliary "碰撞过错形态的枚举，本身不作出法律判断"]
inductive CollisionFaultCase where
  /-- 不可抗力或者其他不能归责于任何一方的原因（第一百七十六条）。 -/
  | noFault
  /-- 无法查明的原因（第一百七十六条）。 -/
  | causeUnknown
  /-- 一船的过错（第一百七十七条）。 -/
  | oneShipFault
  /-- 互有过错，按过错程度的比例（第一百七十八条第一款前段）。 -/
  | bothFaults
  /-- 过错程度相当（第一百七十八条第一款后段）。 -/
  | equalFaults
  /-- 互有过错但过错程度的比例无法判定（第一百七十八条第一款后段）。 -/
  | ratioUnknown
  deriving DecidableEq, Repr

/-- 本章下「有过错的这一方」应承担的金额。ownDegree 与 otherDegree 分别是两船过错程度。 -/
@[legal_model]
def collisionOwnShare (c : CollisionFaultCase) (loss ownDegree otherDegree : Nat) : Nat :=
  match c with
  | .noFault => 0
  | .causeUnknown => 0
  | .oneShipFault => loss
  | .bothFaults => proportionalShare loss ownDegree otherDegree
  | .equalFaults => loss / 2
  | .ratioUnknown => loss / 2

/-- 不可抗力或者其他不能归责于任何一方的原因：互不承担赔偿责任。 -/
theorem no_fault_no_liability (loss : Nat) :
    collisionOwnShare .noFault loss 0 0 = 0 := rfl

/-- 无法查明的原因：互不承担赔偿责任。 -/
theorem unknown_cause_no_liability (loss : Nat) :
    collisionOwnShare .causeUnknown loss 0 0 = 0 := rfl

/-- 一船的过错：有过错方承担全部赔偿责任。 -/
theorem one_ship_fault_fully_liable (loss : Nat) :
    collisionOwnShare .oneShipFault loss 0 0 = loss := rfl

/-- 互有过错：按过错程度比例。损失 100、过错 30 比 70 的，占有过错 30 的船承担 30。 -/
theorem both_faults_proportional_30_70 :
    collisionOwnShare .bothFaults 100 30 70 = 30 := by decide

/-- 同一组比例下另一船的份额是 70。 -/
theorem both_faults_proportional_70_30 :
    collisionOwnShare .bothFaults 100 70 30 = 70 := by decide

/-- 过错程度相当：平均承担。 -/
theorem equal_faults_average (loss : Nat) :
    collisionOwnShare .equalFaults loss 0 0 = loss / 2 := rfl

/-- 互有过错但比例无法判定：平均承担。 -/
theorem ratio_unknown_average (loss : Nat) :
    collisionOwnShare .ratioUnknown loss 0 0 = loss / 2 := rfl

/-- 「原因不明」与「互有过错但比例无法判定」后果不同：前者零责任，后者平均。 -/
theorem unknown_cause_vs_ratio_unknown :
    collisionOwnShare .causeUnknown 100 0 0 ≠ collisionOwnShare .ratioUnknown 100 0 0 := by
  decide

/-- 「原因不明」与「双方无过失」在赔偿后果上相同（均为零），但事实前提不同。 -/
theorem unknown_cause_equals_no_fault_outcome (loss : Nat) :
    collisionOwnShare .causeUnknown loss 0 0 = collisionOwnShare .noFault loss 0 0 := rfl

/-- 「过错程度相当」与「比例无法判定」在赔偿后果上相同（均为平均）。 -/
theorem equal_fault_and_unknown_ratio_same_outcome (loss : Nat) :
    collisionOwnShare .equalFaults loss 0 0 =
      collisionOwnShare .ratioUnknown loss 0 0 := rfl

/-- 两船在互有过错时的份额对。 -/
@[legal_model]
def bothFaultPair (loss ownDegree otherDegree : Nat) : Nat × Nat :=
  (proportionalShare loss ownDegree otherDegree,
   proportionalShare loss otherDegree ownDegree)

/-- 30 比 70 的过错在损失 100 上分成 (30, 70)。 -/
theorem both_fault_pair_30_70 : bothFaultPair 100 30 70 = (30, 70) := by decide

/-- 两船份额合计守恒于损失（可整除时）。 -/
theorem both_fault_pair_conserves (loss a b : Nat) (hab : 0 < a + b)
    (hdvd : (a + b) ∣ loss) :
    (bothFaultPair loss a b).1 + (bothFaultPair loss a b).2 = loss := by
  unfold bothFaultPair
  exact both_fault_shares_conserved loss a b hab hdvd

/-- 第一百七十八条第二款前句：碰撞造成的船舶以及船上货物和其他财产的损失，
由互有过错的船舶按第一款规定的比例承担。 -/
@[legal_model]
def bothShipsPropertyLiability (loss ownDegree otherDegree : Nat) : Nat × Nat :=
  bothFaultPair loss ownDegree otherDegree

/-- 两船自身的船舶、货物及其他财产损失按过错比例分担。 -/
theorem ship_and_cargo_loss_follows_fault_ratio :
    bothShipsPropertyLiability 100 30 70 = (30, 70) := by decide

/-! ### 第一百七十八条第二、三款：对第三人财产与人身伤亡的二分 -/

/-- 互有过错船舶对第三人的赔偿责任：
财产损失按份（不超过自己比例），人身伤亡连带（对外全额）。 -/
@[legal_model]
def collisionThirdPartyLiability (kind : HarmKind) (loss ownShare : Nat) : Nat :=
  match kind with
  | .propertyLoss => ownShare
  | .personalInjury => loss

/-- 对第三人财产损失：各船仅按自己的比例份额赔偿。 -/
theorem property_liability_is_own_share (loss ownShare : Nat) :
    collisionThirdPartyLiability .propertyLoss loss ownShare = ownShare := rfl

/-- 对第三人人身伤亡：每一方对外均负担全额（连带）。 -/
theorem injury_liability_is_full_loss (loss ownShare : Nat) :
    collisionThirdPartyLiability .personalInjury loss ownShare = loss := rfl

/-- 二分的核心：份额小于全额时，同一碰撞对财产的责任严格小于对人身伤亡的责任。 -/
theorem liability_dichotomy (loss ownShare : Nat) (h : ownShare < loss) :
    collisionThirdPartyLiability .propertyLoss loss ownShare <
      collisionThirdPartyLiability .personalInjury loss ownShare := by
  unfold collisionThirdPartyLiability
  exact h

/-- 第一百七十八条第二款后句：各船对第三人财产的赔偿责任不超过其应当承担的比例。 -/
theorem property_liability_capped (loss ownShare paid : Nat) (hpaid : paid ≤ ownShare) :
    paid ≤ collisionThirdPartyLiability .propertyLoss loss ownShare := by
  unfold collisionThirdPartyLiability
  exact hpaid

/-- 第一百七十八条第三款：对第三人人身伤亡的连带责任下，超过自己份额的支付有追偿权。 -/
@[legal_model]
def collisionContribution (kind : HarmKind) (paid ownShare : Nat) : Nat :=
  match kind with
  | .propertyLoss => 0
  | .personalInjury => paid - ownShare

/-- 对第三人财产损失按份承担，不存在内部追偿。 -/
theorem property_no_contribution (paid ownShare : Nat) :
    collisionContribution .propertyLoss paid ownShare = 0 := rfl

/-- 对第三人人身伤亡，全额赔付后向另一船追偿对方份额。 -/
theorem injury_contribution_after_full_payment (loss own other : Nat)
    (hsum : own + other = loss) (hle : own ≤ loss) :
    collisionContribution .personalInjury loss own = other := by
  simp only [collisionContribution]
  omega

/-- 追偿后的净负担：实际支付减去追回。 -/
@[legal_model]
def collisionNetBurden (paid recovered : Nat) : Nat := paid - recovered

/-- 连带全额赔付方追回对方份额后，净负担恰好是自己的份额。 -/
theorem full_payer_net_burden_is_own_share (loss own other : Nat)
    (hsum : own + other = loss) :
    collisionNetBurden loss other = own := by
  unfold collisionNetBurden
  omega

/-- 对财产按份赔偿的一方，支付自己份额后净负担即该份额。 -/
theorem property_payer_net_burden_is_own_share (own : Nat) :
    collisionNetBurden own 0 = own := by
  simp [collisionNetBurden]

/-- 第七章与第八章对第三人财产损失的责任结构比较。 -/
@[legal_auxiliary "拖航与碰撞两种制度的枚举，本身不作出法律判断"]
inductive LiabilityRegime where
  /-- 拖航合同（第七章）。 -/
  | towage
  /-- 船舶碰撞（第八章）。 -/
  | collision
  deriving DecidableEq, Repr

/-- 对第三人财产损失：拖航连带（全额），碰撞按份（自己份额）。 -/
@[legal_model]
def thirdPartyPropertyLiability (regime : LiabilityRegime) (loss ownShare : Nat) : Nat :=
  match regime with
  | .towage => loss
  | .collision => ownShare

/-- 拖航对第三人财产损失为全额连带。 -/
theorem towage_property_liability_joint (loss ownShare : Nat) :
    thirdPartyPropertyLiability .towage loss ownShare = loss := rfl

/-- 碰撞对第三人财产损失为按份责任。 -/
theorem collision_property_liability_several (loss ownShare : Nat) :
    thirdPartyPropertyLiability .collision loss ownShare = ownShare := rfl

/-- 同一次第三人财产损失，两章制度给出不同责任结构。 -/
theorem chapter_seven_and_chapter_eight_property_differ (loss own : Nat) (h : own < loss) :
    thirdPartyPropertyLiability .towage loss own ≠
      thirdPartyPropertyLiability .collision loss own := by
  simp only [thirdPartyPropertyLiability]
  omega

/-! ### 第一百七十九条：无接触碰撞的扩展适用 -/

/-- 第一百七十九条的扩展适用：操纵不当或者不遵守航行规章，且造成损失。 -/
@[legal_model]
def noContactExtension (improperManeuverOrRuleBreach lossCaused : Bool) : Bool :=
  improperManeuverOrRuleBreach && lossCaused

/-- 操纵不当或者不遵守航行规章、虽无接触但造成损失的，适用本章。 -/
theorem no_contact_extension_applies : noContactExtension true true = true := rfl

/-- 没有操纵不当或者不遵守航行规章的，扩展适用不成立。 -/
theorem no_contact_without_improper_conduct_not_applicable :
    noContactExtension false true = false := rfl

/-- 没有造成损失的，扩展适用不成立。 -/
theorem improper_conduct_without_loss_not_applicable :
    noContactExtension true false = false := rfl

/-! ## 四、与船舶担保物权的交叉 -/

/-- 碰撞责任不影响担保物权的受偿序：直接复用 MaritimeShipSecurity 的顺位模型。 -/
@[legal_model]
def collisionSecurityOrder (a b : SecurityKind) : Bool := securityPrecedes a b

/-- 碰撞发生与否、比例如何，担保物权的受偿序不变。 -/
theorem collision_does_not_change_security_order (a b : SecurityKind) :
    collisionSecurityOrder a b = securityPrecedes a b := rfl

/-- 碰撞引起的人身伤亡、财产赔偿请求属于船舶优先权，优先于船舶留置权受偿。 -/
theorem collision_maritime_lien_precedes_ship_lien :
    collisionSecurityOrder .maritimeLien .shipLien = true := by decide

/-! ## 五、解释空白的证成 -/

/-- 平均责任的向下取整读法。 -/
@[legal_model]
def averageFloor (loss : Nat) : Nat := loss / 2

/-- 平均责任的向上取整读法。 -/
@[legal_model]
def averageCeiling (loss : Nat) : Nat := (loss + 1) / 2

/-- 损失为 1（分）时，向下取整为 0、向上取整为 1，两种读法金额不同。 -/
theorem average_rounding_readings_diverge : averageFloor 1 ≠ averageCeiling 1 := by decide

/-- 向下取整读法在奇数损失上两份份额之和小于损失，不能守恒。 -/
theorem average_floor_does_not_conserve :
    averageFloor 1 + averageFloor 1 ≠ 1 := by decide

/-- 第一百七十六条与第一百七十八条交界处的分类空白：一船过错已查明、另一船是否有过错
无法查明时，按「原因不明」读法（零责任）与按「比例无法判定」读法（平均）后果不同。 -/
theorem unclear_mutual_fault_classification_changes_outcome :
    collisionOwnShare .causeUnknown 100 0 0 ≠ collisionOwnShare .ratioUnknown 100 0 0 := by
  decide

/-! ## 六、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第一百七十八条原文与版本定位（主法源）。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 178, "0"⟩
  quotation := "船舶发生碰撞，碰撞的船舶互有过错的，各船按照过错程度的比例承担赔偿责任；过错程度相当或者过错程度的比例无法判定的，平均承担赔偿责任。\n互有过错的船舶，对碰撞造成的船舶以及船上货物和其他财产的损失，依照前款规定的比例承担赔偿责任。碰撞造成第三人财产损失的，各船的赔偿责任均不超过其应当承担的比例。\n互有过错的船舶，对造成的第三人的人身伤亡，承担连带赔偿责任。一船支付的赔偿超过本条第一款规定的比例的，有权向其他有过错的船舶追偿。"

/-- 第一百六十四条原文：海上拖航合同的定义与港区内拖轮服务的排除。 -/
@[legal_source] def statuteText164 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 164, "0"⟩
  quotation := "海上拖航合同，是指承拖方用拖轮将被拖物经海路从一地拖至另一地，而由被拖方支付拖航费的合同。\n本章规定不适用于在港区内对船舶提供的拖轮服务。"

/-- 第一百六十五条原文：书面形式与七项约定事项。 -/
@[legal_source] def statuteText165 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 165, "0"⟩
  quotation := "海上拖航合同应当采用书面形式订立。海上拖航合同的内容，主要包括承拖方和被拖方的名称和住所、拖轮和被拖物的名称和主要尺度、拖轮马力、起拖地和目的地、起拖日期、拖航费及其支付方式，以及其他有关事项。"

/-- 第一百六十六条原文：承拖方与被拖方的谨慎处理与适拖义务。 -/
@[legal_source] def statuteText166 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 166, "0"⟩
  quotation := "承拖方在起拖前和起拖当时，应当谨慎处理，使拖轮处于适航、适拖状态，妥善配备船员，配置拖航索具和配备供应品以及该航次必备的其他装置、设备。\n被拖方在起拖前和起拖当时，应当做好被拖物的拖航准备，谨慎处理，使被拖物处于适拖状态，并向承拖方如实说明被拖物的情况，按照规定提供有关检验机构签发的被拖物适合拖航的证书和有关文件。"

/-- 第一百六十七条原文：起拖前不可归责原因致合同不能履行的解除与退还。 -/
@[legal_source] def statuteText167 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 167, "0"⟩
  quotation := "起拖前，因不可抗力或者其他不能归责于双方的原因致使合同不能履行的，双方均可以解除合同，并互相不承担赔偿责任。除合同另有约定外，拖航费已经支付的，承拖方应当退还给被拖方。"

/-- 第一百六十八条原文：起拖后不可归责原因致合同不能继续履行的解除与费用。 -/
@[legal_source] def statuteText168 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 168, "0"⟩
  quotation := "起拖后，因不可抗力或者其他不能归责于双方的原因致使合同不能继续履行的，双方均可以解除合同，并互相不承担赔偿责任。除合同另有约定外，拖航费按照实际完成的拖航部分确定。"

/-- 第一百六十九条原文：被拖物不能拖至目的地时的替代交付与拟制履行。 -/
@[legal_source] def statuteText169 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 169, "0"⟩
  quotation := "因不可抗力或者其他不能归责于双方的原因致使被拖物不能拖至目的地的，除合同另有约定外，承拖方可以在目的地的邻近地点或者拖轮船长选定的安全的港口或者锚泊地，将被拖物移交给被拖方或者其代理人，视为已经履行合同。"

/-- 第一百七十条原文：拖航费与其他合理费用未支付时的留置权。 -/
@[legal_source] def statuteText170 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 170, "0"⟩
  quotation := "被拖方未按照约定支付拖航费和其他合理费用的，承拖方对被拖物享有留置权。"

/-- 第一百七十一条原文：拖航内部过错责任、两项免责与任意性。 -/
@[legal_source] def statuteText171 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 171, "0"⟩
  quotation := "在海上拖航过程中，承拖方或者被拖方遭受的损失，由一方的过错造成的，有过错的一方应当承担赔偿责任；由双方过错造成的，各方按照过错程度的比例承担赔偿责任。\n虽有前款规定，经承拖方证明，被拖方的损失是由于下列原因之一造成的，承拖方不承担赔偿责任：\n（一）拖轮船长、船员、引航员或者承拖方的其他受雇人、代理人在驾驶拖轮或者管理拖轮中的过错；\n（二）拖轮在海上救助或者企图救助人命或者财产时的过错。\n本条规定仅在海上拖航合同没有约定或者没有不同约定时适用。"

/-- 第一百七十二条原文：拖航对第三人的连带责任与内部追偿。 -/
@[legal_source] def statuteText172 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 172, "0"⟩
  quotation := "在海上拖航过程中，由于承拖方或者被拖方的过错，造成第三人人身伤亡或者财产损失的，承拖方和被拖方对第三人承担连带赔偿责任。除合同另有约定外，一方支付的赔偿超过其应当承担的比例的，对另一方有追偿权。"

/-- 第一百七十三条原文：拖轮所有人拖带其所有的或者经营的驳船载运货物的定性转换。 -/
@[legal_source] def statuteText173 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 173, "0"⟩
  quotation := "拖轮所有人拖带其所有的或者经营的驳船载运货物，经海路由一港运至另一港的，视为海上货物运输。"

/-- 第一百七十四条原文：船舶碰撞的定义与船艇的扩展适用。 -/
@[legal_source] def statuteText174 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 174, "0"⟩
  quotation := "船舶碰撞，是指船舶在海上或者与海相通的可航水域发生接触造成损害的事故。\n船舶与船舶以外的任何其他非用于军事或者政府公务的船艇之间发生碰撞，适用本章的规定。"

/-- 第一百七十五条原文：船长施救义务与四项通知义务。 -/
@[legal_source] def statuteText175 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 175, "0"⟩
  quotation := "船舶发生碰撞，当事船舶的船长在不严重危及本船和船上人员安全的情况下，对于相碰的船舶和船上人员应当尽力施救。\n碰撞船舶的船长应当尽可能将其船舶名称、船籍港、出发港和目的港通知对方。"

/-- 第一百七十六条原文：不可归责原因或者无法查明的原因，互不承担赔偿责任。 -/
@[legal_source] def statuteText176 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 176, "0"⟩
  quotation := "船舶发生碰撞，是由于不可抗力或者其他不能归责于任何一方的原因或者无法查明的原因造成的，碰撞各方互相不承担赔偿责任。"

/-- 第一百七十七条原文：一船过错由该船承担赔偿责任。 -/
@[legal_source] def statuteText177 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 177, "0"⟩
  quotation := "船舶发生碰撞，是由于一船的过错造成的，由有过错的船舶承担赔偿责任。"

/-- 第一百七十九条原文：无接触但操纵不当或者不遵守航行规章造成损失的扩展适用。 -/
@[legal_source] def statuteText179 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 179, "0"⟩
  quotation := "船舶因操纵不当或者不遵守航行规章，虽然实际上没有与其他船舶发生碰撞，但是使其他船舶以及船上的人员、货物或者其他财产遭受损失的，适用本章的规定。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (partArticleCount, coveredArticle, towageContractOk, harborTugCovered, towageTerms,
   towageWrittenOk, tugDutiesOk, towedDutiesOk, towageDutiesBothOk, nonBlameworthyCause,
   terminationAllowed, terminationMutualExemption, refundBeforeStart, earnedFee,
   terminationFeeByPhase, alternativeDelivery, towageLienExists, towageLienObjectIsTowed,
   proportionalShare, tugExemptForToweeLoss, tugExemptionApplies, towageRuleEffective,
   towageThirdPartyLiability, towageContributionRight, towageContributionAfterPayment,
   towageContributionDefault, towageExternalJointAlways, requalifyAsCarriage,
   regimeOfTowage, requalificationScope, collisionOccurrenceOk, nonMilitaryCraftCovered,
   collisionRescueDuty, collisionNoticeItems, collisionNoticeDuty, collisionOwnShare,
   bothFaultPair, bothShipsPropertyLiability, collisionThirdPartyLiability,
   collisionContribution, collisionNetBurden, thirdPartyPropertyLiability, noContactExtension,
   collisionSecurityOrder, averageFloor, averageCeiling)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第七章海上拖航合同（第一百六十四至一百七十三条）与第八章船舶碰撞（第一百七十四至一百七十九条）：拖航的义务结构、终止与费用、留置权与免责、定性转换，碰撞责任四分（无过失、原因不明、单方过失、双方过失含比例相当或者比例不明），以及对第三人财产按份与人身连带二分、内部追偿守恒"
      scopeNote := "覆盖第一百六十四至一百七十九条共 16 条。港区内对船舶的拖轮服务由第一百六十四条第二款排除；第 173 条视为海上货物运输后的实体规则由 MaritimeCargoCarriage 与 MaritimeCargoDocuments 承担；船舶担保物权顺位复用 MaritimeShipSecurity；金额以同一计量单位的自然数按份表示，过错程度、适拖状态与港口安全等属外部事实"
      supporting :=
        [⟨statuteText164, .relatedProvision, "第一百六十四条提供海上拖航合同的定义与港区内拖轮服务的排除"⟩,
         ⟨statuteText165, .relatedProvision, "第一百六十五条提供书面形式与七项约定事项"⟩,
         ⟨statuteText166, .relatedProvision, "第一百六十六条提供承拖方与被拖方的谨慎处理与适拖义务"⟩,
         ⟨statuteText167, .relatedProvision, "第一百六十七条提供起拖前不可归责原因的解除与退还"⟩,
         ⟨statuteText168, .relatedProvision, "第一百六十八条提供起拖后不可归责原因的解除与按完成部分计费"⟩,
         ⟨statuteText169, .relatedProvision, "第一百六十九条提供不能拖至目的地时的替代交付与拟制履行"⟩,
         ⟨statuteText170, .relatedProvision, "第一百七十条提供被拖物上的留置权"⟩,
         ⟨statuteText171, .relatedProvision, "第一百七十一条提供拖航内部过错责任、两项免责与任意性"⟩,
         ⟨statuteText172, .relatedProvision, "第一百七十二条提供拖航对第三人的连带责任与内部追偿"⟩,
         ⟨statuteText173, .relatedProvision, "第一百七十三条提供拖航视为海上货物运输的定性转换"⟩,
         ⟨statuteText174, .relatedProvision, "第一百七十四条提供船舶碰撞的定义与船艇的扩展适用"⟩,
         ⟨statuteText175, .relatedProvision, "第一百七十五条提供船长施救义务与四项通知义务"⟩,
         ⟨statuteText176, .relatedProvision, "第一百七十六条提供不可归责原因与原因不明的互不赔偿"⟩,
         ⟨statuteText177, .relatedProvision, "第一百七十七条提供一船过错的全部赔偿责任"⟩,
         ⟨statuteText179, .relatedProvision, "第一百七十九条提供无接触时对本章的扩展适用"⟩]
      assumptions := ["金额以同一计量单位的自然数记录，份额除法为 Nat 整除并在守恒定理中显式给出可整除前提", "过错程度、适拖状态、谨慎处理、安全港口等事实认定属外部事实，以布尔项记录", "第 173 条视为海上货物运输后，承运人具体权利义务由第四章模块承担", "第 178 条第三款所称第三人不区分是否在船上，只要不是互有过错的碰撞船舶本身", "第 172 条「除合同另有约定外」采用仅及于内部追偿的读法"]
      externalFacts := ["是否采用书面形式、合同是否另有约定或者不同约定", "是否由拖轮拖带、是否经海路、是否从一地拖至另一地、是否在港区内提供拖轮服务", "拖轮是否适航、适拖，船员、索具、供应品与其他装置设备是否配备", "被拖物是否处于适拖状态、是否如实说明情况、是否提供适拖证书与有关文件", "是否存在不可抗力或者其他不能归责于双方、任何一方的原因", "实际完成的拖航部分与拖航费数额", "拖航费与其他合理费用是否未付", "双方过错程度及比例、承拖方能否证明免责事由", "拖轮所有人是否拖带其所有的或者经营的驳船、驳船是否载运货物、是否由一港运至另一港", "是否发生接触、是否造成损害、是否在海上或者与海相通的可航水域、是否为船舶或者非军事非政府公务船艇", "碰撞各船是否有过错、过错程度及比例、原因能否查明", "第三人损害是财产损失还是人身伤亡及其数额", "是否存在操纵不当或者不遵守航行规章、是否造成损失"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision
