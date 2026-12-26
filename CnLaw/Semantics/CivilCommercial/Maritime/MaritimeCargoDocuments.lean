import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments — 运输单证、货物交付、变更解除与多式联运

来源：`corpus/maritime_law.md` 第四章第四节至第八节（第七十三至一百零四条，
2025-10-28 修订本，2026-05-01 施行）。本模块覆盖运输单证（第七十三至八十一条）、
电子运输记录（第八十二至八十六条）、货物交付（第八十七至九十五条）、合同的变更和
解除（第九十六至九十九条）以及多式联运合同的特别规定（第一百至一百零四条）。

## 核心规则与结论

**一、提单记载事项是效力上的开放列举**。第七十四条第一款列举十一项内容，其中第八项
「多式联运提单增列接收货物地点和交付货物地点」只对多式联运提单增加，一般提单的
要求是十项。第二款明文规定「提单缺少前款规定的一项或者几项的，不影响提单的性质；
但是，提单应当符合本法第四十四条第七项的规定」：记载完整不是提单的效力要件，
「符合第四十四条第七项的提单定义」才是。本模块把这条结构写成 `billNatureOk`，
证明记载完整与否不影响效力、定义不满足才否定效力。列举在项数上封闭为十一项，
在效力上开放。

**二、提单的证据效力与对善意第三人的禁反言**。第七十八条：除依第七十六条批注外，
提单是承运人按提单记载收到货物或者货物已经装船的初步证据；承运人对善意第三人
提出与提单记载不同的证据不予承认。本模块把「批注」与「善意」两个变量写成
`contraryEvidenceAdmitted`，证出无批注时对善意第三人的反证被挡住，有批注才可反证。

**三、货物交付的通知期间**。第八十八条第二款对非显而易见灭失、损坏规定非集装箱
七日、集装箱十五日；第八十九条对迟延交付经济损失规定六十日。三者都采「交付的
次日起连续…日内」，复用 `MaritimeCore.periodElapsed`：以交付日的次日为起算点、
期间为长度，`noticeWindowElapsed` 为真即逾期。本模块证明通知窗口与「逾期」的
等价关系，并证出集装箱窗口严格长于非集装箱窗口、第七日与第十五日为最后一日。

**四、托运人解除权有代价**。第九十七条船舶在装货港开航前托运人可以解除合同，
但应支付约定运费的一半；已装船时并负担装货、卸货和其他有关费用。第九十八条则
规定不可抗力等不可归责事由下双方均可解除、互不赔偿，运费退还，已装船装卸费用
由托运人承担。两者在「开航前」重叠但代价结构不同。第九十七条「运费的一半」在
运费以分为奇数单位时如何舍入未作规定；本模块以整数除法取整展示该解释空白
（`odd_freight_half_leaves_one_unit_unspecified`）。

**五、多式联运的区段限额拼装**。第一百零三条规定区段确定的，经营人的赔偿责任、
责任限额和时效依调整该区段运输方式的法律确定；第一百零四条规定区段不能确定的，
适用本章承运人赔偿责任、责任限额和本法时效的规定。本模块以 `SegmentLaw` 承载
各区段法的限额与时效，`operativeCap` 在「已知区段取区段法限额 / 未知区段取本章
双轨限额 `MaritimeCargoCarriage.cargoLimit`」之间选择，再用 `multimodalRecovery`
取 `min 损失额 限额`。由此证出同一货物、同一损失在不同区段下赔偿不同，且区段
不能确定时本章限额与任一区段限额都不必相同；区段选择与限额拼装是两件事。

**六、两处解释空白**。其一，第九十七条「约定运费的一半」对奇数分单位未定舍入；
其二，收货人已行使合同权利但迟延、拒绝提货时，第九十三条第二款把费用和风险归
收货人，而第九十五条第二款把拍卖不足额追偿指向托运人，两处给出了不同的最终
承担对象，条文未规定优先关系。两者均登记为 `interpretiveGap`，不作立法缺陷。

## 建模口径

1. 行为标准（「合理」「及时」「客观条件」「易腐烂变质」等）与事实认定不进入模型，
   属外部事实。
2. 期间一律以自然数为日：起算日为事件日，届满日按 `periodElapsed` 的闭区间端点
   计算；「自次日起」以事件日次日为零点。
3. 金额以自然数记录；「运费的一半」按整数除法取整，舍入缺口由专门定理显式暴露。
4. 多式联运各区段的限额与时效以外部结构 `SegmentLaw` 给出，数值属外部法律事实。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

/-! ## 一、运输单证（第七十三至八十一条） -/

/-- 第七十三条：货物由承运人接收或者装船后，应托运人的要求，承运人应当签发提单。 -/
@[legal_model]
def billIssueDuty (received loaded requested : Bool) : Bool :=
  requested && (received || loaded)

/-- 第七十三条的签发条件：须有托运人要求，且货物已由承运人接收或者装船。 -/
theorem bill_issue_requires_request_and_receipt_or_loading (received loaded requested : Bool) :
    billIssueDuty received loaded requested = true ↔
      requested = true ∧ (received = true ∨ loaded = true) := by
  simp [billIssueDuty]

/-- 无托运人要求时不发生签发义务。 -/
theorem bill_issue_duty_without_request (received loaded : Bool) :
    billIssueDuty received loaded false = false := rfl

/-- 第七十三条提单签发人的三种情形：承运人、承运人授权的人、载货船舶船长。 -/
@[legal_auxiliary "第七十三条提单签发人分类的枚举载体，本身不作出法律判断"]
inductive BillSigner where
  | carrier
  | authorized
  | master
  deriving DecidableEq, Repr

/-- 第七十三条：承运人、承运人授权的人、载货船舶船长签发的提单均对承运人发生效力；
船长的签发视为代表承运人签发。 -/
@[legal_model]
def signerBindsCarrier (s : BillSigner) : Bool :=
  match s with
  | .carrier => true
  | .authorized => true
  | .master => true

/-- 三种签发人的签发都使承运人受约束。 -/
theorem all_bill_signers_bind_carrier (s : BillSigner) :
    signerBindsCarrier s = true := by
  cases s <;> rfl

/-- 船长签发与承运人本人签发对承运人有同一效力。 -/
theorem master_signature_equals_carrier_signature :
    signerBindsCarrier .master = signerBindsCarrier .carrier := rfl

/-- 第七十四条第一款列举的十一项提单记载事项。 -/
@[legal_auxiliary "第七十四条提单记载事项的枚举载体，本身不作出法律判断"]
inductive BillItem where
  | goods
  | carrier
  | vessel
  | shipper
  | consignee
  | loadPort
  | dischargePort
  | multimodalPlaces
  | issueInfo
  | freight
  | signature
  deriving DecidableEq, Repr

/-- 第七十四条第一款列举的十一项提单记载事项；第八项仅多式联运提单增列。 -/
@[legal_model]
def billItems : List BillItem :=
  [.goods, .carrier, .vessel, .shipper, .consignee, .loadPort, .dischargePort,
   .multimodalPlaces, .issueInfo, .freight, .signature]

/-- 第七十四条第一款的列举恰为十一项。 -/
theorem bill_items_are_eleven : billItems.length = 11 := rfl

/-- 第七十四条第一款：多式联运提单增列接收货物地点和交付货物地点，故需十一项；
一般提单不需要第八项，为十项。 -/
@[legal_model]
def requiredBillItemCount (multimodal : Bool) : Nat :=
  if multimodal then 11 else 10

/-- 多式联运提单需要十一项记载。 -/
theorem multimodal_bill_has_eleven_required_items :
    requiredBillItemCount true = 11 := rfl

/-- 一般提单需要十项记载（第八项为多式联运提单增列）。 -/
theorem general_bill_has_ten_required_items :
    requiredBillItemCount false = 10 := rfl

/-- 第七十四条第二款：提单缺少前款一项或者几项，不影响提单的性质；但应符合
第四十四条第七项的提单定义。记载完整与否不是效力要件。 -/
@[legal_model]
def billNatureOk (_itemsComplete meetsDefinition : Bool) : Bool :=
  meetsDefinition

/-- 缺少记载项不影响提单性质，只要满足第四十四条第七项的定义。 -/
theorem bill_valid_even_when_items_missing (meetsDefinition : Bool) :
    billNatureOk false meetsDefinition = meetsDefinition := rfl

/-- 不满足第四十四条第七项的定义时，记载完整也不成其为提单。 -/
theorem bill_invalid_when_definition_not_met :
    billNatureOk true false = false := rfl

/-- 只要满足定义，记载完整与否都不改变提单效力。 -/
theorem bill_validity_ignores_item_completeness (c : Bool) :
    billNatureOk c true = true := rfl

/-- 第七十五条：收货待运提单经加注承运船舶船名和装船日期后，视为已装船提单。 -/
@[legal_auxiliary "第七十五条提单装船状态的枚举载体，本身不作出法律判断"]
inductive BillStage where
  | receivedForShipment
  | shippedOnBoard
  deriving DecidableEq, Repr

/-- 第七十五条：加注船名与装船日期的收货待运提单，视为已装船提单。 -/
@[legal_model]
def annotatedStage (annotated : Bool) : BillStage :=
  if annotated then .shippedOnBoard else .receivedForShipment

/-- 加注后的收货待运提单视为已装船提单。 -/
theorem annotated_received_bill_is_shipped_bill :
    annotatedStage true = .shippedOnBoard := rfl

/-- 未加注的收货待运提单仍为收货待运提单。 -/
theorem unannotated_received_bill_stays_received :
    annotatedStage false = .receivedForShipment := rfl

/-- 第七十六条：承运人或者代其签发提单的人可以批注的根据。 -/
@[legal_auxiliary "第七十六条提单批注根据的枚举载体，本身不作出法律判断"]
inductive ReservationGround where
  | knowsDiscrepancy
  | reasonableSuspicion
  | shippedBillSuspicion
  | noMeansToCheck
  deriving DecidableEq, Repr

/-- 第七十六条所列的批注根据。 -/
@[legal_model]
def reservationGrounds : List ReservationGround :=
  [.knowsDiscrepancy, .reasonableSuspicion, .shippedBillSuspicion, .noMeansToCheck]

/-- 第七十六条的批注根据共四类。 -/
theorem reservation_grounds_are_four : reservationGrounds.length = 4 := rfl

/-- 第七十六条：知道或者有合理根据怀疑记载不符，或者没有适当方法核对的，可以批注；
`shippedOnly` 表示已装船提单下对已装船货物是否相符的怀疑。 -/
@[legal_model]
def reservationPermitted (knows suspicious shippedOnly noMeansToCheck : Bool) : Bool :=
  knows || suspicious || shippedOnly || noMeansToCheck

/-- 存在任何一种批注根据即可批注。 -/
theorem reservation_permitted_of_knowledge (h : knows = true) :
    reservationPermitted knows suspicious shippedOnly noMeans = true := by
  simp [reservationPermitted, h]

/-- 没有适当方法核对时也可以批注。 -/
theorem reservation_permitted_of_no_means (h : noMeans = true) :
    reservationPermitted knows suspicious shippedOnly noMeans = true := by
  simp [reservationPermitted, h]

/-- 四类根据都不存在时不发生批注权。 -/
theorem reservation_not_permitted_without_ground :
    reservationPermitted false false false false = false := rfl

/-- 第七十八条：除依第七十六条批注外，承运人向善意第三人提出的与提单记载不同的
证据不予承认；有合法批注或者相对人非善意时可以反证。 -/
@[legal_model]
def contraryEvidenceAdmitted (lawfulReservation goodFaithThirdParty : Bool) : Bool :=
  lawfulReservation || !goodFaithThirdParty

/-- 无合法批注时，承运人对善意第三人的反证被挡住。 -/
theorem bare_bill_blocks_contrary_evidence_against_good_faith_third_party :
    contraryEvidenceAdmitted false true = false := rfl

/-- 有第七十六条的合法批注时，可以对善意第三人反证。 -/
theorem reservation_admits_contrary_evidence_against_good_faith_third_party :
    contraryEvidenceAdmitted true true = true := rfl

/-- 相对人非善意时，无批注也可以提出反证。 -/
theorem contrary_evidence_against_non_good_faith_admitted :
    contraryEvidenceAdmitted false false = true := rfl

/-- 第七十七条：未在提单上批注货物表面状况的，视为货物表面状况良好。 -/
@[legal_model]
def apparentConditionDeemedGood (apparentAnnotation : Bool) : Bool :=
  !apparentAnnotation

/-- 未批注表面状况时视为表面状况良好。 -/
theorem no_apparent_annotation_deems_goods_good :
    apparentConditionDeemedGood false = true := rfl

/-- 已批注表面状况时不适用视为良好的拟制。 -/
theorem apparent_annotation_prevents_good_condition_deeming :
    apparentConditionDeemedGood true = false := rfl

/-- 第七十八条前半段：除依第七十六条批注外，签发的提单是承运人按提单记载
收到货物或者货物已经装船的初步证据。 -/
@[legal_model]
def billIsPrimaFacie (reservation : Bool) : Bool :=
  !reservation

/-- 无批注的提单是初步证据。 -/
theorem unreserved_bill_is_prima_facie :
    billIsPrimaFacie false = true := rfl

/-- 有批注的提单不适用初步证据规则。 -/
theorem reserved_bill_is_not_prima_facie :
    billIsPrimaFacie true = false := rfl

/-- 第七十九条：承运人与收货人、提单持有人之间的权利义务关系，按提单确定；
未签发提单的，适用本章有关规定。 -/
@[legal_auxiliary "第七十九条承运人与第三方权利义务关系法源的枚举载体，本身不作出法律判断"]
inductive BillRelationSource where
  | bill
  | chapter
  deriving DecidableEq, Repr

/-- 第七十九条的适用法源：签发提单时按提单，未签发时按本章。 -/
@[legal_model]
def relationSource (billIssued : Bool) : BillRelationSource :=
  if billIssued then .bill else .chapter

/-- 已签发提单时按提单确定权利义务关系。 -/
theorem bill_governs_relations_when_issued :
    relationSource true = .bill := rfl

/-- 未签发提单时适用本章有关规定。 -/
theorem chapter_governs_relations_when_no_bill :
    relationSource false = .chapter := rfl

/-- 第七十九条第二款：收货人、提单持有人不承担装货港发生的滞期费、亏舱费和
其他与装货有关的费用，但提单明确载明由其承担的除外。 -/
@[legal_model]
def loadingChargeOwedByConsignee (statedInBill : Bool) : Bool :=
  statedInBill

/-- 提单未载明时收货人不承担装货港费用。 -/
theorem consignee_loading_charge_not_owed_without_bill_statement :
    loadingChargeOwedByConsignee false = false := rfl

/-- 提单明确载明时收货人承担装货港费用。 -/
theorem consignee_loading_charge_owed_when_stated :
    loadingChargeOwedByConsignee true = true := rfl

/-- 第八十条：记名提单、指示提单、不记名提单三种转让方式。 -/
@[legal_auxiliary "第八十条提单种类的枚举载体，本身不作出法律判断"]
inductive BillKind where
  | straight
  | order
  | bearer
  deriving DecidableEq, Repr

/-- 第八十条提单转让方式的枚举：不得转让、背书转让、无需背书即可转让。 -/
@[legal_auxiliary "第八十条提单转让方式的枚举载体，本身不作出法律判断"]
inductive TransferMode where
  | none
  | endorsement
  | delivery
  deriving DecidableEq, Repr

/-- 第八十条：各类提单的转让方式。 -/
@[legal_model]
def transferMode (k : BillKind) : TransferMode :=
  match k with
  | .straight => .none
  | .order => .endorsement
  | .bearer => .delivery

/-- 记名提单不得转让。 -/
theorem straight_bill_not_transferable :
    transferMode .straight = .none := rfl

/-- 指示提单经背书转让。 -/
theorem order_bill_transfer_by_endorsement :
    transferMode .order = .endorsement := rfl

/-- 不记名提单无需背书即可转让。 -/
theorem bearer_bill_transfer_without_endorsement :
    transferMode .bearer = .delivery := by decide

/-- 第八十条：可以转让的提单种类。 -/
@[legal_model]
def billTransferable (k : BillKind) : Bool :=
  decide (transferMode k ≠ .none)

/-- 记名提单不可转让。 -/
theorem straight_bill_is_nontransferable :
    billTransferable .straight = false := by decide

/-- 指示提单可以转让。 -/
theorem order_bill_is_transferable :
    billTransferable .order = true := by decide

/-- 不记名提单可以转让。 -/
theorem bearer_bill_is_transferable :
    billTransferable .bearer = true := by decide

/-- 第八十一条：提单以外用以证明收到待运货物的单证不得转让。 -/
@[legal_model]
def otherTransportDocumentTransferable : Bool := false

/-- 提单以外的单证不具有可转让性。 -/
theorem other_transport_document_not_transferable :
    otherTransportDocumentTransferable = false := rfl

/-- 第八十一条：提单以外的单证是订立合同和接收货物的初步证据。 -/
@[legal_model]
def otherDocumentPrimaFacie (issued : Bool) : Bool :=
  issued

/-- 签发此类单证时具有初步证据效力。 -/
theorem other_document_is_prima_facie_when_issued :
    otherDocumentPrimaFacie true = true := rfl

/-- 未签发时无此单证效力。 -/
theorem other_document_has_no_effect_without_issuance :
    otherDocumentPrimaFacie false = false := rfl

/-! ## 二、电子运输记录（第八十二至八十六条） -/

/-- 第八十二条：符合法律、行政法规规定条件的电子运输记录与运输单证具有同等效力；
不得仅因采取电子形式而否定其法律效力。 -/
@[legal_model]
def electronicRecordValid (conditionsMet _isElectronic : Bool) : Bool :=
  conditionsMet

/-- 电子形式本身不影响效力，效力只取决于法定条件是否具备。 -/
theorem electronic_form_alone_does_not_negate_validity (c : Bool) :
    electronicRecordValid c true = electronicRecordValid c false := rfl

/-- 第八十三条：承运人和托运人协商一致，可以签发、使用电子运输记录。 -/
@[legal_model]
def eRecordUseAllowed (carrierConsent shipperConsent : Bool) : Bool :=
  carrierConsent && shipperConsent

/-- 双方协商一致才可签发、使用电子运输记录。 -/
theorem e_record_use_requires_consensus (a b : Bool) :
    eRecordUseAllowed a b = true ↔ a = true ∧ b = true := by
  simp [eRecordUseAllowed]

/-- 任一方未同意时不得使用电子运输记录。 -/
theorem e_record_use_denied_without_both_consents :
    eRecordUseAllowed true false = false ∧ eRecordUseAllowed false true = false := by decide

/-- 第八十四条电子运输记录应具备的四项要求。 -/
@[legal_auxiliary "第八十四条电子运输记录四项要求的枚举载体，本身不作出法律判断"]
inductive ERecordRequirement where
  | containsItem74Info
  | completeAccurate
  | signerIdentifiable
  | holderIdentifiable
  deriving DecidableEq, Repr

/-- 第八十四条列举的电子运输记录四项要求。 -/
@[legal_model]
def eRecordRequirements : List ERecordRequirement :=
  [.containsItem74Info, .completeAccurate, .signerIdentifiable, .holderIdentifiable]

/-- 第八十四条的要求恰为四项。 -/
theorem e_record_has_four_requirements : eRecordRequirements.length = 4 := rfl

/-- 第八十四条四项要求须同时具备。 -/
@[legal_model]
def eRecordMeetsRequirements (containsInfo complete signer holder : Bool) : Bool :=
  containsInfo && complete && signer && holder

/-- 四项要求是合取关系。 -/
theorem e_record_requirements_are_conjunctive (a b c d : Bool) :
    eRecordMeetsRequirements a b c d = (a && b && c && d) := rfl

/-- 第八十五条：可转让电子运输记录还应包括可转让性信息和转让程序，并确保
记录的单一性、完整性以及持有人对记录的排他性控制。 -/
@[legal_model]
def negotiableExtraRequirements
    (transferability transferProcedure reliableControl : Bool) : Bool :=
  transferability && transferProcedure && reliableControl

/-- 可转让电子运输记录缺少可转让性信息、转让程序或者可靠控制之一即不符合要求。 -/
theorem negotiable_record_needs_three_extras :
    negotiableExtraRequirements true true false = false := by decide

/-- 三项都具备时符合第八十五条要求。 -/
theorem negotiable_record_with_three_extras_ok :
    negotiableExtraRequirements true true true = true := rfl

/-- 第八十六条：经承运人和托运人、运输单证持有人协商一致，电子运输记录与
运输单证可以互相转换；转换应注明说明信息并保证内容一致。 -/
@[legal_model]
def conversionAllowed
    (carrierConsent shipperConsent holderConsent annotated consistent : Bool) : Bool :=
  carrierConsent && shipperConsent && holderConsent && annotated && consistent

/-- 缺少任一方同意或者未注明转换信息时不得转换。 -/
theorem conversion_requires_consensus_annotation_and_consistency :
    conversionAllowed true true false true true = false ∧
      conversionAllowed true true true false true = false ∧
      conversionAllowed true true true true false = false := by decide

/-- 第八十六条：单证形式的转换不改变当事人的权利义务。 -/
@[legal_model]
def conversionPreservesRights (consistent : Bool) : Bool :=
  consistent

/-- 转换前后记载内容一致即不改变权利义务。 -/
theorem conversion_preserves_rights :
    conversionPreservesRights true = true := rfl

/-- 第八十六条：转换完成后，原运输单证或者电子运输记录随即失效。 -/
@[legal_model]
def originalInvalidAfterConversion (converted : Bool) : Bool :=
  converted

/-- 完成转换后原单证或者原记录失效。 -/
theorem conversion_invalidates_original :
    originalInvalidAfterConversion true = true := rfl

/-! ## 三、货物交付（第八十七至九十五条） -/

/-- 第八十七条承运人交付货物的五种情形。 -/
@[legal_auxiliary "第八十七条承运人交付货物五种情形的枚举载体，本身不作出法律判断"]
inductive DeliveryChannel where
  | namedConsignee
  | orderEndorsee
  | billHolder
  | eRecordHolder
  | identityProof
  deriving DecidableEq, Repr

/-- 第八十七条列举的五种交付情形。 -/
@[legal_model]
def deliveryChannels : List DeliveryChannel :=
  [.namedConsignee, .orderEndorsee, .billHolder, .eRecordHolder, .identityProof]

/-- 第八十七条的交付情形恰为五项。 -/
theorem delivery_channels_are_five : deliveryChannels.length = 5 := rfl

/-- 第八十七条按提单种类确定凭单交付的对象；指示提单经空白背书后归入
「凭提单向提单持有人交付」。 -/
@[legal_model]
def deliveryChannelFor (k : BillKind) (blankEndorsed : Bool) : DeliveryChannel :=
  match k with
  | .straight => .namedConsignee
  | .order => if blankEndorsed then .billHolder else .orderEndorsee
  | .bearer => .billHolder

/-- 记名提单向记名收货人交付。 -/
theorem straight_bill_delivered_to_named_consignee :
    deliveryChannelFor .straight false = .namedConsignee := rfl

/-- 指示提单向被背书的受让人交付。 -/
theorem order_bill_delivered_to_endorsee :
    deliveryChannelFor .order false = .orderEndorsee := rfl

/-- 指示提单经空白背书的，向提单持有人交付。 -/
theorem blank_endorsed_order_bill_delivered_to_holder :
    deliveryChannelFor .order true = .billHolder := rfl

/-- 不记名提单向提单持有人交付。 -/
theorem bearer_bill_delivered_to_holder :
    deliveryChannelFor .bearer false = .billHolder := rfl

/-- 第八十八条第二款：非显而易见灭失、损坏的书面通知期间。以交付次日起算，
「次日起连续 span 日内」即交付日之后第 1 日至第 span 日，含第 span 日。 -/
@[legal_model]
def inNoticeWindow (delivery span day : Nat) : Bool :=
  decide (delivery < day ∧ day ≤ delivery + span)

/-- 把「次日起连续 span 日内」接到 `MaritimeCore.periodElapsed`：以交付日的次日
为起算点、span 为期间长度，`periodElapsed (delivery+1) span day` 为真即届满。 -/
@[legal_model]
def noticeWindowElapsed (delivery span day : Nat) : Bool :=
  periodElapsed (delivery + 1) span day

/-- 通知窗口内的时点恰为交付日之后、且 `periodElapsed` 尚未届满的时点。 -/
theorem notice_in_window_iff (delivery span day : Nat) :
    inNoticeWindow delivery span day = true ↔
      delivery < day ∧ noticeWindowElapsed delivery span day = false := by
  simp [inNoticeWindow, noticeWindowElapsed, periodElapsed]
  omega

/-- 第八十八条第二款：非集装箱货物七日，集装箱货物十五日。 -/
@[legal_model]
def noticeSpan (container : Bool) : Nat :=
  if container then 15 else 7

/-- 非集装箱货物的通知期间为七日。 -/
theorem noncontainer_notice_span_is_seven :
    noticeSpan false = 7 := rfl

/-- 集装箱货物的通知期间为十五日。 -/
theorem container_notice_span_is_fifteen :
    noticeSpan true = 15 := rfl

/-- 第八十八条第二款：收货人在相应通知期间内提交书面通知。 -/
@[legal_model]
def noticeInTime (container : Bool) (delivery day : Nat) : Bool :=
  inNoticeWindow delivery (noticeSpan container) day

/-- 集装箱的十五日窗口覆盖非集装箱的七日窗口。 -/
theorem container_notice_window_covers_noncontainer (delivery day : Nat)
    (h : noticeInTime false delivery day = true) :
    noticeInTime true delivery day = true := by
  simp [noticeInTime, noticeSpan, inNoticeWindow] at h ⊢
  omega

/-- 交付日的次日是通知期间第一日。 -/
theorem notice_first_day_is_after_delivery :
    noticeInTime false 0 1 = true := by decide

/-- 交付后第七日是通知期间的最后一整日。 -/
theorem notice_seventh_day_is_in_time :
    noticeInTime false 0 7 = true := by decide

/-- 交付后第八日已超出七日期间。 -/
theorem notice_eighth_day_is_late :
    noticeInTime false 0 8 = false := by decide

/-- 集装箱货物的第十五日仍在期间内。 -/
theorem container_notice_fifteenth_day_in_time :
    noticeInTime true 0 15 = true := by decide

/-- 集装箱货物的第十六日已超期。 -/
theorem container_notice_sixteenth_day_is_late :
    noticeInTime true 0 16 = false := by decide

/-- 交付当日本身不在「次日起」的通知期间内。 -/
theorem delivery_day_itself_is_not_in_notice_window :
    noticeInTime false 0 0 = false := by decide

/-- 第八十八条第一款：未提交书面通知时，此项交付视为承运人已按运输单证记载
交付且货物状况良好的初步证据。 -/
@[legal_model]
def deliveryPrimaFacie (writtenNotice : Bool) : Bool :=
  !writtenNotice

/-- 未通知时产生交付与货物状况良好的初步证据。 -/
theorem no_written_notice_makes_delivery_prima_facie :
    deliveryPrimaFacie false = true := rfl

/-- 已通知时不发生上述拟制。 -/
theorem written_notice_removes_delivery_prima_facie :
    deliveryPrimaFacie true = false := rfl

/-- 第八十八条第三款：交付时已联合检查或者检验的，无需就所查明的情况提交通知。 -/
@[legal_model]
def writtenNoticeRequired (jointInspection : Bool) : Bool :=
  !jointInspection

/-- 联合检查或者检验免除书面通知。 -/
theorem joint_inspection_excuses_written_notice :
    writtenNoticeRequired true = false := rfl

/-- 第八十九条：自交付的次日起连续六十日内提交迟延交付经济损失的书面通知。 -/
@[legal_model]
def delayLossNoticeInTime (delivery day : Nat) : Bool :=
  inNoticeWindow delivery 60 day

/-- 迟延交付经济损失的通知期间为六十日。 -/
theorem delay_notice_sixtieth_day_is_in_time :
    delayLossNoticeInTime 0 60 = true := by decide

/-- 交付后第六十一日提交迟延经济损失通知已超期。 -/
theorem delay_notice_sixtyfirst_day_is_late :
    delayLossNoticeInTime 0 61 = false := by decide

/-- 第八十九条：承运人未在六十日内收到书面通知的，不承担迟延交付赔偿责任。 -/
@[legal_model]
def delayLiability (noticedInSixtyDays : Bool) : Bool :=
  noticedInSixtyDays

/-- 未在六十日内通知的，承运人不承担迟延交付赔偿责任。 -/
theorem carrier_not_liable_for_delay_without_notice :
    delayLiability false = false := rfl

/-- 在六十日内通知时，方进入赔偿责任判断。 -/
theorem delay_liability_only_with_timely_notice :
    delayLiability true = true := rfl

/-- 第九十条：要求检验的一方应当支付检验费用，但有权向责任方追偿。 -/
@[legal_auxiliary "第九十条检验费用负担主体的枚举载体，本身不作出法律判断"]
inductive Party where
  | carrier
  | consignee
  | shipper
  deriving DecidableEq, Repr

/-- 第九十条：检验费用由要求检验的一方支付。 -/
@[legal_model]
def inspectionCostBearer (requester : Party) : Party :=
  requester

/-- 谁要求检验，谁先支付检验费用。 -/
theorem inspection_fee_paid_by_requester (p : Party) :
    inspectionCostBearer p = p := rfl

/-- 第九十条：要求检验的一方有权向造成货物损失的责任方追偿。 -/
@[legal_model]
def inspectionRecourse (responsiblePartyLiable : Bool) : Bool :=
  responsiblePartyLiable

/-- 存在应负责的责任方时可以追偿检验费用。 -/
theorem inspection_cost_recoverable_from_responsible_party :
    inspectionRecourse true = true := rfl

/-- 没有应负责的责任方时无追偿。 -/
theorem inspection_cost_not_recoverable_without_responsible_party :
    inspectionRecourse false = false := rfl

/-- 第九十一条：承运人和收货人对检验应当相互提供合理的便利条件。 -/
@[legal_model]
def facilitationDuty (bothSides : Bool) : Bool :=
  bothSides

/-- 检验便利义务是承运人与收货人双方义务。 -/
theorem both_sides_must_facilitate_inspection :
    facilitationDuty true = true := rfl

/-- 第九十二条：向实际承运人提交的书面通知与向承运人提交的具有同等效力。 -/
@[legal_model]
def noticeEffective (toCarrier toActualCarrier : Bool) : Bool :=
  toCarrier || toActualCarrier

/-- 向承运人或者实际承运人任一方通知具有同等效力。 -/
theorem notice_to_actual_carrier_equals_notice_to_carrier :
    noticeEffective false true = noticeEffective true false := rfl

/-- 向承运人通知与向实际承运人通知均有效。 -/
theorem either_carrier_notice_is_effective :
    noticeEffective true false = true ∧ noticeEffective false true = true := by decide

/-- 第九十三条：无人提取货物时由托运人承担卸货费用和风险；收货人已行使合同
权利但迟延、拒绝提取时由收货人承担。 -/
@[legal_model]
def unclaimedCostBearer (consigneeExercisedRight : Bool) : Party :=
  if consigneeExercisedRight then .consignee else .shipper

/-- 卸货港无人提取的，费用和风险由托运人承担。 -/
theorem unclaimed_goods_costs_on_shipper :
    unclaimedCostBearer false = .shipper := rfl

/-- 收货人已行使权利但迟延、拒绝提取的，费用和风险由收货人承担。 -/
theorem consignee_delay_or_refusal_costs_on_consignee :
    unclaimedCostBearer true = .consignee := rfl

/-- 第九十三条：船长将货物卸在仓库或者其他适当场所的，应当及时通知托运人。 -/
@[legal_model]
def timelyUnloadingNotice (unloaded : Bool) : Bool :=
  unloaded

/-- 卸货时负及时通知义务。 -/
theorem discharge_at_warehouse_requires_timely_notice :
    timelyUnloadingNotice true = true := rfl

/-- 第九十四条：应当向承运人支付的费用未付清又没有提供适当担保的，承运人
可以留置相应的货物。 -/
@[legal_model]
def lienAllowed (unpaid adequateSecurity : Bool) : Bool :=
  unpaid && !adequateSecurity

/-- 留置的条件：费用未付清且未提供适当担保。 -/
theorem lien_requires_unpaid_charges_and_no_security :
    lienAllowed true false = true ∧
      lienAllowed true true = false ∧ lienAllowed false false = false := by decide

/-- 第九十四条第二款：运输单证载明运费预付或者类似声明的，承运人不得以运费
未支付为由留置货物，但收货人为托运人的除外。 -/
@[legal_model]
def freightLienAllowed
    (unpaid adequateSecurity freightPrepaid consigneeIsShipper : Bool) : Bool :=
  unpaid && !adequateSecurity && (!freightPrepaid || consigneeIsShipper)

/-- 付款担保不存在、运费未付且单证载明预付时，不得就运费留置；
收货人就是托运人时例外。 -/
theorem prepaid_freight_blocks_lien_when_consignee_not_shipper :
    freightLienAllowed true false true false = false := by decide

/-- 提单载明运费预付但收货人为托运人时，仍可以就运费留置。 -/
theorem prepaid_freight_lien_exception_when_consignee_is_shipper :
    freightLienAllowed true false true true = true := by decide

/-- 运费预付声明不排除就其他应付费用留置货物。 -/
theorem prepaid_freight_does_not_block_other_charge_lien :
    lienAllowed true false = true := by decide

/-- 第九十五条：留置货物自船舶抵达卸货港的次日起满六十日无人提取，可以申请
法院拍卖；易腐烂变质或者保管费用加应付费用可能超过货物价值的，可以申请提前拍卖。 -/
@[legal_model]
def lienAuctionEligible (arrival day : Nat) (perishable costsExceed : Bool) : Bool :=
  periodElapsed arrival 60 day || perishable || costsExceed

/-- 抵达后满六十日（抵达日次日起算第六十日）可申请拍卖。 -/
theorem auction_after_sixty_days_from_arrival :
    lienAuctionEligible 0 60 false false = true := by decide

/-- 抵达后未满六十日且无提前拍卖事由的，不得申请拍卖。 -/
theorem no_auction_before_sixty_days :
    lienAuctionEligible 0 59 false false = false := by decide

/-- 货物易腐烂变质时，可以申请提前拍卖。 -/
theorem perishable_goods_allow_early_auction :
    lienAuctionEligible 0 1 true false = true := by decide

/-- 保管费用加应付费用可能超过货物价值时，可以申请提前拍卖。 -/
theorem overflowing_costs_allow_early_auction :
    lienAuctionEligible 0 1 false true = true := by decide

/-- 第九十五条第二款：拍卖所得先清偿保管、拍卖费用和相关应付费用，清偿额
为应收总额与拍卖所得中的较小者。 -/
@[legal_model]
def proceedsToCreditors (proceeds claims : Nat) : Nat :=
  min proceeds claims

/-- 第九十五条第二款：清偿后剩余的金额，退还托运人。 -/
@[legal_model]
def proceedsToShipper (proceeds claims : Nat) : Nat :=
  proceeds - min proceeds claims

/-- 第九十五条第二款：拍卖所得不足的金额，承运人有权向托运人追偿。 -/
@[legal_model]
def shortfallFromShipper (proceeds claims : Nat) : Nat :=
  claims - min proceeds claims

/-- 清偿额与退还托运人的剩余额之和等于拍卖所得，分配守恒。 -/
theorem proceeds_split_conserves_auction_total (p c : Nat) :
    proceedsToCreditors p c + proceedsToShipper p c = p := by
  unfold proceedsToCreditors proceedsToShipper
  rw [Nat.add_comm]
  exact Nat.sub_add_cancel (Nat.min_le_left p c)

/-- 拍卖所得不足以清偿时，托运人无剩余可退。 -/
theorem shipper_receives_nothing_when_proceeds_insufficient (p c : Nat) (h : p ≤ c) :
    proceedsToShipper p c = 0 := by
  unfold proceedsToShipper
  rw [Nat.min_eq_left h]
  exact Nat.sub_self p

/-- 拍卖所得足以清偿时，剩余部分等于所得减去应收总额，退还托运人。 -/
theorem shipper_receives_residual_after_creditors (p c : Nat) (h : c ≤ p) :
    proceedsToShipper p c = p - c := by
  unfold proceedsToShipper
  rw [Nat.min_eq_right h]

/-- 所得不足时，不足额恰为应收总额减去拍卖所得，承运人向托运人追偿。 -/
theorem carrier_shortfall_equal_claims_minus_proceeds (p c : Nat) (h : p ≤ c) :
    shortfallFromShipper p c = c - p := by
  unfold shortfallFromShipper
  rw [Nat.min_eq_left h]

/-- 第九十五条第二款：无法退还、自拍卖之日起满一年又无人领取的剩余价款归国家所有。
模型以十二个月近似一年。 -/
@[legal_model]
def unclaimedSurplusToState (months : Nat) : Bool :=
  decide (12 ≤ months)

/-- 满一年又无人领取的剩余价款归国家所有。 -/
theorem unclaimed_surplus_escheats_after_one_year :
    unclaimedSurplusToState 12 = true := by decide

/-- 未满一年时不归国家所有。 -/
theorem unclaimed_surplus_not_escheated_before_one_year :
    unclaimedSurplusToState 11 = false := by decide

/-! ## 四、合同的变更和解除（第九十六至九十九条） -/

/-- 第九十六条：托运人可以在承运人责任期间内请求的四类变更。 -/
@[legal_auxiliary "第九十六条托运人合同变更请求类型的枚举载体，本身不作出法律判断"]
inductive ShipperInstruction where
  | suspendTransport
  | returnGoods
  | changeDischargePort
  | changeConsignee
  deriving DecidableEq, Repr

/-- 第九十六条第一款列举的四类变更请求。 -/
@[legal_model]
def shipperInstructions : List ShipperInstruction :=
  [.suspendTransport, .returnGoods, .changeDischargePort, .changeConsignee]

/-- 第九十六条给予托运人四类变更运输请求。 -/
theorem shipper_has_four_instruction_rights :
    shipperInstructions.length = 4 := rfl

/-- 第九十六条第一款：托运人行使变更权在责任期间内，以书面通知托运并赔偿
承运人因此遭受的损失为条件。 -/
@[legal_model]
def instructionAllowed (withinLiabilityPeriod writtenLossCompensated : Bool) : Bool :=
  withinLiabilityPeriod && writtenLossCompensated

/-- 变更请求须在责任期间内且须赔偿承运人损失。 -/
theorem instruction_right_requires_period_and_compensation :
    instructionAllowed true false = false ∧ instructionAllowed false true = false ∧
      instructionAllowed true true = true := by decide

/-- 第九十六条第二款承运人可以拒绝的三类事由。 -/
@[legal_auxiliary "第九十六条承运人拒绝事由的枚举载体，本身不作出法律判断"]
inductive RefusalGround where
  | objectiveImpossibleOrAffectsOperation
  | anticipatedLossWithoutSecurity
  | documentsNotPresented
  deriving DecidableEq, Repr

/-- 第九十六条第二款列举的三项拒绝事由。 -/
@[legal_model]
def carrierRefusalGrounds : List RefusalGround :=
  [.objectiveImpossibleOrAffectsOperation, .anticipatedLossWithoutSecurity,
   .documentsNotPresented]

/-- 承运人拒绝事由恰为三项。 -/
theorem carrier_has_three_refusal_grounds :
    carrierRefusalGrounds.length = 3 := rfl

/-- 第九十六条第二款：客观条件不能满足或影响正常营运，或者预计产生额外费用、
遭受经济损失而托运人未提供相应担保，或者托运人未按要求出示已签发运输单证的，
承运人可以拒绝。 -/
@[legal_model]
def carrierMayRefuse
    (objectiveImpossible affectsOperation anticipatedLoss securityNotProvided noDocuments : Bool) :
    Bool :=
  objectiveImpossible || affectsOperation ||
    (anticipatedLoss && securityNotProvided) || noDocuments

/-- 仅仅是预计发生额外费用而托运人已提供担保的，不构成拒绝事由。 -/
theorem anticipated_loss_without_missing_security_is_not_refusal :
    carrierMayRefuse false false true false false = false := by decide

/-- 预计损失且托运人未提供担保的，可以拒绝。 -/
theorem anticipated_loss_with_missing_security_permits_refusal :
    carrierMayRefuse false false true true false = true := by decide

/-- 托运人未按要求出示已签发运输单证的，可以拒绝。 -/
theorem missing_transport_document_permits_refusal :
    carrierMayRefuse false false false false true = true := by decide

/-- 第九十六条第二款：承运人拒绝托运人的要求，应当立即通知托运人。 -/
@[legal_model]
def refusalNoticeRequired (refused : Bool) : Bool :=
  refused

/-- 拒绝时负立即通知义务。 -/
theorem refusal_must_be_notified_immediately :
    refusalNoticeRequired true = true := rfl

/-- 第九十七条：船舶在装货港开航前，托运人可以解除合同；除合同另有约定外，
应支付约定运费的一半；已装船的并负担装货、卸货及其他有关费用。 -/
@[legal_model]
def shipperRescissionCharge (freight handlingCost : Nat) (loaded : Bool) : Nat :=
  freight / 2 + (if loaded then handlingCost else 0)

/-- 未装船时解除，托运人支付约定运费的一半。 -/
theorem shipper_rescission_charge_half_freight (f h : Nat) :
    shipperRescissionCharge f h false = f / 2 := by
  simp [shipperRescissionCharge]

/-- 已装船时解除，除运费一半外还负担装卸等费用。 -/
theorem loaded_rescission_adds_handling_cost (f h : Nat) :
    shipperRescissionCharge f h true = f / 2 + h := rfl

/-- 第九十七条「运费的一半」的整数表示按整数除法取整。 -/
@[legal_model]
def shipperHalfFreight (freight : Nat) : Nat :=
  freight / 2

/-- 偶数单位运费的半数精确无余。 -/
theorem half_freight_double_conserves_even_amount :
    shipperHalfFreight 100 * 2 = 100 := by decide

/-- 运费为奇数分单位时，条文未规定半步的舍入；整数模型下 101 的一半为 50，
倍数 100 与 101 之间留下 1 个单位的缺口。这是解释空白而非立法缺陷。 -/
theorem odd_freight_half_leaves_one_unit_unspecified :
    shipperHalfFreight 101 * 2 + 1 = 101 := by decide

/-- 第九十七条「合同另有约定」优先：有约定时按约定金额。 -/
@[legal_model]
def rescissionCharge
    (agreed : Bool) (agreedCharge freight handlingCost : Nat) (loaded : Bool) : Nat :=
  if agreed then agreedCharge else shipperRescissionCharge freight handlingCost loaded

/-- 有约定时约定金额优先于法定默认。 -/
theorem agreed_charge_overrides_statutory_default (c f h : Nat) (l : Bool) :
    rescissionCharge true c f h l = c := rfl

/-- 无约定时回到第九十七条的法定默认。 -/
theorem no_agreement_uses_half_freight_plus_handling (f h : Nat) (l : Bool) :
    rescissionCharge false 0 f h l = shipperRescissionCharge f h l := rfl

/-- 第九十七条：在装货港开航前托运人可以解除合同。 -/
@[legal_model]
def preDepartureRescissionRight (beforeDepartureAtLoadingPort : Bool) : Bool :=
  beforeDepartureAtLoadingPort

/-- 开航前托运人的解除权成立。 -/
theorem shipper_may_rescind_before_departure :
    preDepartureRescissionRight true = true := rfl

/-- 第九十八条：船舶在装货港开航前，因不可抗力或者其他不能归责于承运人和
托运人的原因致使合同不能履行的，双方均可以解除合同，并互相不承担赔偿责任。 -/
@[legal_model]
def mutualRescissionRight (noFaultImpossibilityBeforeDeparture : Bool) : Bool :=
  noFaultImpossibilityBeforeDeparture

/-- 不可归责事由致合同不能履行时，双方均可解除。 -/
theorem both_parties_may_rescind_on_no_fault_impossibility :
    mutualRescissionRight true = true := rfl

/-- 第九十八条：运费已经支付的，除合同另有约定外应当退还托运人。 -/
@[legal_model]
def freightRefunded (freightPaid : Nat) (refundOwed : Bool) : Nat :=
  if refundOwed then freightPaid else 0

/-- 已付运费在第九十八条情形下全额退还。 -/
theorem paid_freight_refunded_on_no_fault_rescission :
    freightRefunded 100 true = 100 := rfl

/-- 未付运费时无可退金额。 -/
theorem unpaid_freight_has_nothing_to_refund :
    freightRefunded 0 true = 0 := rfl

/-- 第九十八条：双方互相不承担赔偿责任。 -/
@[legal_model]
def mutualRescissionNoCompensation : Bool := true

/-- 不可归责事由下双方互不承担赔偿责任。 -/
theorem no_mutual_damages_liability_on_no_fault_rescission :
    mutualRescissionNoCompensation = true := rfl

/-- 第九十八条：已经签发运输单证的，托运人应当将运输单证退还承运人。 -/
@[legal_model]
def documentReturnDuty (issued : Bool) : Bool :=
  issued

/-- 已签发运输单证的，解除时应退还承运人。 -/
theorem issued_transport_documents_returned_on_rescission :
    documentReturnDuty true = true := rfl

/-- 第九十九条：因不可抗力等不可归责事由致船舶不能在约定目的港卸货的，
除合同另有约定外，船长有权将货物在目的港邻近的安全港口或者地点卸载，
视为已经履行合同。 -/
@[legal_model]
def dischargeFulfilsContract
    (atAgreedPort alternativeSafePortNoFault : Bool) : Bool :=
  atAgreedPort || alternativeSafePortNoFault

/-- 在约定目的港卸货即为履行合同。 -/
theorem discharge_at_agreed_port_fulfils_contract :
    dischargeFulfilsContract true false = true := rfl

/-- 不可归责事由下在目的港邻近安全港口卸载，视为已经履行合同。 -/
theorem nearby_safe_port_discharge_deemed_performance :
    dischargeFulfilsContract false true = true := rfl

/-- 既非约定目的港又无不可归责替代卸货事由的，不视为履行的拟制。 -/
theorem other_discharge_location_does_not_fulfil_contract :
    dischargeFulfilsContract false false = false := rfl

/-! ## 五、多式联运合同的特别规定（第一百至一百零四条） -/

/-- 第一百条：多式联运合同以包括海上运输方式在内的两种以上不同运输方式运送货物，
并收取全程运费。 -/
@[legal_model]
def multimodalContract (includesSea anotherMode : Bool) : Bool :=
  includesSea && anotherMode

/-- 多式联运须同时具备海上运输方式与另一种不同运输方式。 -/
theorem multimodal_contract_requires_sea_and_another_mode (s a : Bool) :
    multimodalContract s a = true ↔ s = true ∧ a = true := by
  simp [multimodalContract]

/-- 海路加公路运输构成多式联运。 -/
theorem sea_plus_road_is_multimodal :
    multimodalContract true true = true := rfl

/-- 只有陆路运输方式而不含海上运输的，不构成海商法上的多式联运合同。 -/
theorem land_only_is_not_multimodal :
    multimodalContract false true = false := rfl

/-- 只有海上运输一种方式的，不构成多式联运。 -/
theorem sea_alone_is_not_multimodal :
    multimodalContract true false = false := rfl

/-- 第一百条第二款：多式联运经营人是本人或者委托他人以本人名义与托运人订立
多式联运合同的人。 -/
@[legal_model]
def multimodalOperator (contractsInOwnName : Bool) : Bool :=
  contractsInOwnName

/-- 经营人以本人名义与托运人订立合同。 -/
theorem operator_contracts_in_own_name :
    multimodalOperator true = true := rfl

/-- 第一百零一条：多式联运经营人对货物的责任期间，自接收货物时起至交付货物时止。 -/
@[legal_model]
def multimodalPeriod (received delivered day : Nat) : Bool :=
  decide (received ≤ day ∧ day ≤ delivered)

/-- 第一百零三条与第四十七条对照：多式联运责任期间覆盖非集装箱「装船至卸船」
的时段，只要接收不晚于装船、卸船不晚于交付。 -/
theorem multimodal_period_covers_noncontainer_window
    (received onBoard discharged delivered day : Nat)
    (h1 : received ≤ onBoard) (h2 : discharged ≤ delivered)
    (h : onBoard ≤ day ∧ day ≤ discharged) :
    multimodalPeriod received delivered day = true := by
  simp [multimodalPeriod]
  omega

/-- 第一百零一条与第四十七条第一款：多式联运责任期间与集装箱装运的责任期间
同取「接收至交付」两端点。 -/
theorem multimodal_period_equals_container_window
    (received onBoard delivered discharged day : Nat) :
    multimodalPeriod received delivered day =
      inLiabilityPeriod .container received onBoard delivered discharged day := by
  unfold multimodalPeriod inLiabilityPeriod liabilityPeriod
  rfl

/-- 第一百零二条：多式联运经营人负责履行或者组织履行合同，并对全程运输负责。 -/
@[legal_model]
def operatorWholeRouteLiability (_internalAgreement : Bool) : Bool :=
  true

/-- 经营人对全程运输的责任不因区段承运人之间的内部约定而改变。 -/
theorem internal_segment_agreement_does_not_alter_operator_liability (a : Bool) :
    operatorWholeRouteLiability a = true := rfl

/-- 第一百零二条第二款：经营人与各区段承运人可以另行约定相互之间的责任。 -/
@[legal_model]
def internalSegmentAllocation (agreement : Bool) : Bool :=
  agreement

/-- 内部约定只在参加多式联运的当事人之间产生效力，与经营人对外全程责任分层。 -/
theorem internal_allocation_is_distinct_from_external_liability (a : Bool) :
    internalSegmentAllocation a = a ∧ operatorWholeRouteLiability a = true := by
  simp [internalSegmentAllocation, operatorWholeRouteLiability]

/-- 多式联运的运输区段。 -/
@[legal_auxiliary "多式联运运输区段的枚举载体，本身不作出法律判断"]
inductive Segment where
  | sea
  | road
  | rail
  | air
  deriving DecidableEq, Repr

/-- 各区段所适用法律规定的赔偿限额与时效（第一百零三条）。数值属外部法律事实。 -/
@[legal_auxiliary "各区段适用法的限额与时效承载结构，具体数值属外部事实，本结构不作出法律判断"]
structure SegmentLaw where
  cap : Segment → Nat
  timeBar : Segment → Nat

/-- 第一百零三条与第一百零四条：区段确定时适用该区段法的责任限额，区段不能
确定时适用本章关于承运人赔偿限额的规定（复用 `MaritimeCargoCarriage.cargoLimit`
的双轨限额 `max (66667 × 件数) (200 × 毛重千克)`）。 -/
@[legal_model]
def operativeCap (law : SegmentLaw) (seg : Option Segment) (pieces grossKg : Nat) : Nat :=
  match seg with
  | some s => law.cap s
  | none => cargoLimit pieces grossKg

/-- 第一百零三条与第一百零四条：区段确定时适用该区段法的时效，区段不能确定时
适用本法关于时效的规定。 -/
@[legal_model]
def operativeTimeBar (law : SegmentLaw) (seg : Option Segment) (chapterBar : Nat) : Nat :=
  match seg with
  | some s => law.timeBar s
  | none => chapterBar

/-- 第一百零三条：区段与区段法确定后，经营人实际赔偿为损失额与适用限额的较小者。 -/
@[legal_model]
def multimodalRecovery
    (law : SegmentLaw) (seg : Option Segment) (pieces grossKg loss : Nat) : Nat :=
  min loss (operativeCap law seg pieces grossKg)

/-- 用于展示「同一货物、不同区段、不同限额」的示例区段法；数值为示例。 -/
@[legal_auxiliary "展示同一损失在不同区段限额下赔偿不同的示例区段法，数值为示例而非法律主张"]
def exampleLaw : SegmentLaw where
  cap := fun
    | .sea => 2
    | .road => 5
    | .rail => 3
    | .air => 4
  timeBar := fun
    | .sea => 1
    | .road => 2
    | .rail => 2
    | .air => 2

/-- 用于展示区段不能确定时本章限额可能低于、也可能高于区段法限额的示例区段法。 -/
@[legal_auxiliary "展示区段不能确定时本章限额与区段限额差异的示例区段法，数值为示例而非法律主张"]
def largeLaw : SegmentLaw where
  cap := fun _ => 100000
  timeBar := fun _ => 2

/-- 区段确定的，适用该区段法规定的责任限额。 -/
theorem known_segment_uses_segment_law_cap
    (law : SegmentLaw) (s : Segment) (pieces grossKg : Nat) :
    operativeCap law (some s) pieces grossKg = law.cap s := rfl

/-- 区段不能确定的，适用本章关于承运人赔偿限额的规定。 -/
theorem unknown_segment_uses_chapter_cap
    (law : SegmentLaw) (pieces grossKg : Nat) :
    operativeCap law none pieces grossKg = cargoLimit pieces grossKg := rfl

/-- 第一百零四条：区段不能确定时，本章的双轨限额正是
`max (66667 × 件数) (200 × 毛重千克)`（以百分之一计算单位计）。 -/
theorem unknown_segment_uses_chapter_dual_track_limit (pieces grossKg : Nat) :
    operativeCap exampleLaw none pieces grossKg =
      max (pieceTrack pieces) (weightTrack grossKg) := by
  simp [operativeCap, cargoLimit]

/-- 区段确定时，时效适用调整该区段运输方式的法律。 -/
theorem known_segment_uses_segment_law_time_bar
    (law : SegmentLaw) (s : Segment) (chapterBar : Nat) :
    operativeTimeBar law (some s) chapterBar = law.timeBar s := rfl

/-- 区段不能确定时，时效适用本法关于时效的规定。 -/
theorem unknown_segment_uses_chapter_time_bar
    (law : SegmentLaw) (chapterBar : Nat) :
    operativeTimeBar law none chapterBar = chapterBar := rfl

/-- 同一货物、同一损失额 4，海运区段法限额 2 时赔偿 2；公路区段法限额 5 时
赔偿 4：区段选择直接改变赔偿额。 -/
theorem same_loss_different_segment_recovery :
    multimodalRecovery exampleLaw (some .sea) 0 0 4 = 2 ∧
      multimodalRecovery exampleLaw (some .road) 0 0 4 = 4 := by decide

/-- 区段法限额低于损失额时，限额将赔偿封顶。 -/
theorem segment_cap_binds_when_below_loss
    (law : SegmentLaw) (s : Segment) (pieces grossKg loss : Nat)
    (h : law.cap s ≤ loss) :
    multimodalRecovery law (some s) pieces grossKg loss = law.cap s := by
  unfold multimodalRecovery operativeCap
  exact Nat.min_eq_right h

/-- 损失额不超过区段法限额时，按实际损失全额赔偿。 -/
theorem full_recovery_when_loss_within_segment_cap
    (law : SegmentLaw) (s : Segment) (pieces grossKg loss : Nat)
    (h : loss ≤ law.cap s) :
    multimodalRecovery law (some s) pieces grossKg loss = loss := by
  unfold multimodalRecovery operativeCap
  exact Nat.min_eq_left h

/-- 无论区段是否确定，赔偿额都不超过实际损失。 -/
theorem recovery_never_exceeds_loss
    (law : SegmentLaw) (seg : Option Segment) (pieces grossKg loss : Nat) :
    multimodalRecovery law seg pieces grossKg loss ≤ loss := by
  unfold multimodalRecovery
  exact Nat.min_le_left loss (operativeCap law seg pieces grossKg)

/-- 无论区段是否确定，赔偿额都不超过适用的责任限额。 -/
theorem recovery_never_exceeds_applicable_cap
    (law : SegmentLaw) (seg : Option Segment) (pieces grossKg loss : Nat) :
    multimodalRecovery law seg pieces grossKg loss ≤
      operativeCap law seg pieces grossKg := by
  unfold multimodalRecovery
  exact Nat.min_le_right loss (operativeCap law seg pieces grossKg)

/-- 第一百零四条：区段不能确定时，赔偿直接以本章限额为限，即
`min 损失额 (cargoLimit 件数 毛重)`。 -/
theorem unknown_segment_recovery_uses_chapter_limit
    (law : SegmentLaw) (pieces grossKg loss : Nat) :
    multimodalRecovery law none pieces grossKg loss =
      min loss (cargoLimit pieces grossKg) := rfl

/-- 区段不能确定时的本章限额可能低于大额区段法限额（示例：区段法限额 100000，
本章 1 件 1 千克的双轨限额 66667，损失 100000 时只能获赔 66667）。 -/
theorem unknown_segment_cap_may_fall_below_segment_cap :
    multimodalRecovery largeLaw none 1 1 100000 <
      multimodalRecovery largeLaw (some .sea) 1 1 100000 := by decide

/-- 区段不能确定时的本章限额也可能高于小额区段法限额（示例：区段法限额 2，
本章 1 件 1 千克的双轨限额 66667，损失 4 时获赔 4 而非 2）。 -/
theorem unknown_segment_cap_may_exceed_segment_cap :
    multimodalRecovery exampleLaw (some .sea) 1 1 4 <
      multimodalRecovery exampleLaw none 1 1 4 := by decide

/-- 第九十三条第二款与第九十五条第二款在收货人迟延、拒绝提货且拍卖所得不足
的情形下给出不同的最终承担对象：第九十三条指向收货人，第九十五条指向托运人。
条文未规定优先关系，构成解释空白。 -/
@[legal_model]
def shortfallRecoverableFromShipper : Bool := true

/-- 同一情形下两条文分别指向收货人与托运人。 -/
theorem consignee_refusal_shortfall_allocations_overlap :
    unclaimedCostBearer true = .consignee ∧ shortfallRecoverableFromShipper = true := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

@[legal_source] def statuteText73 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 73, "0"⟩
  quotation := "货物由承运人接收或者装船后，应托运人的要求，承运人应当签发提单。提单可以由承运人授权的人签发；由载货船舶的船长签发的，视为代表承运人签发。"

@[legal_source] def statuteText74 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 74, "1-2"⟩
  quotation := "提单内容包括下列各项：\n（一）货物的品名、标志、包数或者件数、重量或者体积，以及运输危险货物时对危险性质的说明；\n（二）承运人的名称和主营业地；\n（三）船舶名称；\n（四）托运人的名称；\n（五）收货人的名称或者关于收货人的指示说明；\n（六）装货港；\n（七）卸货港；\n（八）多式联运提单增列接收货物地点和交付货物地点；\n（九）提单的签发日期、地点和份数；\n（十）运费的支付；\n（十一）承运人或者其代表的签名。\n提单缺少前款规定的一项或者几项的，不影响提单的性质；但是，提单应当符合本法第四十四条第七项的规定。"

@[legal_source] def statuteText75 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 75, "0"⟩
  quotation := "货物装船前，承运人已经应托运人的要求签发收货待运提单或者其他单证的，货物装船完毕，托运人可以将收货待运提单或者其他单证退还承运人，换取已装船提单；承运人也可以在收货待运提单上加注承运船舶的船名和装船日期，加注后的收货待运提单视为已装船提单。"

@[legal_source] def statuteText76 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 76, "0"⟩
  quotation := "承运人或者代其签发提单的人知道或者有合理的根据怀疑提单记载的货物的品名、标志、包数或者件数、重量或者体积与实际接收的货物不符，在签发已装船提单的情况下怀疑与已装船的货物不符，或者没有适当的方法核对提单记载的，可以在提单上批注，说明不符之处、怀疑的根据或者说明无法核对。"

@[legal_source] def statuteText77 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 77, "0"⟩
  quotation := "承运人或者代其签发提单的人未在提单上批注货物表面状况的，视为货物的表面状况良好。"

@[legal_source] def statuteText78 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 78, "0"⟩
  quotation := "除依据本法第七十六条的规定作出批注外，承运人或者代其签发提单的人签发的提单，是承运人已经按照提单所载状况收到货物或者货物已经装船的初步证据；承运人向包括收货人在内的善意第三人提出的货物状况与提单记载不同的证据，不予承认。"

@[legal_source] def statuteText79 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 79, "1-2"⟩
  quotation := "承运人与收货人、提单持有人之间的权利义务关系，按照提单确定。未签发提单的，承运人与收货人之间的权利义务关系适用本章有关规定。\n收货人、提单持有人不承担在装货港发生的滞期费、亏舱费和其他与装货有关的费用，但是提单中明确载明上述费用由收货人、提单持有人承担的除外。"

@[legal_source] def statuteText80 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 80, "1-3"⟩
  quotation := "记名提单不得转让。\n指示提单经过记名背书或者空白背书转让。\n不记名提单无需背书即可转让。"

@[legal_source] def statuteText81 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 81, "1-2"⟩
  quotation := "承运人签发提单以外的单证用以证明收到待运货物的，此项单证即为订立海上货物运输合同和承运人接收该单证中所列货物的初步证据。\n承运人签发的此类单证不得转让。"

@[legal_source] def statuteText82 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 82, "1-3"⟩
  quotation := "电子运输记录，是指承运人根据海上货物运输合同，以电子通信方式发出，证明海上货物运输合同和货物已经由承运人接收或者装船的信息，包括可转让电子运输记录和不可转让电子运输记录。\n符合法律、行政法规规定条件的电子运输记录与运输单证具有同等效力。电子运输记录不得仅因采取电子形式而否定其法律效力。\n本法有关运输单证的规定适用于电子运输记录。"

@[legal_source] def statuteText83 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 83, "0"⟩
  quotation := "承运人和托运人协商一致，可以签发、使用电子运输记录。"

@[legal_source] def statuteText84 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 84, "0"⟩
  quotation := "电子运输记录应当符合下列要求：\n（一）记录信息包含本法第七十四条相关内容，并可供调取查用；\n（二）记录信息内容完整、准确；\n（三）签发人能够被识别；\n（四）持有人能够证明其身份。"

@[legal_source] def statuteText85 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 85, "1-3"⟩
  quotation := "可转让电子运输记录除符合本法第八十四条规定外，还应当包括可转让性信息和转让程序。\n可转让电子运输记录应当采取可靠的方法或者通过可靠的交易系统，确保记录的单一性和完整性，保障持有人对记录的排他性控制。\n可转让电子运输记录的转让和排他性控制、记录形式的转换方式、可靠方法或者交易系统的认定标准等，由国家网信部门会同国务院交通运输主管部门另行制定。"

@[legal_source] def statuteText86 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 86, "1-3"⟩
  quotation := "经承运人和托运人、运输单证持有人协商一致，电子运输记录与运输单证之间可以互相转换。\n电子运输记录与运输单证互相转换，应当注明转换的说明信息，保证记载内容转换前后一致。单证形式的转换不改变当事人的权利义务。\n电子运输记录与运输单证完成转换后，原运输单证或者电子运输记录随即失效。"

@[legal_source] def statuteText87 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 87, "0"⟩
  quotation := "承运人交付货物，按照下列规定执行：\n（一）签发记名提单的，凭提单向记名收货人交付；\n（二）签发指示提单的，凭提单向被背书的提单受让人交付；\n（三）签发不记名提单或者签发指示提单经空白背书的，凭提单向提单持有人交付；\n（四）签发可转让电子运输记录的，向电子运输记录的持有人交付；\n（五）其他情形，凭收货人的身份证明向收货人交付。"

@[legal_source] def statuteText88 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 88, "1-3"⟩
  quotation := "承运人向收货人交付货物时，收货人应当将货物灭失或者损坏的情况书面通知承运人；未通知的，此项交付视为承运人已经按照运输单证的记载交付以及货物状况良好的初步证据。\n货物灭失或者损坏的情况非显而易见的，收货人应当在非集装箱货物交付的次日起连续七日内或者集装箱货物交付的次日起连续十五日内，向承运人提交书面通知；未提交的，适用前款规定。\n货物交付时，收货人已经与承运人对货物进行联合检查或者检验的，无需就所查明的灭失或者损坏的情况提交书面通知。"

@[legal_source] def statuteText89 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 89, "0"⟩
  quotation := "承运人自向收货人交付货物的次日起连续六十日内，未收到收货人就货物因迟延交付造成经济损失而提交的书面通知的，不承担赔偿责任。"

@[legal_source] def statuteText90 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 90, "0"⟩
  quotation := "收货人在目的港提取货物前或者承运人在目的港交付货物前，可以要求检验机构对货物状况进行检验；要求检验的一方应当支付检验费用，但是有权向造成货物损失的责任方追偿。"

@[legal_source] def statuteText91 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 91, "0"⟩
  quotation := "承运人和收货人对本法第八十八条和第九十条规定的检验，应当相互提供合理的便利条件。"

@[legal_source] def statuteText92 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 92, "0"⟩
  quotation := "货物由实际承运人交付的，收货人依据本法第八十八条的规定向实际承运人提交的书面通知，与向承运人提交书面通知具有同等效力；向承运人提交的书面通知，与向实际承运人提交书面通知具有同等效力。"

@[legal_source] def statuteText93 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 93, "1-2"⟩
  quotation := "在卸货港无人提取货物的，船长可以将货物卸在仓库或者其他适当场所，由此产生的费用和风险由托运人承担，但是应当及时通知托运人。\n收货人已经行使海上货物运输合同权利但是迟延、拒绝提取货物的，船长可以按照前款规定处理货物，由此产生的费用和风险由收货人承担。"

@[legal_source] def statuteText94 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 94, "1-2"⟩
  quotation := "应当向承运人支付的运费、共同海损分摊、滞期费和承运人为货物垫付的必要费用以及应当向承运人支付的其他费用没有付清，又没有提供适当担保的，承运人可以留置相应的货物。\n运输单证载明运费预付或者类似性质声明的，承运人不得以运费未支付为由留置货物，但是收货人为托运人的除外。"

@[legal_source] def statuteText95 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 95, "1-2"⟩
  quotation := "承运人依据本法第九十四条规定留置的货物，自船舶抵达卸货港的次日起满六十日无人提取的，承运人可以申请法院拍卖；货物易腐烂变质或者货物的保管费用加上应当向承运人支付的费用可能超过货物价值的，承运人可以申请提前拍卖。\n拍卖所得价款，用于清偿保管、拍卖货物的费用和运费以及应当向承运人支付的其他有关费用；不足的金额，承运人有权向托运人追偿；剩余的金额，退还托运人；无法退还、自拍卖之日起满一年又无人领取的，归国家所有。"

@[legal_source] def statuteText96 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 96, "1-2"⟩
  quotation := "在承运人责任期间内，托运人可以书面通知承运人中止运输、返还货物、变更卸货港或者将货物交给其他收货人，但是应当赔偿承运人因此遭受的损失。\n有下列情形之一的，承运人可以拒绝托运人的要求，但是应当立即通知托运人：\n（一）承运人因客观条件无法满足托运人的要求，或者满足此种要求将影响承运人正常营运；\n（二）承运人预计满足托运人的要求将产生额外费用或者使承运人遭受经济损失，要求托运人提供相应担保，托运人未提供担保；\n（三）托运人未按照承运人的要求出示已签发的运输单证。"

@[legal_source] def statuteText97 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 97, "0"⟩
  quotation := "船舶在装货港开航前，托运人可以要求解除合同。但是，除合同另有约定外，托运人应当向承运人支付约定运费的一半；货物已经装船的，并应当负担装货、卸货和其他与此有关的费用。"

@[legal_source] def statuteText98 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 98, "0"⟩
  quotation := "船舶在装货港开航前，因不可抗力或者其他不能归责于承运人和托运人的原因致使合同不能履行的，双方均可以解除合同，并互相不承担赔偿责任。除合同另有约定外，运费已经支付的，承运人应当将运费退还给托运人；货物已经装船的，托运人应当承担装卸费用；已经签发运输单证的，托运人应当将运输单证退还承运人。"

@[legal_source] def statuteText99 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 99, "1-2"⟩
  quotation := "因不可抗力或者其他不能归责于承运人和托运人的原因致使船舶不能在合同约定的目的港卸货的，除合同另有约定外，船长有权将货物在目的港邻近的安全港口或者地点卸载，视为已经履行合同。\n船长决定将货物卸载的，应当及时通知托运人或者收货人，并考虑托运人或者收货人的利益。"

@[legal_source] def statuteText100 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 100, "1-2"⟩
  quotation := "本法所称多式联运合同，是指多式联运经营人以包括海上运输方式在内的两种以上的不同运输方式，负责将货物从接收地运至目的地交付收货人，并收取全程运费的合同。\n前款所称多式联运经营人，是指本人或者委托他人以本人名义与托运人订立多式联运合同的人。"

@[legal_source] def statuteText101 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 101, "0"⟩
  quotation := "多式联运经营人对多式联运货物的责任期间，自接收货物时起至交付货物时止。"

@[legal_source] def statuteText102 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 102, "1-2"⟩
  quotation := "多式联运经营人负责履行或者组织履行多式联运合同，并对全程运输负责。\n多式联运经营人与参加多式联运的各区段承运人，可以就多式联运合同的各区段运输，另以合同约定相互之间的责任。但是，此项合同不得影响多式联运经营人对全程运输所承担的责任。"

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 103, "0"⟩
  quotation := "货物的灭失、损坏或者迟延交付发生于多式联运的某一运输区段的，多式联运经营人的赔偿责任、责任限额和时效，依照调整该区段运输方式的有关法律确定。"

@[legal_source] def statuteText104 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 104, "0"⟩
  quotation := "货物的灭失、损坏或者迟延交付发生的运输区段不能确定的，多式联运经营人应当依照本章关于承运人赔偿责任、责任限额和本法关于时效的规定承担赔偿责任。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (annotatedStage, apparentConditionDeemedGood,
   billIssueDuty, billIsPrimaFacie, billItems, billNatureOk, billTransferable,
   carrierMayRefuse, carrierRefusalGrounds, contraryEvidenceAdmitted,
   conversionAllowed, conversionPreservesRights, delayLiability,
   delayLossNoticeInTime, deliveryChannelFor, deliveryChannels,
   deliveryPrimaFacie, dischargeFulfilsContract, documentReturnDuty,
   eRecordMeetsRequirements, eRecordRequirements, eRecordUseAllowed,
   electronicRecordValid, facilitationDuty, freightLienAllowed, freightRefunded,
   inNoticeWindow, inspectionCostBearer, inspectionRecourse,
   instructionAllowed, internalSegmentAllocation, lienAllowed,
   lienAuctionEligible, loadingChargeOwedByConsignee, multimodalContract,
   multimodalOperator, multimodalPeriod, multimodalRecovery,
   mutualRescissionNoCompensation, mutualRescissionRight,
   negotiableExtraRequirements, noticeEffective, noticeInTime,
   noticeSpan, noticeWindowElapsed, operatorWholeRouteLiability,
   operativeCap, operativeTimeBar, originalInvalidAfterConversion,
   otherDocumentPrimaFacie, otherTransportDocumentTransferable,
   preDepartureRescissionRight, proceedsToCreditors, proceedsToShipper,
   refusalNoticeRequired, requiredBillItemCount, relationSource,
   reservationGrounds, reservationPermitted, rescissionCharge,
   shipperHalfFreight, shipperInstructions, shipperRescissionCharge,
   shortfallFromShipper, shortfallRecoverableFromShipper, signerBindsCarrier,
   timelyUnloadingNotice, transferMode, unclaimedCostBearer,
   unclaimedSurplusToState, writtenNoticeRequired)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第四章第四节至第八节的运输单证（第七十三至八十一条）、电子运输记录（第八十二至八十六条）、货物交付（第八十七至九十五条）、合同变更解除（第九十六至九十九条）与多式联运（第一百至一百零四条）：提单记载缺项不影响性质、交付通知期间、解除代价以及区段限额的拼装"
      scopeNote := "覆盖第七十三至一百零四条；承运人责任期间、免责与双轨限额见 MaritimeCargoCarriage，船舶物权与优先权见 MaritimeShipSecurity。行为标准与事实认定属外部事实；多式联运各区段的限额与时效由外部结构 SegmentLaw 提供"
      supporting :=
        [⟨statuteText73, .relatedProvision, "第七十三条提供提单签发义务与签发人范围"⟩,
         ⟨statuteText74, .relatedProvision, "第七十四条提供十一项记载事项及缺项不影响性质"⟩,
         ⟨statuteText75, .relatedProvision, "第七十五条提供收货待运提单与已装船提单的转换"⟩,
         ⟨statuteText76, .relatedProvision, "第七十六条提供批注的根据"⟩,
         ⟨statuteText77, .relatedProvision, "第七十七条提供未批注表面状况视为良好的拟制"⟩,
         ⟨statuteText78, .relatedProvision, "第七十八条提供提单的初步证据效力与对善意第三人的禁反言"⟩,
         ⟨statuteText79, .relatedProvision, "第七十九条提供提单与本章对第三方关系的适用顺序及装货港费用负担"⟩,
         ⟨statuteText80, .relatedProvision, "第八十条提供三类提单的转让方式"⟩,
         ⟨statuteText81, .relatedProvision, "第八十一条提供提单以外单证的初步证据效力与不可转让性"⟩,
         ⟨statuteText82, .relatedProvision, "第八十二条提供电子运输记录的定义与同等效力"⟩,
         ⟨statuteText83, .relatedProvision, "第八十三条提供电子运输记录的协商一致要件"⟩,
         ⟨statuteText84, .relatedProvision, "第八十四条提供电子运输记录的四项要求"⟩,
         ⟨statuteText85, .relatedProvision, "第八十五条提供可转让电子运输记录的附加要求与控制保障"⟩,
         ⟨statuteText86, .relatedProvision, "第八十六条提供单证转换的条件、权利不变与原件失效"⟩,
         ⟨statuteText87, .relatedProvision, "第八十七条提供五种交付情形"⟩,
         ⟨statuteText88, .relatedProvision, "第八十八条提供交付通知、七日与十五日期间及联合检查例外"⟩,
         ⟨statuteText89, .relatedProvision, "第八十九条提供迟延交付经济损失的六十日通知期间"⟩,
         ⟨statuteText90, .relatedProvision, "第九十条提供检验的请求与费用负担"⟩,
         ⟨statuteText91, .relatedProvision, "第九十一条提供相互提供检验便利的义务"⟩,
         ⟨statuteText92, .relatedProvision, "第九十二条提供向实际承运人通知的同等效力"⟩,
         ⟨statuteText93, .relatedProvision, "第九十三条提供无人提取货物时卸货及费用风险负担"⟩,
         ⟨statuteText94, .relatedProvision, "第九十四条提供留置的条件及运费预付声明的例外"⟩,
         ⟨statuteText95, .relatedProvision, "第九十五条提供留置物拍卖、价款分配与不足额追偿"⟩,
         ⟨statuteText96, .relatedProvision, "第九十六条提供托运人变更请求的类型、赔偿与承运人拒绝事由"⟩,
         ⟨statuteText97, .relatedProvision, "第九十七条提供开航前解除、运费一半与已装船费用"⟩,
         ⟨statuteText98, .relatedProvision, "第九十八条提供不可归责事由下的相互解除、退费与单证退还"⟩,
         ⟨statuteText99, .relatedProvision, "第九十九条提供不可归责事由下邻近安全港口卸载的拟制"⟩,
         ⟨statuteText100, .relatedProvision, "第一百条提供多式联运合同与经营人的定义"⟩,
         ⟨statuteText101, .relatedProvision, "第一百零一条提供多式联运经营人的责任期间"⟩,
         ⟨statuteText102, .relatedProvision, "第一百零二条提供经营人对全程负责与内部约定的边界"⟩,
         ⟨statuteText104, .relatedProvision, "第一百零四条提供区段不能确定时的本章责任、限额与时效"⟩]
      assumptions := ["期间以自然数日记录，起算与届满按 periodElapsed 的闭区间口径", "金额以自然数记录，运费的一半按整数除法取整", "示例区段法的数值只用于展示结构差异，不主张法律数值", "多式联运的区段限额与时效数值属外部事实施加的输入，不是法条给定", "「合理」「及时」「客观条件」「易腐烂变质」等行为标准与事实判断属外部事实"]
      externalFacts := ["提单是否载明运费预付", "收货人是否为托运人", "收货人是否已行使合同权利并迟延、拒绝提货", "货物是否易腐烂变质、保管费用加应付费用是否可能超过货物价值", "通知是否在期间内以书面提交", "是否进行联合检查或者检验", "各区段适用的法律所规定的赔偿限额与时效", "各运输方式的区段划分与区段能否确定"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments
