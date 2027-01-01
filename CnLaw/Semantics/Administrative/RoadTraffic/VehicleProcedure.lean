import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 道路交通安全法实施条例第二章第一节（2017 年 10 月 7 日修订）
https://xzfg.moj.gov.cn/front/law/detail?LawID=75

仅核对各款明示的条件。每次输入限同一车辆、同一事项及同一时点。
期限按条文单位计算。检验周期仅表示该版条例的区间，不推算改革后的上线检验日期。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive RegistrationKind where
  | initial | change | transfer | mortgage | cancellation
  deriving DecidableEq, Repr

@[legal_model] def registrationKinds :
    LegalModel (List RegistrationKind) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 4, "1"⟩
                 quotation := "机动车的登记，分为注册登记、变更登记、转移登记、抵押登记和注销登记。" }
     methods := [.literal]
     conclusion := "登记分为五类。"
     scopeNote := "仅区分登记类型，另行备案不计为第六类。" },
   [.initial, .change, .transfer, .mortgage, .cancellation]⟩

example : registrationKinds.reading.source.provision.article = .ordinary 4 := rfl

@[legal_model] def registrationKindsTerms : LegalModel.EnumerationMapping registrationKinds :=
  registrationKinds.mapAtoms
    [("注册登记", .initial),
     ("变更登记", .change),
     ("转移登记", .transfer),
     ("抵押登记", .mortgage),
     ("注销登记", .cancellation)]

theorem registration_exhaustive (k : RegistrationKind) :
    k ∈ registrationKinds.expected ∧ registrationKinds.expected.length = 5 := by
  cases k <;> decide

@[legal_model] def initialOffice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 5, "1"⟩
                 quotation := "初次申领机动车号牌、行驶证的，应当向机动车所有人住所地的公安机关交通管理部门申请注册登记。" }
     methods := [.literal]
     conclusion := "初领号牌、行驶证应向所有人住所地交管部门申请注册登记。"
     scopeNote := "核对初次申请和受理地点，材料另查。"
     externalFacts := ["初次申领、是否向所有人住所地交管部门申请。"] },
   fun firstApplication atDomicile =>
     firstApplication.and atDomicile⟩

theorem initial_office_iff (a b : FactStatus) :
    (initialOffice.expected a b = .established ↔
      a = .established ∧ b = .established) ∧
    (initialOffice.expected a b = .negated ↔
      a = .negated ∨ b = .negated) := by
  simp only [initialOffice, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def initialProofMissing :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 5, "3"⟩
                 quotation := "不属于国务院机动车产品主管部门规定免予安全技术检验的车型的，还应当提供机动车安全技术检验合格证明。" }
     methods := [.literal]
     conclusion := "非免检车型申请注册登记时还须提供安检合格证明。"
     scopeNote := "仅核对附加证明缺失，不能从免检推出整套材料齐全。"
     externalFacts := ["车型是否免检、是否提供合格证明。"] },
   fun exempt proofProvided =>
     exempt.not.and proofProvided.not⟩

theorem initial_proof_missing_iff (a b : FactStatus) :
    (initialProofMissing.expected a b = .established ↔
      a = .negated ∧ b = .negated) ∧
    (initialProofMissing.expected a b = .negated ↔
      a = .established ∨ b = .established) := by
  simp only [initialProofMissing, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_model, legal_non_action] inductive Change where
  | colour | engine | bodyOrFrame | qualityReplacement | useSwitch | crossDistrict
  deriving DecidableEq, Repr

@[legal_model] def changeGrounds :
    LegalModel (List Change) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 6, "1"⟩
                 quotation := "已注册登记的机动车有下列情形之一的，机动车所有人应当向登记该机动车的公安机关交通管理部门申请变更登记：\n(一)改变机动车车身颜色的；\n(二)更换发动机的；\n(三)更换车身或者车架的；\n(四)因质量有问题，制造厂更换整车的；\n(五)营运机动车改为非营运机动车或者非营运机动车改为营运机动车的；\n(六)机动车所有人的住所迁出或者迁入公安机关交通管理部门管辖区域的。" }
     methods := [.literal]
     conclusion := "已登记车辆的六类变更由所有人向原登记机关申请。"
     scopeNote := "按单一变更事由判断，辖区内迁居另查备案。" },
   [.colour, .engine, .bodyOrFrame, .qualityReplacement, .useSwitch, .crossDistrict]⟩

@[legal_model] def changeGroundsTerms : LegalModel.EnumerationMapping changeGrounds :=
  changeGrounds.mapAtoms
    [("改变机动车车身颜色", .colour),
     ("更换发动机", .engine),
     ("更换车身或者车架", .bodyOrFrame),
     ("因质量有问题，制造厂更换整车", .qualityReplacement),
     ("营运机动车改为非营运机动车或者非营运机动车改为营运机动车", .useSwitch),
     ("机动车所有人的住所迁出或者迁入公安机关交通管理部门管辖区域", .crossDistrict)]

@[legal_model] def changeExtras :
    LegalModel (Change → Bool × Bool) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 6, "2"⟩
                 quotation := "申请机动车变更登记，应当提交下列证明、凭证，属于前款第(一)项、第(二)项、第(三)项、第(四)项、第(五)项情形之一的，还应当交验机动车；属于前款第(二)项、第(三)项情形之一的，还应当同时提交机动车安全技术检验合格证明：\n(一)机动车所有人的身份证明；\n(二)机动车登记证书；\n(三)机动车行驶证。" }
     methods := [.literal]
     conclusion := "前五项须交验机动车，第二、三项同时须交安检合格证明。"
     scopeNote := "依次表示交验及附加证明。各项共同材料仍须提交。"
     supporting := [⟨changeGrounds.reading.source, .relatedProvision, "按前款六个编号确定变更类型。"⟩] },
   fun event => match event with
     | .engine | .bodyOrFrame => (true, true)
     | .colour | .qualityReplacement | .useSwitch => (true, false)
     | .crossDistrict => (false, false)⟩

theorem change_requirements (e : Change) :
    ((changeExtras.expected e).1 = true ↔ e ≠ .crossDistrict) ∧
    ((changeExtras.expected e).2 = true ↔ e = .engine ∨ e = .bodyOrFrame) ∧
    ((changeExtras.expected e).2 = true → (changeExtras.expected e).1 = true) := by
  cases e <;> decide

theorem change_contrast :
    changeExtras.expected .qualityReplacement = (true, false) ∧
    changeExtras.expected .engine = (true, true) ∧
    changeExtras.expected .crossDistrict = (false, false) := by decide

@[legal_model] def filingRequired :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 6, "3"⟩
                 quotation := "机动车所有人的住所在公安机关交通管理部门管辖区域内迁移、机动车所有人的姓名(单位名称)或者联系方式变更的，应当向登记该机动车的公安机关交通管理部门备案。" }
     methods := [.literal]
     conclusion := "辖区内迁居、姓名或单位名称变更、联系方式变更均须向登记机关备案。"
     scopeNote := "仅判断本款备案事由，另有变更事由时可并存。"
     externalFacts := ["辖区内迁居、姓名或单位名称变更、联系方式变更。"] },
   fun localMove nameChanged contactChanged =>
     localMove.or (nameChanged.or contactChanged)⟩

theorem filing_required_iff (a b c : FactStatus) :
    (filingRequired.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established) ∧
    (filingRequired.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated) := by
  simp only [filingRequired, and_self,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def transferFile :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 7, "2"⟩
                 quotation := "申请机动车转移登记，当事人应当向登记该机动车的公安机关交通管理部门交验机动车，并提交以下证明、凭证：\n(一)当事人的身份证明；\n(二)机动车所有权转移的证明、凭证；\n(三)机动车登记证书；\n(四)机动车行驶证。" }
     methods := [.literal]
     conclusion := "申请转移登记须交验车辆，并提交当事人身份证明、转移证明、登记证书和行驶证。"
     scopeNote := "核对提交项目，不判断证明真伪或是否准予登记。"
     externalFacts := ["车辆交验及四类材料是否提交。"] },
   fun presented identity ownershipProof certificate licence =>
     presented.and (identity.and (ownershipProof.and (certificate.and licence)))⟩

theorem transfer_file_iff (a b c d e : FactStatus) :
    (transferFile.expected a b c d e = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established) ∧
    (transferFile.expected a b c d e = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated) := by
  simp only [transferFile, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def mortgageOffice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 8, "1"⟩
                 quotation := "机动车所有人将机动车作为抵押物抵押的，机动车所有人应当向登记该机动车的公安机关交通管理部门申请抵押登记。" }
     methods := [.literal]
     conclusion := "所有人抵押该车时应向登记该车的交管部门申请抵押登记。"
     scopeNote := "核对抵押事实和申请地点，不推定抵押的民事效力。"
     externalFacts := ["所有人抵押、是否向该车登记机关申请。"] },
   fun ownerMortgages atRegisteringOffice =>
     ownerMortgages.and atRegisteringOffice⟩

theorem mortgage_office_iff (a b : FactStatus) :
    (mortgageOffice.expected a b = .established ↔
      a = .established ∧ b = .established) ∧
    (mortgageOffice.expected a b = .negated ↔
      a = .negated ∨ b = .negated) := by
  simp only [mortgageOffice, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def noticeMonth :
    LegalModel (Nat → Option Nat) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 9, "1"⟩
                 quotation := "已注册登记的机动车达到国家规定的强制报废标准的，公安机关交通管理部门应当在报废期满的2个月前通知机动车所有人办理注销登记。机动车所有人应当在报废期满前将机动车交售给机动车回收企业，由机动车回收企业将报废的机动车登记证书、号牌、行驶证交公安机关交通管理部门注销。机动车所有人逾期不办理注销登记的，公安机关交通管理部门应当公告该机动车登记证书、号牌、行驶证作废。" }
     methods := [.literal]
     conclusion := "已注册且达到强制报废标准的车辆，交管部门应在报废期满的两个月前通知所有人办理注销登记。"
     scopeNote := "以同一公历月序号表示通知所在月，超出序号起点时不输出。具体日期及送达另查。"
     externalFacts := ["报废期满所在公历月的序号。"] },
   fun expiry => if 2 ≤ expiry then some (expiry - 2) else none⟩

theorem notice_exact (expiry m : Nat) :
    noticeMonth.expected expiry = some m ↔ expiry = m + 2 := by
  simp only [noticeMonth]
  split <;> simp <;> omega

theorem notice_origin :
    noticeMonth.expected 0 = none ∧ noticeMonth.expected 1 = none ∧
    noticeMonth.expected 2 = some 0 := by decide

@[legal_model] def lossCancellation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 9, "2"⟩
                 quotation := "因机动车灭失申请注销登记的，机动车所有人应当向公安机关交通管理部门提交本人身份证明，交回机动车登记证书。" }
     methods := [.literal]
     conclusion := "机动车灭失申请注销时须提交本人身份证明并交回登记证书。"
     scopeNote := "限灭失注销申请，报废交售流程另查。"
     externalFacts := ["本人身份证明已交、登记证书已交回。"] },
   fun identity certificateReturned =>
     identity.and certificateReturned⟩

theorem loss_cancellation_iff (a b : FactStatus) :
    (lossCancellation.expected a b = .established ↔
      a = .established ∧ b = .established) ∧
    (lossCancellation.expected a b = .negated ↔
      a = .negated ∨ b = .negated) := by
  simp only [lossCancellation, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def registrationBar :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 10, "2"⟩
                 quotation := "人民法院、人民检察院以及行政执法部门依法查封、扣押的机动车，公安机关交通管理部门不予办理机动车登记。" }
     methods := [.literal]
     conclusion := "法院、检察院或行政执法部门依法查封或扣押的车辆不予办理登记。"
     scopeNote := "两个输入均限本款机关依法实施的措施。"
     externalFacts := ["依法查封、依法扣押。"] },
   fun lawfullySealed lawfullySeized =>
     lawfullySealed.or lawfullySeized⟩

theorem registration_bar_iff (a b : FactStatus) :
    (registrationBar.expected a b = .established ↔
      a = .established ∨ b = .established) ∧
    (registrationBar.expected a b = .negated ↔
      a = .negated ∧ b = .negated) := by
  simp only [registrationBar, and_self,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def onSiteDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 10, "1"⟩
                 quotation := "办理机动车登记的申请人提交的证明、凭证齐全、有效的，公安机关交通管理部门应当当场办理登记手续。" }
     methods := [.literal, .systematic]
     conclusion := "材料齐全有效且不存在第二款阻却事由时，按本条应当当场办理。"
     scopeNote := "仅核对本条两款，不推定其他程序条件已满足。"
     supporting := [⟨registrationBar.reading.source, .relatedProvision, "排除第二款禁止办理的情形。"⟩]
     externalFacts := ["材料齐全、有效、本条规定的依法查封和扣押。"] },
   fun complete valid sealedByAuthority seized =>
     complete.and (valid.and (registrationBar.expected sealedByAuthority seized).not)⟩

theorem on_site_duty_iff (a b c d : FactStatus) :
    (onSiteDuty.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .negated ∧ d = .negated) ∧
    (onSiteDuty.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established ∨ d = .established) := by
  simp only [onSiteDuty, and_self,
    registrationBar, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem seizure_controls (c v s : FactStatus) :
    onSiteDuty.expected c v s .established = .negated ∧
    onSiteDuty.expected c v .established s = .negated ∧
    onSiteDuty.expected .established .established .negated .undetermined = .undetermined := by
  cases c <;> cases v <;> cases s <;> decide

@[legal_model] def replacementLate :
    LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 11, "1"⟩
                 quotation := "机动车登记证书、号牌、行驶证丢失或者损毁，机动车所有人申请补发的，应当向公安机关交通管理部门提交本人身份证明和申请材料。公安机关交通管理部门经与机动车登记档案核实后，在收到申请之日起15日内补发。" }
     methods := [.literal]
     conclusion := "登记证书、号牌或行驶证丢失或损毁申请补发，经档案核实后，补发期限从收到申请起算十五日。"
     scopeNote := "只查本款期间，核实不会重置起点。适用的计日规则由外部提供。"
     externalFacts := ["自收到申请起依法计算的已过日数。"] },
   fun elapsed => match elapsed with
     | none => .undetermined
     | some days => if 15 < days then .established else .negated⟩

theorem replacement_deadline (n : Nat) :
    (replacementLate.expected (some n) = .established ↔ 15 < n) ∧
    (replacementLate.expected (some n) = .negated ↔ n ≤ 15) ∧
    replacementLate.expected none = .undetermined := by simp [replacementLate]

theorem replacement_boundary :
    replacementLate.expected (some 15) = .negated ∧
    replacementLate.expected (some 16) = .established := by decide

@[legal_model] def centralService :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 12, "1"⟩
                 quotation := "税务部门、保险机构可以在公安机关交通管理部门的办公场所集中办理与机动车有关的税费缴纳、保险合同订立等事项。" }
     methods := [.literal]
     conclusion := "税务部门、保险机构可在交管部门办公场所集中办理机动车相关事项。"
     scopeNote := "核对许可条件，不推出必须集中办理或其他地点禁止办理。"
     externalFacts := ["属于税务部门或保险机构、交管办公场所、相关业务。"] },
   fun taxOrInsurer atTrafficOffice vehicleBusiness =>
     taxOrInsurer.and (atTrafficOffice.and vehicleBusiness)⟩

theorem central_service_iff (a b c : FactStatus) :
    (centralService.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (centralService.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp only [centralService, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def rearNumberBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 13, "1"⟩
                 quotation := "机动车号牌应当悬挂在车前、车后指定位置，保持清晰、完整。重型、中型载货汽车及其挂车、拖拉机及其挂车的车身或者车厢后部应当喷涂放大的牌号，字样应当端正并保持清晰。" }
     methods := [.literal]
     conclusion := "重型、中型载货汽车及其挂车、拖拉机及其挂车须在车身或车厢后部喷涂放大牌号，字样端正清晰。"
     scopeNote := "判断放大牌号义务违反，前后普通号牌另查。"
     externalFacts := ["属于列明车型、已在后部喷涂放大牌号、字样端正、清晰。"] },
   fun covered paintedAtRear regular legible =>
     covered.and (paintedAtRear.and (regular.and legible)).not⟩

theorem rear_number_breach_iff (a b c d : FactStatus) :
    (rearNumberBreach.expected a b c d = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated)) ∧
    (rearNumberBreach.expected a b c d = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established)) := by
  simp only [rearNumberBreach, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_model] def markingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 13, "3"⟩
                 quotation := "机动车喷涂、粘贴标识或者车身广告的，不得影响安全驾驶。" }
     methods := [.literal]
     conclusion := "车身标识或广告不得影响安全驾驶。"
     scopeNote := "标识存在本身不触发本项违反。"
     externalFacts := ["喷涂粘贴标识或车身广告、影响安全驾驶。"] },
   fun bodyMarkOrAd impairsDriving =>
     bodyMarkOrAd.and impairsDriving⟩

theorem marking_breach_iff (a b : FactStatus) :
    (markingBreach.expected a b = .established ↔
      a = .established ∧ b = .established) ∧
    (markingBreach.expected a b = .negated ↔
      a = .negated ∨ b = .negated) := by
  simp only [markingBreach, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def recorderScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 14, "1"⟩
                 quotation := "用于公路营运的载客汽车、重型载货汽车、半挂牵引车应当安装、使用符合国家标准的行驶记录仪。交通警察可以对机动车行驶速度、连续驾驶时间以及其他行驶状态信息进行检查。安装行驶记录仪可以分步实施，实施步骤由国务院机动车产品主管部门会同有关部门规定。" }
     methods := [.literal]
     conclusion := "并列检验“用于公路营运的”只修饰载客汽车和修饰全部列举车型两种读法。"
     scopeNote := "第一项只限载客汽车，第二项也限制重型载货汽车和半挂牵引车。均须核实分步实施阶段，不据此认定具体车辆违法。"
     externalFacts := ["载客汽车、重型载货汽车或半挂牵引车、用于公路营运、已进入适用阶段。"] },
   fun passenger heavyOrSemi commercialRoad phase =>
     (phase.and ((passenger.and commercialRoad).or heavyOrSemi),
      phase.and ((passenger.or heavyOrSemi).and commercialRoad))⟩

structure RecorderFacts where
  passenger : FactStatus
  heavyOrSemi : FactStatus
  commercialRoad : FactStatus
  phase : FactStatus

/-- 分步实施已覆盖该车时，比较两种修饰范围。两者均待实务核对。 -/
def passengerQualifier : Interpretation.Candidate RecorderFacts where
  id := "recorder-passenger-only"
  provisionId := "road_traffic_safety_law_impl#art14"
  methods := [.literal]
  basis := { kind := .adminRegulation
             sourceTitle := "道路交通安全法实施条例第十四条"
             effectiveDate := some 20171007
             scopeNote := "用于公路营运的仅修饰载客汽车。" }
  status := .unverified
  applies := fun f => f.phase = .established
  holds := fun f =>
    (recorderScope.expected f.passenger f.heavyOrSemi f.commercialRoad f.phase).1 = .established

def allVehiclesQualifier : Interpretation.Candidate RecorderFacts :=
  { passengerQualifier with
    id := "recorder-all-listed"
    basis := { passengerQualifier.basis with scopeNote := "用于公路营运的修饰全部列举车型。" }
    holds := fun f =>
      (recorderScope.expected f.passenger f.heavyOrSemi f.commercialRoad f.phase).2 = .established }

theorem recorder_status_iff (p h c phase : FactStatus) :
    ((recorderScope.expected p h c phase).1 = .established ↔
      phase = .established ∧ ((p = .established ∧ c = .established) ∨ h = .established)) ∧
    ((recorderScope.expected p h c phase).1 = .negated ↔
      phase = .negated ∨ ((p = .negated ∨ c = .negated) ∧ h = .negated)) ∧
    ((recorderScope.expected p h c phase).2 = .established ↔
      phase = .established ∧ (p = .established ∨ h = .established) ∧ c = .established) ∧
    ((recorderScope.expected p h c phase).2 = .negated ↔
      phase = .negated ∨ (p = .negated ∧ h = .negated) ∨ c = .negated) := by
  cases p <;> cases h <;> cases c <;> cases phase <;> decide

example : recorderScope.expected .established .established .negated .undetermined =
    (.undetermined, .negated) := by decide

theorem recorder_qualifier (p h c phase : FactStatus) :
    (recorderScope.expected p h c phase).1 = .established ∧
    (recorderScope.expected p h c phase).2 = .negated ↔
      h = .established ∧ c = .negated ∧ phase = .established := by
  cases p <;> cases h <;> cases c <;> cases phase <;> decide

theorem recorder_phase (p h c : FactStatus) :
    recorderScope.expected p h c .negated = (.negated, .negated) ∧
    recorderScope.expected p h .established c = (c.and (p.or h), c.and (p.or h)) := by
  cases p <;> cases h <;> cases c <;> decide

@[legal_model] def testStandardBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 15, "1"⟩
                 quotation := "机动车安全技术检验由机动车安全技术检验机构实施。机动车安全技术检验机构应当按照国家机动车安全技术检验标准对机动车进行检验，对检验结果承担法律责任。" }
     methods := [.literal]
     conclusion := "实施检验的安检机构应遵循国家机动车安全技术检验标准。"
     scopeNote := "只核对机构已实施检验却未遵循国标的情形，不判定具体责任。"
     externalFacts := ["属于安检机构、实施检验、遵守国标。"] },
   fun testingInstitution conducted followsStandard =>
     testingInstitution.and (conducted.and followsStandard.not)⟩

theorem test_standard_breach_iff (a b c : FactStatus) :
    (testStandardBreach.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (testStandardBreach.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established) := by
  simp only [testStandardBreach, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_model, legal_non_action] inductive InspectionClass where
  | commercialPassenger | freightOrLargeMediumPrivate | smallMicroPrivate | motorcycle | tractorOrOther
  deriving DecidableEq, Repr

@[legal_model] def inspectionClasses :
    LegalModel (List InspectionClass) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 16, "1"⟩
                 quotation := "机动车应当从注册登记之日起，按照下列期限进行安全技术检验：\n(一)营运载客汽车5年以内每年检验1次；超过5年的，每6个月检验1次；\n(二)载货汽车和大型、中型非营运载客汽车10年以内每年检验1次；超过10年的，每6个月检验1次；\n(三)小型、微型非营运载客汽车6年以内每2年检验1次；超过6年的，每年检验1次；超过15年的，每6个月检验1次；\n(四)摩托车4年以内每2年检验1次；超过4年的，每年检验1次；\n(五)拖拉机和其他机动车每年检验1次。" }
     methods := [.literal]
     conclusion := "以注册登记为起点，区分五项车辆类别。"
     scopeNote := "类别由外部核定，车型待核时不可直接归入其他机动车。" },
   [.commercialPassenger, .freightOrLargeMediumPrivate, .smallMicroPrivate, .motorcycle, .tractorOrOther]⟩

@[legal_model] def inspectionClassesTerms : LegalModel.EnumerationMapping inspectionClasses :=
  inspectionClasses.mapAtoms
    [("营运载客汽车", .commercialPassenger),
     ("载货汽车和大型、中型非营运载客汽车", .freightOrLargeMediumPrivate),
     ("小型、微型非营运载客汽车", .smallMicroPrivate),
     ("摩托车", .motorcycle),
     ("拖拉机和其他机动车", .tractorOrOther)]

/-- Registration anniversaries in calendar months. For item 3 the specific
over-fifteen-year interval takes priority over the over-six-year interval. -/

@[legal_model] def intervalMonths : LegalModel (InspectionClass → Nat → Nat) :=
  ⟨{ inspectionClasses.reading with
      conclusion := "按注册后整月龄选择条例检验间隔。第三项超过十五年时适用更具体的半年档。"
      scopeNote := "输出间隔月数，不是下次检验日期。仅按该版条文，不代表改革后的实际检验安排。"
      externalFacts := ["已核定车型、注册登记起经过的公历整月数。"] },
   fun vehicle m => match vehicle with
     | .commercialPassenger => if m ≤ 60 then 12 else 6
     | .freightOrLargeMediumPrivate => if m ≤ 120 then 12 else 6
     | .smallMicroPrivate => if m ≤ 72 then 24 else if m ≤ 180 then 12 else 6
     | .motorcycle => if m ≤ 48 then 24 else 12
     | .tractorOrOther => 12⟩

theorem interval_range (v : InspectionClass) (m : Nat) :
    intervalMonths.expected v m = 6 ∨ intervalMonths.expected v m = 12 ∨
      intervalMonths.expected v m = 24 := by
  cases v <;> simp only [intervalMonths]
  all_goals try split
  all_goals try split
  all_goals decide

theorem inspection_bands (m : Nat) :
    (intervalMonths.expected .commercialPassenger m = 12 ↔ m ≤ 60) ∧
    (intervalMonths.expected .commercialPassenger m = 6 ↔ 60 < m) ∧
    (intervalMonths.expected .freightOrLargeMediumPrivate m = 12 ↔ m ≤ 120) ∧
    (intervalMonths.expected .freightOrLargeMediumPrivate m = 6 ↔ 120 < m) ∧
    (intervalMonths.expected .smallMicroPrivate m = 24 ↔ m ≤ 72) ∧
    (intervalMonths.expected .smallMicroPrivate m = 12 ↔ 72 < m ∧ m ≤ 180) ∧
    (intervalMonths.expected .smallMicroPrivate m = 6 ↔ 180 < m) ∧
    (intervalMonths.expected .motorcycle m = 12 ↔ 48 < m) ∧
    (intervalMonths.expected .motorcycle m = 24 ↔ m ≤ 48) ∧
    intervalMonths.expected .tractorOrOther m = 12 := by
  by_cases h : m ≤ 72 <;> by_cases k : m ≤ 180 <;>
    simp [intervalMonths, h, k] <;> omega

theorem interval_endpoints :
    intervalMonths.expected .commercialPassenger 60 = 12 ∧
    intervalMonths.expected .commercialPassenger 61 = 6 ∧
    intervalMonths.expected .freightOrLargeMediumPrivate 120 = 12 ∧
    intervalMonths.expected .freightOrLargeMediumPrivate 121 = 6 ∧
    intervalMonths.expected .smallMicroPrivate 72 = 24 ∧
    intervalMonths.expected .smallMicroPrivate 73 = 12 ∧
    intervalMonths.expected .smallMicroPrivate 180 = 12 ∧
    intervalMonths.expected .smallMicroPrivate 181 = 6 ∧
    intervalMonths.expected .motorcycle 48 = 24 ∧
    intervalMonths.expected .motorcycle 49 = 12 := by decide

@[legal_model] def noRepeat :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 16, "2"⟩
                 quotation := "营运机动车在规定检验期限内经安全技术检验合格的，不再重复进行安全技术检验。" }
     methods := [.literal]
     conclusion := "营运机动车在规定检验期限内已经检验合格，不再重复检验。"
     scopeNote := "本款仅约束同一检验期限内的重复检验，不豁免后续周期。"
     externalFacts := ["营运机动车、安检合格、处于同一规定期限。"] },
   fun operating passed inSamePeriod =>
     operating.and (passed.and inSamePeriod)⟩

theorem no_repeat_iff (a b c : FactStatus) :
    (noRepeat.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (noRepeat.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp only [noRepeat, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def refusePass :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 17, "1"⟩
                 quotation := "已注册登记的机动车进行安全技术检验时，机动车行驶证记载的登记内容与该机动车的有关情况不符，或者未按照规定提供机动车第三者责任强制保险凭证的，不予通过检验。" }
     methods := [.literal]
     conclusion := "已登记车辆安检时，行驶证记载与实车不符或未依规提供交强险凭证，任一情形即不予通过。"
     scopeNote := "两个事由均排除不等于车辆安检合格。"
     externalFacts := ["已注册、行驶证登记内容与实车相符、已按规定提供保险凭证。"] },
   fun registered recordMatches insuranceProof =>
     registered.and (recordMatches.not.or insuranceProof.not)⟩

theorem refuse_pass_iff (a b c : FactStatus) :
    (refusePass.expected a b c = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated)) ∧
    (refusePass.expected a b c = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established)) := by
  simp only [refusePass, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem refusal_with_unknown :
    refusePass.expected .established .negated .undetermined = .established ∧
    refusePass.expected .established .undetermined .negated = .established ∧
    refusePass.expected .established .established .undetermined = .undetermined := by decide

@[legal_model] def equipmentRuleScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                   "2017-10-07", .ordinary 18, "1"⟩
                 quotation := "警车、消防车、救护车、工程救险车标志图案的喷涂以及警报器、标志灯具的安装、使用规定，由国务院公安部门制定。" }
     methods := [.literal]
     conclusion := "警车、消防车、救护车、工程救险车的标志图案喷涂和警报器、标志灯具安装使用规定由国务院公安部门制定。"
     scopeNote := "只核对车型、事项、制定机关组合，不据此授权个别车辆使用警报器。"
     externalFacts := ["四类车之一、列举的喷涂或安装使用事项、制定机关为国务院公安部门。"] },
   fun listedVehicle listedSubject centralPublicSecurity =>
     listedVehicle.and (listedSubject.and centralPublicSecurity)⟩

theorem equipment_rule_scope_iff (a b c : FactStatus) :
    (equipmentRuleScope.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (equipmentRuleScope.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp only [equipmentRuleScope, and_self,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure
