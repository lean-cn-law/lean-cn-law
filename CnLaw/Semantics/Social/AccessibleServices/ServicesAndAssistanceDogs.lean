import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 无障碍就医、服务场所和携带服务犬
《中华人民共和国无障碍环境建设法》第44至46条。2023-06-28 通过，2023-09-01 施行。2026-12-31 核对。
https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html
https://legalinfo.moj.gov.cn/pub/sfbzhfx/ttzdxw/202306/t20230629_481641.html

按所查服务和主体分别判断。第45条对应规范数据使用许可类型，正文与判断均限于鼓励方向。
第46条按同一人、同一犬、同一场合核对双方义务。履责缺项不直接产生拒绝进入的权力。
-/

namespace CnLaw.Semantics.Social.AccessibleServices.ServicesAndAssistanceDogs
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ServiceRule where
  | medical
  | care
  | venue
  | collection
  | operator
  | handler
  deriving Repr, DecidableEq

@[legal_model] def medicalClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 44) "1"
       "医疗卫生机构应当结合所提供的服务内容，为残疾人、老年人就医提供便利。"
     methods := [.literal]
     conclusion := "医疗卫生机构须结合自身服务内容为残疾人、老年人就医提供便利。"
     scopeNote := "核对便利与所提供服务是否相符，不预设唯一形式。" },
    [.medical]⟩

@[legal_model] def medicalMapping : LegalModel.EnumerationMapping medicalClause :=
  medicalClause.mapSingleExplicit
    "医疗卫生机构应当结合所提供的服务内容，为残疾人、老年人就医提供便利" [.medical]

@[norm_projection] def medicalProjection :
    LegalModel.EnumerationProjection medicalClause :=
  medicalMapping.statement .duty "医疗卫生机构"
    (decode := medicalMapping.decodeExact
      "为残疾人、老年人就医提供便利"
      "医疗卫生机构应当结合所提供的服务内容，为残疾人、老年人就医提供便利")
    (prerequisites := ["结合所提供的服务内容"])
    (wrongActors := ["邮政企业"])

@[legal_model] def careClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 44) "2"
       "与残疾人、老年人相关的服务机构应当配备无障碍设备，在生活照料、康复护理等方面提供无障碍服务。"
     methods := [.literal]
     conclusion := "相关服务机构既要配备无障碍设备，又要在生活照料、康复护理等方面提供无障碍服务。"
     scopeNote := "所查服务按机构实际承担的相关事项逐一核实，不能用设备清单代替服务。" },
    [.care]⟩

@[legal_model] def careMapping : LegalModel.EnumerationMapping careClause :=
  careClause.mapSingleExplicit
    "与残疾人、老年人相关的服务机构应当配备无障碍设备，在生活照料、康复护理等方面提供无障碍服务" [.care]

@[norm_projection] def careProjection :
    LegalModel.EnumerationProjection careClause :=
  careMapping.statement .duty "与残疾人、老年人相关的服务机构"
    (decode := careMapping.decodeExact
      "配备无障碍设备，在生活照料、康复护理等方面提供无障碍服务"
      "与残疾人、老年人相关的服务机构应当配备无障碍设备，在生活照料、康复护理等方面提供无障碍服务")
    (wrongActors := ["快递企业"])

@[legal_model] def venueClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 45) "1"
       "国家鼓励文化、旅游、体育、金融、邮政、电信、交通、商业、餐饮、住宿、物业管理等服务场所结合所提供的服务内容，为残疾人、老年人提供辅助器具、咨询引导等无障碍服务。"
     methods := [.literal]
     conclusion := "国家鼓励有关服务场所按服务内容提供辅助器具、咨询引导等无障碍服务。"
     scopeNote := "本款为鼓励。另有法定义务的按各条分别核对，列举的服务方式不要求全部采用。" },
    [.venue]⟩

@[legal_model] def venueMapping : LegalModel.EnumerationMapping venueClause :=
  venueClause.mapSingleExplicit
    "国家鼓励文化、旅游、体育、金融、邮政、电信、交通、商业、餐饮、住宿、物业管理等服务场所结合所提供的服务内容，为残疾人、老年人提供辅助器具、咨询引导等无障碍服务" [.venue]

@[norm_projection] def venueProjection :
    LegalModel.EnumerationProjection venueClause :=
  venueMapping.statement .permission "国家"
    (decode := venueMapping.decodeExact
      "鼓励文化、旅游、体育、金融、邮政、电信、交通、商业、餐饮、住宿、物业管理等服务场所结合所提供的服务内容，为残疾人、老年人提供辅助器具、咨询引导等无障碍服务"
      "国家鼓励文化、旅游、体育、金融、邮政、电信、交通、商业、餐饮、住宿、物业管理等服务场所结合所提供的服务内容，为残疾人、老年人提供辅助器具、咨询引导等无障碍服务")
    (wrongActors := ["服务犬携带者"])

@[legal_model] def collectionClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 45) "2"
       "国家鼓励邮政、快递企业为行动不便的残疾人、老年人提供上门收寄服务。"
     methods := [.literal]
     conclusion := "国家鼓励邮政、快递企业为行动不便的残疾人、老年人上门收寄。"
     scopeNote := "行动不便适用于两类对象。限上门收寄，不扩及仅上门投递。" },
    [.collection]⟩

@[legal_model] def collectionMapping : LegalModel.EnumerationMapping collectionClause :=
  collectionClause.mapSingleExplicit
    "国家鼓励邮政、快递企业为行动不便的残疾人、老年人提供上门收寄服务" [.collection]

@[norm_projection] def collectionProjection :
    LegalModel.EnumerationProjection collectionClause :=
  collectionMapping.statement .permission "国家"
    (decode := collectionMapping.decodeExact
      "鼓励邮政、快递企业为行动不便的残疾人、老年人提供上门收寄服务"
      "国家鼓励邮政、快递企业为行动不便的残疾人、老年人提供上门收寄服务")
    (wrongActors := ["医疗卫生机构"])

@[legal_model] def operatorClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 46) "1"
       "公共场所经营管理单位、交通运输设施和公共交通运输工具的运营单位应当为残疾人携带导盲犬、导听犬、辅助犬等服务犬提供便利。"
     methods := [.literal]
     conclusion := "相应经营管理单位或运营单位须为残疾人携带服务犬提供便利。"
     scopeNote := "按所查单位实际承担的场所或运输职责匹配，不限导盲犬。" },
    [.operator]⟩

@[legal_model] def operatorMapping : LegalModel.EnumerationMapping operatorClause :=
  operatorClause.mapSingleExplicit
    "公共场所经营管理单位、交通运输设施和公共交通运输工具的运营单位应当为残疾人携带导盲犬、导听犬、辅助犬等服务犬提供便利" [.operator]

@[norm_projection] def operatorProjection :
    LegalModel.EnumerationProjection operatorClause :=
  operatorMapping.statement .duty "公共场所经营管理单位、交通运输设施和公共交通运输工具的运营单位"
    (decode := operatorMapping.decodeExact
      "为残疾人携带导盲犬、导听犬、辅助犬等服务犬提供便利"
      "公共场所经营管理单位、交通运输设施和公共交通运输工具的运营单位应当为残疾人携带导盲犬、导听犬、辅助犬等服务犬提供便利")
    (wrongActors := ["服务犬训练机构"])

@[legal_model] def handlerClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_029", "2023-06-28"⟩ (ArticleId.ordinary 46) "2"
       "残疾人携带服务犬出入公共场所、使用交通运输设施和公共交通运输工具的，应当遵守国家有关规定，为服务犬佩戴明显识别装备，并采取必要的防护措施。"
     methods := [.literal]
     conclusion := "残疾人在相关场合携带服务犬，须遵守国家有关规定、为犬佩戴明显识别装备并采取必要防护措施。"
     scopeNote := "各场合分别适用。本条不直接裁判限制进入的依据。" },
    [.handler]⟩

@[legal_model] def handlerMapping : LegalModel.EnumerationMapping handlerClause :=
  handlerClause.mapSingleExplicit
    "残疾人携带服务犬出入公共场所、使用交通运输设施和公共交通运输工具的，应当遵守国家有关规定，为服务犬佩戴明显识别装备，并采取必要的防护措施" [.handler]

@[norm_projection] def handlerProjection :
    LegalModel.EnumerationProjection handlerClause :=
  handlerMapping.statement .duty "残疾人"
    (decode := handlerMapping.decodeExact
      "遵守国家有关规定，为服务犬佩戴明显识别装备，并采取必要的防护措施"
      "残疾人携带服务犬出入公共场所、使用交通运输设施和公共交通运输工具的，应当遵守国家有关规定，为服务犬佩戴明显识别装备，并采取必要的防护措施")
    (prerequisites := ["携带服务犬出入公共场所、使用交通运输设施和公共交通运输工具"])
    (wrongActors := ["公共交通运输工具的运营单位"])

example :
    [medicalClause.expected, careClause.expected, venueClause.expected,
     collectionClause.expected, operatorClause.expected, handlerClause.expected].flatten =
     [.medical, .care, .venue, .collection, .operator,
     .handler] := rfl
/-! ## 就医便利与照护服务 -/

@[legal_model] structure UserFacts where
  disabled : FactStatus
  older : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Visit where
  medicalInstitution : FactStatus
  seeksCare : FactStatus
  helpGiven : FactStatus
  suitedToService : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def visitGap : LegalModel (UserFacts → Visit → FactStatus) :=
  ⟨{ source := medicalClause.reading.source
     methods := [.literal]
     conclusion := "医疗卫生机构对本次就医未提供便利，或所给便利未结合所提供的服务内容。"
     scopeNote := "仅核本款明列的两类对象。其他有无障碍需求者享受便利的依据另查。"
     externalFacts := ["就医者是否为残疾人、是否为老年人，是否为医疗卫生机构的就医场合。",
       "机构是否提供了便利，所给便利与具体服务内容是否相符。"] },
    fun u v => ((u.disabled.or u.older).and (v.medicalInstitution.and v.seeksCare)).and
      (v.helpGiven.and v.suitedToService).not⟩

theorem visit_gap_iff (u : UserFacts) (v : Visit) :
    visitGap.expected u v = .established ↔
      ((u.disabled = .established ∨ u.older = .established) ∧
        (v.medicalInstitution = .established ∧ v.seeksCare = .established)) ∧
      (v.helpGiven = .negated ∨ v.suitedToService = .negated) := by
  simp only [visitGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem visit_gap_excluded (u : UserFacts) (v : Visit) :
    visitGap.expected u v = .negated ↔
      ((u.disabled = .negated ∧ u.older = .negated) ∨
        (v.medicalInstitution = .negated ∨ v.seeksCare = .negated)) ∨
      (v.helpGiven = .established ∧ v.suitedToService = .established) := by
  simp only [visitGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-- 设备按机构检查，服务按其承担的相关事项检查。 -/
@[legal_model] def careGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := careClause.reading.source
     methods := [.literal]
     conclusion := "相关服务机构缺少无障碍设备，或所查应提供的相关服务存在无障碍缺口。"
     scopeNote := "逐项核查生活照料、康复护理等业务。某项业务不适用时仍独立检查机构配备的设备。"
     externalFacts := ["是否为与残疾人、老年人相关的服务机构，是否配备无障碍设备。",
       "所查事项是否属于该机构应提供的相关服务，该事项是否提供了无障碍服务。"] },
    fun agency equipped relevant accessible =>
      agency.and (equipped.not.or (relevant.and accessible.not))⟩

theorem care_gap_iff (a e r s : FactStatus) :
    careGap.expected a e r s = .established ↔
      a = .established ∧ (e = .negated ∨ (r = .established ∧ s = .negated)) := by
  simp only [careGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem care_gap_excluded (a e r s : FactStatus) :
    careGap.expected a e r s = .negated ↔
      a = .negated ∨ (e = .established ∧ (r = .negated ∨ s = .established)) := by
  simp only [careGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem equipment_and_service :
    visitGap.expected ⟨.negated, .established⟩
      ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    careGap.expected .established .established .established .negated = .established ∧
    careGap.expected .established .negated .negated .undetermined = .established ∧
    careGap.expected .established .established .negated .undetermined = .negated ∧
    careGap.expected .established .established .established .undetermined = .undetermined := by
  decide

theorem health_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_029", "2023-06-28", ArticleId.ordinary 44, p⟩
    [medicalClause.reading, careClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

/-! ## 场所辅助与上门收寄的鼓励方向 -/

@[legal_model] structure Support where
  serviceVenue : FactStatus
  suitedToService : FactStatus
  aid : FactStatus
  guidance : FactStatus
  otherAccessibleService : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def encouragedSupport : LegalModel (UserFacts → Support → FactStatus) :=
  ⟨{ source := venueClause.reading.source
     methods := [.literal]
     conclusion := "所查服务场所向本款对象提供与服务内容相符的无障碍服务，符合鼓励方向。"
     scopeNote := "按所查服务判断。不能据本款排除公共服务场所、交通运营单位等另有的义务。"
     externalFacts := ["服务对象是否为残疾人、老年人，场所是否在本款开放列举范围内。",
       "是否结合服务内容，是否提供辅助器具、咨询引导或经确认的其他无障碍服务。"] },
    fun u s => ((u.disabled.or u.older).and (s.serviceVenue.and s.suitedToService)).and
      ((s.aid.or s.guidance).or s.otherAccessibleService)⟩

theorem support_iff (u : UserFacts) (s : Support) :
    encouragedSupport.expected u s = .established ↔
      ((u.disabled = .established ∨ u.older = .established) ∧
        (s.serviceVenue = .established ∧ s.suitedToService = .established)) ∧
      ((s.aid = .established ∨ s.guidance = .established) ∨
        s.otherAccessibleService = .established) := by
  simp only [encouragedSupport, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem support_excluded (u : UserFacts) (s : Support) :
    encouragedSupport.expected u s = .negated ↔
      ((u.disabled = .negated ∧ u.older = .negated) ∨
        (s.serviceVenue = .negated ∨ s.suitedToService = .negated)) ∨
      ((s.aid = .negated ∧ s.guidance = .negated) ∧ s.otherAccessibleService = .negated) := by
  simp only [encouragedSupport, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Pickup where
  postal : FactStatus
  courier : FactStatus
  limitedMobility : FactStatus
  atDoor : FactStatus
  acceptsForSending : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def encouragedPickup : LegalModel (UserFacts → Pickup → FactStatus) :=
  ⟨{ source := collectionClause.reading.source
     methods := [.literal]
     conclusion := "邮政或快递企业为行动不便的残疾人或老年人提供上门收寄，符合本款鼓励方向。"
     scopeNote := "不能由年龄或残疾状况单独推出行动不便。仅投递到家不能证明上门收寄。"
     externalFacts := ["是否为邮政、快递企业，服务对象是否为残疾人、老年人，是否行动不便。",
       "同一次服务是否上门、是否收取拟寄出的邮件或快件。"] },
    fun u x => ((x.postal.or x.courier).and ((u.disabled.or u.older).and x.limitedMobility)).and
      (x.atDoor.and x.acceptsForSending)⟩

theorem pickup_iff (u : UserFacts) (x : Pickup) :
    encouragedPickup.expected u x = .established ↔
      ((x.postal = .established ∨ x.courier = .established) ∧
        ((u.disabled = .established ∨ u.older = .established) ∧ x.limitedMobility = .established)) ∧
      (x.atDoor = .established ∧ x.acceptsForSending = .established) := by
  simp only [encouragedPickup, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem pickup_excluded (u : UserFacts) (x : Pickup) :
    encouragedPickup.expected u x = .negated ↔
      ((x.postal = .negated ∧ x.courier = .negated) ∨
        ((u.disabled = .negated ∧ u.older = .negated) ∨ x.limitedMobility = .negated)) ∨
      (x.atDoor = .negated ∨ x.acceptsForSending = .negated) := by
  simp only [encouragedPickup, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem delivery_is_not_pickup :
    let u : UserFacts := ⟨.negated, .established⟩
    let x : Pickup := ⟨.negated, .established, .established, .established, .negated⟩
    encouragedPickup.expected u x = .negated ∧
    encouragedPickup.expected u { x with acceptsForSending := .established } = .established ∧
    encouragedPickup.expected u { x with
      limitedMobility := .undetermined, acceptsForSending := .established } = .undetermined ∧
    encouragedSupport.expected u
      ⟨.established, .established, .negated, .established, .negated⟩ = .established := by decide

theorem support_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_029", "2023-06-28", ArticleId.ordinary 45, p⟩
    [venueClause.reading, collectionClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

/-! ## 同一携犬场合的两方义务 -/

/-- 所列四项都指同一人实际携带的同一犬，最后一项保留其他依法认定的服务犬。 -/
@[legal_model] structure Encounter where
  disabled : FactStatus
  guideDog : FactStatus
  hearingDog : FactStatus
  assistanceDog : FactStatus
  otherServiceDog : FactStatus
  publicPlace : FactStatus
  transportFacility : FactStatus
  publicVehicle : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Provider where
  managesPlace : FactStatus
  runsFacility : FactStatus
  runsVehicle : FactStatus
  facilitates : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Precautions where
  nationalRules : FactStatus
  visibleIdentification : FactStatus
  necessaryProtection : FactStatus
  deriving Repr, DecidableEq

/-- 单位身份须与所查场合逐项匹配。不能用车辆运营者的身份代替场所经营管理关系。 -/
@[legal_model] def operatorGap : LegalModel (Encounter → Provider → FactStatus) :=
  ⟨{ source := operatorClause.reading.source
     methods := [.literal]
     conclusion := "残疾人携带服务犬时，与所查场合对应的经营管理单位或运营单位未提供便利。"
     scopeNote := "所需便利按具体情形核实。本判断不推出绝对通行、拒绝服务或损害赔偿的结论。"
     externalFacts := ["是否为残疾人，是否携带导盲犬、导听犬、辅助犬或其他服务犬。",
       "涉及的公共场所、交通运输设施或公共交通运输工具，所查单位与各场合的经营管理或运营关系。",
       "就该次携带服务犬是否提供相应便利。"] },
    fun e p => (e.disabled.and
      ((e.guideDog.or e.hearingDog).or (e.assistanceDog.or e.otherServiceDog))).and
      ((((e.publicPlace.and p.managesPlace).or (e.transportFacility.and p.runsFacility)).or
        (e.publicVehicle.and p.runsVehicle)).and p.facilitates.not)⟩

theorem operator_gap_iff (e : Encounter) (p : Provider) :
    operatorGap.expected e p = .established ↔
      (e.disabled = .established ∧
       ((e.guideDog = .established ∨ e.hearingDog = .established) ∨
        (e.assistanceDog = .established ∨ e.otherServiceDog = .established))) ∧
      ((((e.publicPlace = .established ∧ p.managesPlace = .established) ∨
         (e.transportFacility = .established ∧ p.runsFacility = .established)) ∨
         (e.publicVehicle = .established ∧ p.runsVehicle = .established)) ∧
         p.facilitates = .negated) := by
  simp only [operatorGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem operator_gap_excluded (e : Encounter) (p : Provider) :
    operatorGap.expected e p = .negated ↔
      (e.disabled = .negated ∨
       ((e.guideDog = .negated ∧ e.hearingDog = .negated) ∧
        (e.assistanceDog = .negated ∧ e.otherServiceDog = .negated))) ∨
      ((((e.publicPlace = .negated ∨ p.managesPlace = .negated) ∧
         (e.transportFacility = .negated ∨ p.runsFacility = .negated)) ∧
         (e.publicVehicle = .negated ∨ p.runsVehicle = .negated)) ∨
         p.facilitates = .established) := by
  simp only [operatorGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_model] def handlerGap : LegalModel (Encounter → Precautions → FactStatus) :=
  ⟨{ source := handlerClause.reading.source
     methods := [.literal]
     conclusion := "残疾人携服务犬出入公共场所或使用相应交通设施、工具，有一项以上携带义务未满足。"
     scopeNote := "三个方面均要核实，明显识别装备与必要防护不能替代。具体国家规定由外部查明。"
     externalFacts := ["残疾人身份、同一犬的服务犬类别以及本次出入或使用场合。",
       "是否遵守国家有关规定，是否为服务犬佩戴明显识别装备，是否采取必要防护措施。"] },
    fun e c => (e.disabled.and
      ((e.guideDog.or e.hearingDog).or (e.assistanceDog.or e.otherServiceDog))).and
      (((e.publicPlace.or e.transportFacility).or e.publicVehicle).and
        ((c.nationalRules.and c.visibleIdentification).and c.necessaryProtection).not)⟩

theorem handler_gap_iff (e : Encounter) (c : Precautions) :
    handlerGap.expected e c = .established ↔
      (e.disabled = .established ∧
       ((e.guideDog = .established ∨ e.hearingDog = .established) ∨
        (e.assistanceDog = .established ∨ e.otherServiceDog = .established))) ∧
      (((e.publicPlace = .established ∨ e.transportFacility = .established) ∨
         e.publicVehicle = .established) ∧
       ((c.nationalRules = .negated ∨ c.visibleIdentification = .negated) ∨
         c.necessaryProtection = .negated)) := by
  simp only [handlerGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem handler_gap_excluded (e : Encounter) (c : Precautions) :
    handlerGap.expected e c = .negated ↔
      (e.disabled = .negated ∨
       ((e.guideDog = .negated ∧ e.hearingDog = .negated) ∧
        (e.assistanceDog = .negated ∧ e.otherServiceDog = .negated))) ∨
      (((e.publicPlace = .negated ∧ e.transportFacility = .negated) ∧
         e.publicVehicle = .negated) ∨
       ((c.nationalRules = .established ∧ c.visibleIdentification = .established) ∧
         c.necessaryProtection = .established)) := by
  simp only [handlerGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-- 单位缺项可确定本条场合。携带者是否也有缺项，仍须另核其三项措施。 -/
theorem operator_gap_implies_setting (e : Encounter) (p : Provider) (c : Precautions)
    (h : operatorGap.expected e p = .established) :
    ((e.publicPlace = .established ∨ e.transportFacility = .established) ∨
      e.publicVehicle = .established) ∧
    (handlerGap.expected e c = .established ↔
      (c.nationalRules = .negated ∨ c.visibleIdentification = .negated) ∨
        c.necessaryProtection = .negated) := by
  have facts := (operator_gap_iff e p).mp h
  have setting : (e.publicPlace = .established ∨ e.transportFacility = .established) ∨
      e.publicVehicle = .established := by
    rcases facts.2.1 with (place | facility) | vehicle
    · exact Or.inl (Or.inl place.1)
    · exact Or.inl (Or.inr facility.1)
    · exact Or.inr vehicle.1
  refine ⟨setting, ?_⟩
  rw [handler_gap_iff]
  exact ⟨fun hc => hc.2.2, fun hc => ⟨facts.1, setting, hc⟩⟩

theorem hearing_dog_two_duties :
    let e : Encounter :=
      ⟨.established, .negated, .established, .negated, .negated, .negated, .negated, .established⟩
    let p : Provider := ⟨.negated, .negated, .established, .negated⟩
    let c : Precautions := ⟨.established, .negated, .established⟩
    operatorGap.expected e p = .established ∧
    handlerGap.expected e c = .established ∧
    operatorGap.expected e ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    handlerGap.expected e { c with visibleIdentification := .undetermined } = .undetermined ∧
    operatorGap.expected { e with hearingDog := .negated, otherServiceDog := .undetermined } p =
      .undetermined ∧
    handlerGap.expected { e with hearingDog := .negated } c = .negated := by decide

theorem dog_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_029", "2023-06-28", ArticleId.ordinary 46, p⟩
    [operatorClause.reading, handlerClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

end CnLaw.Semantics.Social.AccessibleServices.ServicesAndAssistanceDogs
