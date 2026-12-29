import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Editions
import CnLaw.Kernel.Organization

/-!
# 消费者权益保护法 · 第三方赔偿、追偿与连带责任

2013-10-25 第二次修正，2014-03-15 施行（cn_03_006）。
https://www.samr.gov.cn/zt/ndzt/2019n/bjspjsqjxcjwljxyjsckpxc/zcfg/art/2023/art_5004b2b0f4154c76acfca499fe9c737a.html
第43条按交易场所配对，第44条第1款核验平台信息缺失、更有利承诺履行与事后追偿，第44条第2款核验平台过错，第45条第2、3款区分广告与推荐。
一笔交易、一项行为、一个被审查主体。未查明不等于否定，排除仅限所测路径。
-/
namespace CnLaw.Semantics.ConsumerIntermediaries
open CnLaw CnLaw.Organization

open CnLaw.Semantics.ConsumerProtection.Editions (family)

@[legal_auxiliary "仅为三值析取的通用逻辑等价式"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第43条 · 场所与请求对象不能交叉配对 -/

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 43 "1"
  quotation := "消费者在展销会、租赁柜台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。展销会结束或者柜台租赁期满后，也可以向展销会的举办者、柜台的出租者要求赔偿。展销会的举办者、柜台的出租者赔偿后，有权向销售者或者服务者追偿。"

/-- 每个渠道均须就本笔购物或接受服务核定。付款字段指相应一方已经就此笔
损害作出本条所指赔偿，不把无关付款或未经核实的垫款等同于赔偿。 -/
@[legal_model] structure Venue where
  fairPurchase : FactStatus
  counterPurchase : FactStatus
  rightsHarmed : FactStatus
  fairEnded : FactStatus
  leaseExpired : FactStatus
  organizerPaid : FactStatus
  lessorPaid : FactStatus

/-- 对消费者列示可以请求的对象，对举办者和出租者另查向销售者或服务者追偿。 -/
@[legal_model] structure Claims where
  supplier : FactStatus
  organizer : FactStatus
  lessor : FactStatus
  organizerRecourse : FactStatus
  lessorRecourse : FactStatus
  deriving DecidableEq

@[legal_model] def venueClaims : LegalModel (Venue → Claims) :=
  ⟨{ source := art43p1
     methods := [.literal, .systematic]
     conclusion := "展销会结束和柜台租赁期满分别扩展请求对象，不取代原请求。追偿逐一核对实际赔偿。"
     scopeNote := "只判断请求依据，不预断获偿或重复受偿。末句直接核对本条赔偿，不另设消费者先行索赔顺序。"
     assumptions := ["两个渠道按同一笔交易分别核实，不预设互斥。"]
     externalFacts := ["购物或接受服务的渠道、权益损害、相应结束或期满、各方对该笔损害的赔偿性质及事实。"] },
   fun v =>
     let fair := v.rightsHarmed.and v.fairPurchase
     let counter := v.rightsHarmed.and v.counterPurchase
     ⟨fair.or counter, fair.and v.fairEnded, counter.and v.leaseExpired,
      fair.and v.organizerPaid, counter.and v.lessorPaid⟩⟩

theorem direct_claim_iff (v : Venue) :
    (venueClaims.expected v).supplier = .established ↔
      v.rightsHarmed = .established ∧
        (v.fairPurchase = .established ∨ v.counterPurchase = .established) := by
  simp only [venueClaims, either, FactStatus.and_eq_established_iff, and_or_left]

theorem extra_claims_iff (v : Venue) :
    let c := venueClaims.expected v
    (c.organizer = .established ↔ v.rightsHarmed = .established ∧
      v.fairPurchase = .established ∧ v.fairEnded = .established) ∧
    (c.lessor = .established ↔ v.rightsHarmed = .established ∧
      v.counterPurchase = .established ∧ v.leaseExpired = .established) := by
  simp only [venueClaims, FactStatus.and_eq_established_iff, and_assoc, iff_self, and_self]

theorem recourse_iff (v : Venue) :
    let c := venueClaims.expected v
    (c.organizerRecourse = .established ↔ v.rightsHarmed = .established ∧
      v.fairPurchase = .established ∧ v.organizerPaid = .established) ∧
    (c.lessorRecourse = .established ↔ v.rightsHarmed = .established ∧
      v.counterPurchase = .established ∧ v.lessorPaid = .established) := by
  simp only [venueClaims, FactStatus.and_eq_established_iff, and_assoc, iff_self, and_self]

/-- 新增任一请求对象时，对销售者或服务者的请求仍有依据。 -/
theorem supplier_preserved (v : Venue)
    (h : (venueClaims.expected v).organizer = .established ∨
      (venueClaims.expected v).lessor = .established) :
    (venueClaims.expected v).supplier = .established := by
  rw [direct_claim_iff]
  rcases h with ho | hl
  · obtain ⟨d, f, _⟩ := (extra_claims_iff v).1.mp ho
    exact ⟨d, .inl f⟩
  · obtain ⟨d, c, _⟩ := (extra_claims_iff v).2.mp hl
    exact ⟨d, .inr c⟩

/-- 仅在展销会购买时，柜台租期和出租者赔偿不能替代对应的事实。 -/
theorem fair_only (ended expiry paid other : FactStatus) :
    venueClaims.expected ⟨.established, .negated, .established, ended, expiry, paid, other⟩ =
      ⟨.established, ended, .negated, paid, .negated⟩ := by
  cases ended <;> cases paid <;> rfl

/-! ## 第44条第2款 · 以平台被用于侵害、明知或应知、未采取必要措施为要件 -/

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 44 "2"
  quotation := "网络交易平台提供者明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施的，依法与该销售者或者服务者承担连带责任。"

@[legal_model] def platformJoint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44p2
     methods := [.literal]
     conclusion := "明知和应知任一成立即可满足认知条件，但还须存在利用该平台的侵害且未采取必要措施。"
     scopeNote := "仅核验本款连带责任，不推断第1款提供信息、承诺和追偿路径。"
     externalFacts := ["销售者或服务者利用该平台侵害消费者合法权益、平台明知、应知、已采取必要措施。"] },
   fun breach knew shouldKnow acted =>
     breach.and ((knew.or shouldKnow).and acted.not)⟩

theorem platform_iff (b k s a : FactStatus) :
    platformJoint.expected b k s a = .established ↔
      b = .established ∧ (k = .established ∨ s = .established) ∧ a = .negated := by
  cases a <;> simp [platformJoint, FactStatus.and_eq_established_iff, either, FactStatus.not]

theorem platform_excluded_iff (b k s a : FactStatus) :
    platformJoint.expected b k s a = .negated ↔
      b = .negated ∨ (k = .negated ∧ s = .negated) ∨ a = .established := by
  have hand (u v : FactStatus) : u.and v = .negated ↔ u = .negated ∨ v = .negated := by
    cases u <;> cases v <;> decide
  cases a <;> simp [platformJoint, hand, FactStatus.or_eq_negated_iff, FactStatus.not]

theorem measures_pending (k : FactStatus) :
    platformJoint.expected .established k .established .undetermined = .undetermined := by
  cases k <;> decide

/-! ## 第44条第1款 · 平台不能提供销售者或服务者信息时先行赔偿、承诺履行与追偿 -/

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 44 "1"
  quotation := "消费者通过网络交易平台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式的，消费者也可以向网络交易平台提供者要求赔偿；网络交易平台提供者作出更有利于消费者的承诺的，应当履行承诺。网络交易平台提供者赔偿后，有权向销售者或者服务者追偿。"

/-- 一笔网络交易的权益损害、三项信息提供情况、更有利承诺与平台已赔偿事实。
`canProvide*` 以 established 表示已能提供，negated 表示已经认定不能提供，undetermined 表示尚未查明。 -/
@[legal_model] structure OnlineTransaction where
  rightsHarmed : FactStatus
  canProvideName : FactStatus
  canProvideAddress : FactStatus
  canProvideContact : FactStatus
  favorablePromise : FactStatus
  platformPaid : FactStatus

/-- 对消费者列示可请求的对象，并分列承诺履行与事后追偿的依据。 -/
@[legal_model] structure OnlineClaims where
  supplier : FactStatus
  platformByInfo : FactStatus
  promisePerformance : FactStatus
  platformClaim : FactStatus
  recourse : FactStatus
  deriving DecidableEq

/-- 消费者权益受损后可向销售者或服务者索赔；平台就真实名称、地址、有效联系方式三项中
任一已经认定不能提供的，须向消费者先行赔偿；平台作出更有利于消费者的承诺的，应当履行；
平台依据本款负有赔偿义务并已对本笔损害作出赔偿后，可向销售者或服务者追偿。 -/
@[legal_model] def onlinePlatform : LegalModel (OnlineTransaction → OnlineClaims) :=
  ⟨{ source := art44p1
     methods := [.literal, .systematic]
     conclusion := "权益受损时可向销售者或服务者索赔；真实名称、地址、有效联系方式三项中任一已经认定不能提供，且权益受损，消费者即可向平台要求赔偿；平台作出更有利于消费者的承诺的，应当履行；平台依据本款赔偿后，有权向销售者或服务者追偿。"
     scopeNote := "仅核验本款信息缺失、更有利承诺履行与追偿路径；不与第2款明知或应知的过错连带互相推定，不判断资质审核、惩罚性赔偿及金额。"
     assumptions := ["三项信息提供情况、承诺存续与赔偿性质按同一笔交易分别核实，不预设互斥。"]
     supporting := [
       ⟨art44p2, .relatedProvision, "同条第2款为明知或应知的过错连带路径，与本款信息缺失路径分列，互不推定。"⟩]
     externalFacts := ["消费者经网络交易平台购买商品或接受服务后权益受损、平台对销售者或服务者真实名称/地址/有效联系方式的提供情况、更有利承诺的作出与内容、平台系依据本款对本笔损害作出赔偿。"] },
   fun t =>
     let missing := t.canProvideName.not.or (t.canProvideAddress.not.or t.canProvideContact.not)
     let platformByInfo := t.rightsHarmed.and missing
     let promisePerformance := t.favorablePromise
     let platformClaim := platformByInfo.or promisePerformance
     let recourse := platformClaim.and t.platformPaid
     ⟨t.rightsHarmed, platformByInfo, promisePerformance, platformClaim, recourse⟩⟩

theorem online_supplier_claim_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).supplier = .established ↔ t.rightsHarmed = .established := by
  simp [onlinePlatform]

theorem online_platform_by_info_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformByInfo = .established ↔
      t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated) := by
  simp only [onlinePlatform, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem online_platform_by_info_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformByInfo = .negated ↔
      t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established) := by
  simp only [onlinePlatform, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem online_promise_performance_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).promisePerformance = .established ↔
      t.favorablePromise = .established := by
  simp [onlinePlatform]

theorem online_platform_claim_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformClaim = .established ↔
      (t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated)) ∨
        t.favorablePromise = .established := by
  simp only [onlinePlatform, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem online_platform_claim_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformClaim = .negated ↔
      (t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established)) ∧
      t.favorablePromise = .negated := by
  simp only [onlinePlatform, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem online_recourse_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).recourse = .established ↔
      ((t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated)) ∨
        t.favorablePromise = .established) ∧
      t.platformPaid = .established := by
  simp only [onlinePlatform, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem online_recourse_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).recourse = .negated ↔
      ((t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established)) ∧
        t.favorablePromise = .negated) ∨
      t.platformPaid = .negated := by
  simp only [onlinePlatform, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 仅真实名称一项已经认定不能提供，在权益受损已确认时即足以触发平台先行赔偿。 -/
theorem online_missing_name_triggers (t : OnlineTransaction)
    (h : t.rightsHarmed = .established) (hn : t.canProvideName = .negated) :
    (onlinePlatform.expected t).platformByInfo = .established := by
  rw [online_platform_by_info_iff]
  exact ⟨h, .inl hn⟩

/-- 任一信息要素尚未查明、其余两项已能提供时，先行赔偿路径不得直接认定成立。 -/
theorem online_unknown_info_not_established (t : OnlineTransaction)
    (ha : t.canProvideAddress = .established) (hc : t.canProvideContact = .established)
    (hu : t.canProvideName = .undetermined) :
    (onlinePlatform.expected t).platformByInfo ≠ .established := by
  intro h
  rw [online_platform_by_info_iff] at h
  rcases h with ⟨_, h | h | h⟩ <;> simp [hu, ha, hc] at h

/-- 赔偿依据不成立时，仅凭平台已付款不能取得本款追偿权。 -/
theorem online_recourse_requires_basis (t : OnlineTransaction)
    (hclaim : (onlinePlatform.expected t).platformClaim = .negated) :
    (onlinePlatform.expected t).recourse = .negated := by
  have h : (onlinePlatform.expected t).recourse =
      (onlinePlatform.expected t).platformClaim.and t.platformPaid := by
    simp [onlinePlatform]
  rw [h, hclaim]
  rfl

/-! ## 第45条第2、3款 · 生命健康领域的两种连带责任 -/

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 45 "2"
  quotation := "广告经营者、发布者设计、制作、发布关系消费者生命健康商品或者服务的虚假广告，造成消费者损害的，应当与提供该商品或者服务的经营者承担连带责任。"

@[legal_source] def art45p3 : LawSource.SourceText where
  provision := .fromFamily family .v2013 45 "3"
  quotation := "社会团体或者其他组织、个人在关系消费者生命健康商品或者服务的虚假广告或者其他虚假宣传中向消费者推荐商品或者服务，造成消费者损害的，应当与提供该商品或者服务的经营者承担连带责任。"

/-- 同一宣传及受审查主体。各损害字段包括相应行为和消费者损害的因果联系。
推荐字段要求本款主体在所核的虚假宣传中向消费者推荐该商品或服务。 -/
@[legal_model] structure Promotion where
  lifeOrHealth : FactStatus
  falseAd : FactStatus
  otherFalsePublicity : FactStatus
  adOperatorOrPublisher : FactStatus
  designed : FactStatus
  produced : FactStatus
  published : FactStatus
  adConductCausedLoss : FactStatus
  coveredRecommendation : FactStatus
  recommendationCausedLoss : FactStatus

@[legal_model] def adJoint : LegalModel (Promotion → FactStatus) :=
  ⟨{ source := art45p2
     methods := [.literal]
     conclusion := "广告经营者或发布者有设计、制作、发布之一并造成消费者损害，即可满足本款的行为及因果条件。"
     scopeNote := "仅限关系消费者生命健康的商品或服务的虚假广告，核验与提供者的连带责任。"
     externalFacts := ["商品或服务属性、广告虚假性、主体身份、三类行为及其所致损害。"] },
   fun x => (x.lifeOrHealth.and x.falseAd).and (x.adOperatorOrPublisher.and
     ((x.designed.or (x.produced.or x.published)).and x.adConductCausedLoss))⟩

@[legal_model] def recommendationJoint : LegalModel (Promotion → FactStatus) :=
  ⟨{ source := art45p3
     methods := [.literal]
     conclusion := "推荐还涵盖其他虚假宣传，不能只看是否属于广告，也不以推荐者有广告经营者或发布者身份为限。"
     scopeNote := "社会团体、其他组织或个人向消费者推荐。只核验与商品或服务提供者的本款连带责任。"
     externalFacts := ["生命健康关联、虚假广告或其他虚假宣传、该主体就此所作推荐与相应损害因果。"] },
   fun x => (x.lifeOrHealth.and (x.falseAd.or x.otherFalsePublicity)).and
     (x.coveredRecommendation.and x.recommendationCausedLoss)⟩

theorem ad_iff (x : Promotion) :
    adJoint.expected x = .established ↔
    (x.lifeOrHealth = .established ∧ x.falseAd = .established) ∧
    x.adOperatorOrPublisher = .established ∧
    (x.designed = .established ∨ x.produced = .established ∨ x.published = .established) ∧
    x.adConductCausedLoss = .established := by
  simp only [adJoint, FactStatus.and_eq_established_iff, either]

theorem recommendation_iff (x : Promotion) :
    recommendationJoint.expected x = .established ↔
    (x.lifeOrHealth = .established ∧
      (x.falseAd = .established ∨ x.otherFalsePublicity = .established)) ∧
    x.coveredRecommendation = .established ∧ x.recommendationCausedLoss = .established := by
  simp only [recommendationJoint, FactStatus.and_eq_established_iff, either]

/-- 其他虚假宣传中推荐致损，即使已排除虚假广告也可触发第3款。 -/
theorem other_publicity (x : Promotion) (ha : x.falseAd = .negated)
    (hp : x.otherFalsePublicity = .established) (hh : x.lifeOrHealth = .established)
    (hr : x.coveredRecommendation = .established) :
    adJoint.expected x = .negated ∧
    recommendationJoint.expected x = x.recommendationCausedLoss := by
  cases hd : x.recommendationCausedLoss <;>
    simp [adJoint, recommendationJoint, ha, hp, hh, hr, hd, FactStatus.and, FactStatus.or]

theorem health_exclusion (x : Promotion) (h : x.lifeOrHealth = .negated) :
    adJoint.expected x = .negated ∧ recommendationJoint.expected x = .negated := by
  simp [adJoint, recommendationJoint, h, FactStatus.and]

open FactStatus in
example :
    let v : Venue := ⟨negated, established, established, established, negated, negated, negated⟩
    venueClaims.expected v = ⟨established, negated, negated, negated, negated⟩ ∧
    venueClaims.expected { v with leaseExpired := established } =
      ⟨established, negated, established, negated, negated⟩ ∧
    platformJoint.expected established negated established negated = established ∧
    platformJoint.expected established negated established established = negated := by decide

open FactStatus in
example :
    let x : Promotion := ⟨established, negated, established, negated, negated,
      negated, negated, negated, established, established⟩
    adJoint.expected x = negated ∧ recommendationJoint.expected x = established ∧
    recommendationJoint.expected { x with recommendationCausedLoss := undetermined } =
      undetermined := by decide

open FactStatus in
example :
    let t : OnlineTransaction :=
      ⟨established, negated, established, established, negated, negated⟩
    (onlinePlatform.expected t).supplier = established ∧
    (onlinePlatform.expected t).platformByInfo = established ∧
    (onlinePlatform.expected t).promisePerformance = negated ∧
    (onlinePlatform.expected t).platformClaim = established ∧
    (onlinePlatform.expected t).recourse = negated := by decide

open FactStatus in
example :
    let t : OnlineTransaction :=
      ⟨established, established, established, established, established, established⟩
    (onlinePlatform.expected t).platformByInfo = negated ∧
    (onlinePlatform.expected t).promisePerformance = established ∧
    (onlinePlatform.expected t).platformClaim = established ∧
    (onlinePlatform.expected t).recourse = established := by decide

end CnLaw.Semantics.ConsumerIntermediaries
