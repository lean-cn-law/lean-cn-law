import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! E-Commerce Law art. 38 (adopted 2018-08-31, effective 2019-01-01).
National corpus cn_05_052, S052.i_50 and i_51. Inputs are established findings
for one transaction. Absence of knowledge is a finding, not missing evidence. -/
namespace CnLaw.Semantics.ECommercePlatform
open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_model, legal_non_action] inductive Scope where
  | thirdParty
  | outsideAct
  | sellerRole
  | specialRule
  deriving DecidableEq, Repr

/-- Each finding concerns the particular conduct in its own field. -/
@[legal_model, legal_non_action] inductive Conduct where
  | absent
  | neitherKnewNorShould
  | knew
  | shouldHaveKnown
  deriving DecidableEq, Repr

@[legal_auxiliary "判断平台是否达到知道或应当知道的认知触发条件。"]
def Conduct.notice : Conduct → Bool
  | .knew | .shouldHaveKnown => true
  | _ => false

/-- Causation includes contributing to the same injury with another breach. -/
@[legal_model, legal_non_action] inductive Duty where
  | noBreach
  | breachWithoutCausalHarm
  | breachCausedConsumerHarm
  deriving DecidableEq, Repr

@[legal_model] structure Facts where
  unsafeGoodsOrServices : Conduct
  otherConsumerInfringement : Conduct
  necessaryMeasuresTaken : Bool
  concernsLifeOrHealth : Bool
  qualificationReview : Duty
  safetyProtection : Duty

/-- Grounds under this article only. No allocation of damages. -/
@[legal_model] structure Grounds where
  jointWithMerchant : Bool
  corresponding : Bool
  deriving DecidableEq, Repr

@[legal_model] def assess (s : Scope) (f : Facts) : Option Grounds :=
  match s with
  | .thirdParty => some {
      jointWithMerchant := (f.unsafeGoodsOrServices.notice || f.otherConsumerInfringement.notice)
        && !f.necessaryMeasuresTaken
      corresponding := f.concernsLifeOrHealth &&
        (f.qualificationReview == .breachCausedConsumerHarm ||
         f.safetyProtection == .breachCausedConsumerHarm) }
  | _ => none

theorem excluded_iff (s : Scope) (f : Facts) :
    assess s f = none ↔ s ≠ .thirdParty := by
  cases s <;> simp [assess]

private theorem notice_iff (c : Conduct) :
    c.notice = true ↔ c = .knew ∨ c = .shouldHaveKnown := by
  cases c <;> decide

theorem joint_iff (s : Scope) (f : Facts) :
    (assess s f).map Grounds.jointWithMerchant = some true ↔
      s = .thirdParty ∧
      ((f.unsafeGoodsOrServices = .knew ∨ f.unsafeGoodsOrServices = .shouldHaveKnown) ∨
       (f.otherConsumerInfringement = .knew ∨ f.otherConsumerInfringement = .shouldHaveKnown)) ∧
      f.necessaryMeasuresTaken = false := by
  cases s <;> simp [assess, notice_iff]

theorem corresponding_iff (s : Scope) (f : Facts) :
    (assess s f).map Grounds.corresponding = some true ↔
      s = .thirdParty ∧ f.concernsLifeOrHealth = true ∧
      (f.qualificationReview = .breachCausedConsumerHarm ∨
       f.safetyProtection = .breachCausedConsumerHarm) := by
  cases s <;> simp [assess]

/-- Holding the entire health inquiry fixed, taking necessary measures
removes precisely the first ground, even when both previously applied. -/
theorem measures_preserve_second (f : Facts) (g : Grounds)
    (h : assess .thirdParty f = some g) :
    assess .thirdParty { f with necessaryMeasuresTaken := true } =
      some ⟨false, g.corresponding⟩ := by
  simp [assess] at h
  subst g
  simp [assess]

theorem second_only_iff (f : Facts) :
    assess .thirdParty f = some ⟨false, true⟩ ↔
      ((f.unsafeGoodsOrServices.notice = false ∧ f.otherConsumerInfringement.notice = false) ∨
        f.necessaryMeasuresTaken = true) ∧
      f.concernsLifeOrHealth = true ∧
      (f.qualificationReview = .breachCausedConsumerHarm ∨
       f.safetyProtection = .breachCausedConsumerHarm) := by
  cases h : f.necessaryMeasuresTaken <;> simp [assess, h]

/-- Even fixing a health-related transaction, all four combinations are reachable. -/
theorem independent (joint second : Bool) :
    ∃ f : Facts, f.concernsLifeOrHealth = true ∧
      assess .thirdParty f = some ⟨joint, second⟩ := by
  refine ⟨⟨if joint then .shouldHaveKnown else .neitherKnewNorShould,
    .absent, false, true, .noBreach,
    if second then .breachCausedConsumerHarm else .breachWithoutCausalHarm⟩, rfl, ?_⟩
  cases joint <;> cases second <;> rfl

@[legal_auxiliary "示例事实：普通商品知情未采取措施。"]
private def ordinaryGoods : Facts :=
  ⟨.absent, .knew, false, false, .noBreach, .noBreach⟩

@[legal_auxiliary "示例事实：关系生命健康服务未尽安全保障义务。"]
private def healthService : Facts :=
  ⟨.neitherKnewNorShould, .absent, false, true, .breachCausedConsumerHarm, .noBreach⟩

example : assess .thirdParty ordinaryGoods = some ⟨true, false⟩ := by decide
example : assess .thirdParty healthService = some ⟨false, true⟩ := by decide

@[legal_auxiliary "交互演示打印输出入口，不构成法律规则。"]
def demoOutput : IO Unit := do
  IO.println s!"电子商务法第38条 (连带, 相应) 普通商品 {repr (assess .thirdParty ordinaryGoods)}"
  IO.println s!"电子商务法第38条 (连带, 相应) 健康服务 {repr (assess .thirdParty healthService)}"

/-! ## 法源—解释绑定与 NormVerify 逐条核验投影（第 38 条） -/

@[legal_model] def assessRule : LegalModel (Scope → Facts → Option Grounds) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "平台内经营者涉侵害消费者安全或权益且平台知道或应知未采取必要措施的承担连带责任；涉及生命健康未尽审核或安全保障义务致损的承担相应责任。"
    "限电子商务法第38条两款责任成立基础，不作赔偿数额分配。"
    assess
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
        "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。")
        "第38条第2款关系消费者生命健康的相应责任。"
    ])

@[legal_model] def scopeCoverageModel : LegalModel (List Scope) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "区分平台内经营者第三方交易适用域与本条范围外情形。"
    "覆盖 Scope 全部构造子法源映射。"
    [.thirdParty, .outsideAct, .sellerRole, .specialRule]

@[legal_model] def scopeCoverageMapping : EnumerationMapping scopeCoverageModel :=
  scopeCoverageModel.mapAtoms
    [("平台内经营者", .thirdParty),
     ("不符合保障人身、财产安全的要求", .outsideAct),
     ("电子商务平台经营者", .sellerRole),
     ("依法", .specialRule)]

@[legal_model] def conductCoverageModel : LegalModel (List Conduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "区分平台知道、应当知道、非明知应知及无侵害行为四类认知事实。"
    "覆盖 Conduct 全部构造子法源映射。"
    [.absent, .neitherKnewNorShould, .knew, .shouldHaveKnown]

@[legal_model] def conductCoverageMapping : EnumerationMapping conductCoverageModel :=
  conductCoverageModel.mapAtoms
    [("侵害消费者合法权益行为", .absent),
     ("或者", .neitherKnewNorShould),
     ("知道", .knew),
     ("应当知道", .shouldHaveKnown)]

@[legal_model] def dutyCoverageModel : LegalModel (List Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
    "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。").literalModel
    "区分未违反义务、违反未致损与违反致消费者损害三类义务状态。"
    "覆盖 Duty 全部构造子法源映射。"
    [.noBreach, .breachWithoutCausalHarm, .breachCausedConsumerHarm]

@[legal_model] def dutyCoverageMapping : EnumerationMapping dutyCoverageModel :=
  dutyCoverageModel.mapAtoms
    [("审核义务", .noBreach),
     ("安全保障义务", .breachWithoutCausalHarm),
     ("造成消费者损害", .breachCausedConsumerHarm)]

/-- 第38条两款平台责任逐条对照投影。 -/
@[legal_model, legal_non_action] inductive Art38PlatformLiability where
  | jointLiabilityWithMerchant
  | correspondingHealthLiability
  deriving DecidableEq, Repr

@[legal_model] def art38p1Scope : LegalModel (List Art38PlatformLiability) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "平台知道或应当知道平台内经营者涉安全或权益侵害未采取必要措施的承担连带责任。"
    "对应第38条第1款。"
    [.jointLiabilityWithMerchant]

@[legal_model] def art38p1Mapping : EnumerationMapping art38p1Scope :=
  art38p1Scope.mapSingleExplicit "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任"
  [.jointLiabilityWithMerchant]

@[norm_projection] def art38p1Projection : EnumerationProjection art38p1Scope :=
  art38p1Mapping.statement .duty "电子商务平台经营者"
    (decode := art38p1Mapping.decodeWrapped "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，")
    (prerequisites := ["知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为", "未采取必要措施"])

@[legal_model] def art38p2Scope : LegalModel (List Art38PlatformLiability) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
    "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。").literalModel
    "对关系消费者生命健康的商品或者服务，平台未尽资质审核或安全保障义务致损的依法承担相应责任。"
    "对应第38条第2款。"
    [.correspondingHealthLiability]

@[legal_model] def art38p2Mapping : EnumerationMapping art38p2Scope :=
  art38p2Scope.mapSingleExplicit "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任"
  [.correspondingHealthLiability]

@[norm_projection] def art38p2Projection : EnumerationProjection art38p2Scope :=
  art38p2Mapping.statement .duty "电子商务平台经营者"
    (decode := art38p2Mapping.decodeWrapped "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，")
    (prerequisites := ["对关系消费者生命健康的商品或者服务", "对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务", "造成消费者损害"])

end CnLaw.Semantics.ECommercePlatform
