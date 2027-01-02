import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村土地承包争议解决与法律责任

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第四章与第五章。

## 覆盖条号

- 建模：第 56、57、58、59、60、61 条，以及第 63 条第二款（7 条，各款均进入判断）。
- 第 55 条为争议解决途径的宣示（declarative）；第 62 条、第 65 条为刑事责任、处分等
  外部法律效果（external）；第 68、69 条为地方立法与成员身份确认标准的授权（delegation）；
  第 70 条为施行日期（declarative），均只登记法源，不构造可判定谓词。
- 第 63 条第一款行政处罚属 external，不构造谓词；第二款发包方的制止与赔偿请求权属民事
  救济，单独建模。
- 第 64 条已在 `TransferRemedies.lean` 建模，本模块不重复。

## 建模口径

- 第 56 条：任何组织和个人侵害土地承包经营权、土地经营权的，应当承担民事责任。
- 第 57 条：发包方有八类行为之一的，应当承担停止侵害、排除妨碍、消除危险、返还财产、
  恢复原状、赔偿损失等民事责任；第六至八项依原文保留，第八项为兜底。
- 第 58 条：承包合同中违背承包方意愿或者违反法律、行政法规有关不得收回、调整承包地等
  强制性规定的约定无效。
- 第 59 条：当事人一方不履行合同义务或者履行义务不符合约定的，应当依法承担违约责任。
- 第 60 条：任何组织和个人强迫进行土地承包经营权互换、转让或者土地经营权流转的，
  该互换、转让或者流转无效。
- 第 61 条：任何组织和个人擅自截留、扣缴土地承包经营权互换、转让或者土地经营权流转
  收益的，应当退还。
- 第 63 条第二款：承包方给承包地造成永久性损害的，发包方有权制止，并有权要求赔偿
  由此造成的损失。

## 规范空白（interpretiveGap，非立法缺陷）

- 第 56 条民事责任的归责原则、责任形式与损失计算未由本条明确。
- 第 57 条"等民事责任"的兜底范围、各项责任是否可以并用未由本条明确。
- 第 58 条"违背承包方意愿"的认定标准与"法律、行政法规有关不得收回、调整承包地等
  强制性规定"的规范范围未由本条逐一列举。
- 第 59 条违约责任的归责原则、违约金调整与损失赔偿范围转致合同法（现为民法典合同编）。
- 第 60 条"强迫"的认定标准、无效后的返还与折价补偿未由本条明确。
- 第 61 条"擅自"的认定标准、退还范围与已将其流转收益无法返还时的处理未由本条明确。
- 第 63 条第二款"永久性损害"的认定标准与赔偿数额的计算未由本条明确。

第 55 条的协商、调解、仲裁、诉讼途径属救济途径宣示，第 62、65 条的刑事责任、行政处分
属外部法域与有权机关裁量，第 68、69 条属授权规范，第 70 条属施行日期，均不作缺陷登记。
全模块未登记 legislativeDefect，未发现条文自相矛盾意义上的缺陷。
零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.DisputeLiability

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art55p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 55, "1"⟩
  quotation := "因土地承包经营发生纠纷的，双方当事人可以通过协商解决，也可以请求村民委员会、乡（镇）人民政府等调解解决。"

@[legal_source] def art55p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 55, "2"⟩
  quotation := "当事人不愿协商、调解或者协商、调解不成的，可以向农村土地承包仲裁机构申请仲裁，也可以直接向人民法院起诉。"

@[legal_source] def art56Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 56, "1"⟩
  quotation := "任何组织和个人侵害土地承包经营权、土地经营权的，应当承担民事责任。"

@[legal_source] def art57Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 57, "1"⟩
  quotation := "发包方有下列行为之一的，应当承担停止侵害、排除妨碍、消除危险、返还财产、恢复原状、赔偿损失等民事责任：\n（一）干涉承包方依法享有的生产经营自主权；\n（二）违反本法规定收回、调整承包地；\n（三）强迫或者阻碍承包方进行土地承包经营权的互换、转让或者土地经营权流转；\n（四）假借少数服从多数强迫承包方放弃或者变更土地承包经营权；\n（五）以划分“口粮田”和“责任田”等为由收回承包地搞招标承包；\n（六）将承包地收回抵顶欠款；\n（七）剥夺、侵害妇女依法享有的土地承包经营权；\n（八）其他侵害土地承包经营权的行为。"

@[legal_source] def art58Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 58, "1"⟩
  quotation := "承包合同中违背承包方意愿或者违反法律、行政法规有关不得收回、调整承包地等强制性规定的约定无效。"

@[legal_source] def art59Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 59, "1"⟩
  quotation := "当事人一方不履行合同义务或者履行义务不符合约定的，应当依法承担违约责任。"

@[legal_source] def art60Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 60, "1"⟩
  quotation := "任何组织和个人强迫进行土地承包经营权互换、转让或者土地经营权流转的，该互换、转让或者流转无效。"

@[legal_source] def art61Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 61, "1"⟩
  quotation := "任何组织和个人擅自截留、扣缴土地承包经营权互换、转让或者土地经营权流转收益的，应当退还。"

@[legal_source] def art62Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 62, "1"⟩
  quotation := "违反土地管理法规，非法征收、征用、占用土地或者贪污、挪用土地征收、征用补偿费用，构成犯罪的，依法追究刑事责任；造成他人损害的，应当承担损害赔偿等责任。"

@[legal_source] def art63p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 63, "1"⟩
  quotation := "承包方、土地经营权人违法将承包地用于非农建设的，由县级以上地方人民政府有关主管部门依法予以处罚。"

@[legal_source] def art63p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 63, "2"⟩
  quotation := "承包方给承包地造成永久性损害的，发包方有权制止，并有权要求赔偿由此造成的损失。"

@[legal_source] def art65Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 65, "1"⟩
  quotation := "国家机关及其工作人员有利用职权干涉农村土地承包经营，变更、解除承包经营合同，干涉承包经营当事人依法享有的生产经营自主权，强迫、阻碍承包经营当事人进行土地承包经营权互换、转让或者土地经营权流转等侵害土地承包经营权、土地经营权的行为，给承包经营当事人造成损失的，应当承担损害赔偿等责任；情节严重的，由上级机关或者所在单位给予直接责任人员处分；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art68Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 68, "1"⟩
  quotation := "各省、自治区、直辖市人民代表大会常务委员会可以根据本法，结合本行政区域的实际情况，制定实施办法。"

@[legal_source] def art69Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 69, "1"⟩
  quotation := "确认农村集体经济组织成员身份的原则、程序等，由法律、法规规定。"

@[legal_source] def art70Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 70, "1"⟩
  quotation := "本法自2003年3月1日起施行。"

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑强 Kleene 合取与左侧否定的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_left_negated (a : FactStatus) : FactStatus.and .negated a = .negated := rfl

@[legal_auxiliary "三值逻辑强 Kleene 合取与右侧否定的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_right_negated (a : FactStatus) : FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑强 Kleene 析取与成立的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_or_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_not_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 56 条 侵害土地承包经营权、土地经营权的民事责任 -/

/-- 第五十六条保护的两类权利。 -/
@[legal_auxiliary "第五十六条受保护权利（土地承包经营权、土地经营权）的分类标签"]
inductive InfringedRight where
  | contractRight
  | managementRight
  deriving DecidableEq, Repr

/-- 土地承包经营权与土地经营权均受第五十六条保护。 -/
@[legal_model] def art56RightProtected : InfringedRight → Bool
  | .contractRight => true
  | .managementRight => true

/-- 第五十六条：任何组织和个人侵害两类权利之一的，承担民事责任。 -/
@[legal_model] def art56CivilLiability
    (infringer infringement : FactStatus) : FactStatus :=
  infringer.and infringement

@[legal_model] def art56Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art56Text, methods := [.literal]
     conclusion := "任何组织和个人侵害土地承包经营权、土地经营权的，应当承担民事责任；侵害主体与侵害事实同时成立时民事责任成立。"
     scopeNote := "只判侵害主体、侵害事实与民事责任的关系；归责原则、责任形式与损失计算不在本条明文（interpretiveGap）。"
     externalFacts := ["侵害主体是否为任何组织或个人", "是否存在侵害土地承包经营权或者土地经营权的事实"] },
   art56CivilLiability⟩

theorem art56RightProtected_all (r : InfringedRight) :
    art56RightProtected r = true := by
  cases r <;> rfl

theorem art56CivilLiability_iff (infringer infringement : FactStatus) :
    art56CivilLiability infringer infringement = .established ↔
      infringer = .established ∧ infringement = .established := by
  simp [art56CivilLiability, FactStatus.and_eq_established_iff]

/-- 不存在侵害事实的，不发生第五十六条的民事责任。 -/
theorem art56_no_infringement_no_liability (infringer : FactStatus) :
    art56CivilLiability infringer .negated = .negated := by
  simp [art56CivilLiability, fs_and_right_negated]

/-! ## 第 57 条 发包方八类侵权行为与民事责任 -/

/-- 第五十七条列举的发包方八类行为，顺序与原文一致。 -/
@[legal_auxiliary "第五十七条发包方侵权行为（八类，含兜底）的分类标签"]
inductive AwardeeViolation where
  | interfereAutonomy
  | unlawfulTakeBackOrAdjust
  | forceOrObstructTransfer
  | falseMajorityCoerce
  | divideLandTakeBackForBid
  | takeBackOffsetDebt
  | depriveWomanRight
  | otherInfringement
  deriving DecidableEq, Repr

/-- 第五十七条八类行为的清单。 -/
@[legal_model] def art57ViolationList : List AwardeeViolation :=
  [.interfereAutonomy, .unlawfulTakeBackOrAdjust, .forceOrObstructTransfer,
   .falseMajorityCoerce, .divideLandTakeBackForBid, .takeBackOffsetDebt,
   .depriveWomanRight, .otherInfringement]

/-- 某行为是否属于第五十七条列举的八类行为。 -/
@[legal_model] def art57ViolationListed (v : AwardeeViolation) : Bool :=
  decide (v ∈ art57ViolationList)

/-- 第五十七条列举的民事责任形式。 -/
@[legal_auxiliary "第五十七条民事责任形式（停止侵害、排除妨碍、消除危险、返还财产、恢复原状、赔偿损失）的分类标签"]
inductive CivilRemedy where
  | stopInfringement
  | removeObstruction
  | eliminateDanger
  | returnProperty
  | restoreOriginal
  | compensateLoss
  deriving DecidableEq, Repr

/-- 第五十七条民事责任形式清单，顺序与原文一致。 -/
@[legal_model] def art57Remedies : List CivilRemedy :=
  [.stopInfringement, .removeObstruction, .eliminateDanger,
   .returnProperty, .restoreOriginal, .compensateLoss]

/-- 某项民事责任形式是否属于第五十七条列举的民事责任。 -/
@[legal_model] def art57RemedyAvailable (r : CivilRemedy) : Bool :=
  decide (r ∈ art57Remedies)

/-- 第五十七条：发包方有八类行为之一的，承担民事责任。 -/
@[legal_model] def art57Liability
    (awardee violation : FactStatus) : FactStatus :=
  awardee.and violation

@[legal_model] def art57Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art57Text, methods := [.literal]
     conclusion := "发包方有第五十七条列举的八类行为之一的，应当承担停止侵害、排除妨碍、消除危险、返还财产、恢复原状、赔偿损失等民事责任；发包方与行为要件同时成立时民事责任成立。"
     scopeNote := "只判发包方身份、八类行为与民事责任的关系及责任形式清单；'等民事责任'的兜底范围与各项责任是否可以并用不在本条明文（interpretiveGap）。第八项为兜底条款，保留其独立地位。"
     externalFacts := ["是否为本发包方", "是否存在第五十七条列举的干涉自主权、违法收回调整、强迫或阻碍流转、假借多数强迫、收回搞招标承包、收回抵顶欠款、剥夺侵害妇女权利或者其他侵害行为"] },
   art57Liability⟩

theorem art57ViolationList_length : art57ViolationList.length = 8 := rfl

theorem art57ViolationList_nodup : art57ViolationList.Nodup := by decide

theorem art57ViolationListed_iff (v : AwardeeViolation) :
    art57ViolationListed v = true ↔ v ∈ art57ViolationList := by
  simp [art57ViolationListed]

theorem art57Remedies_length : art57Remedies.length = 6 := rfl

theorem art57Remedies_nodup : art57Remedies.Nodup := by decide

theorem art57RemedyAvailable_iff (r : CivilRemedy) :
    art57RemedyAvailable r = true ↔ r ∈ art57Remedies := by
  simp [art57RemedyAvailable]

theorem art57Liability_iff (awardee violation : FactStatus) :
    art57Liability awardee violation = .established ↔
      awardee = .established ∧ violation = .established := by
  simp [art57Liability, FactStatus.and_eq_established_iff]

/-- 不存在第五十七条列举的侵权行为的，不发生该条的民事责任。 -/
theorem art57_no_violation_no_liability (awardee : FactStatus) :
    art57Liability awardee .negated = .negated := by
  simp [art57Liability, fs_and_right_negated]

/-! ## 第 58 条 违背意愿或者违反强制性规定的约定无效 -/

/-- 第五十八条：违背承包方意愿或者违反不得收回、调整承包地等强制性规定的约定无效。 -/
@[legal_model] def art58ClauseInvalid
    (againstWill mandatoryViolation : FactStatus) : FactStatus :=
  againstWill.or mandatoryViolation

@[legal_model] def art58Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art58Text, methods := [.literal]
     conclusion := "承包合同中违背承包方意愿或者违反法律、行政法规有关不得收回、调整承包地等强制性规定的约定无效；违背意愿与违反强制性规定两项中任一项成立，约定即无效。"
     scopeNote := "只判约定无效的两项要件，两项为或关系；'违背承包方意愿'的认定标准与强制性规定的规范范围不在本条逐一列明（interpretiveGap）。"
     externalFacts := ["约定是否违背承包方意愿", "约定是否违反法律、行政法规有关不得收回、调整承包地等强制性规定"] },
   art58ClauseInvalid⟩

theorem art58ClauseInvalid_iff (againstWill mandatoryViolation : FactStatus) :
    art58ClauseInvalid againstWill mandatoryViolation = .established ↔
      againstWill = .established ∨ mandatoryViolation = .established := by
  simp [art58ClauseInvalid, fs_or_established_iff]

/-- 违背承包方意愿的约定，即使未违反强制性规定也无效。 -/
theorem art58_against_will_invalid :
    art58ClauseInvalid .established .negated = .established := by decide

/-- 违反不得收回、调整承包地等强制性规定的约定，即使不违背意愿也无效。 -/
theorem art58_mandatory_violation_invalid :
    art58ClauseInvalid .negated .established = .established := by decide

/-- 既不违背意愿也不违反强制性规定的约定，不落入第五十八条的无效。 -/
theorem art58_neither_invalid :
    art58ClauseInvalid .negated .negated = .negated := by decide

/-! ## 第 59 条 不履行或者履行不符合约定的违约责任 -/

/-- 第五十九条：不履行合同义务或者履行义务不符合约定的，承担违约责任。 -/
@[legal_model] def art59Breach
    (nonPerformance nonConforming : FactStatus) : FactStatus :=
  nonPerformance.or nonConforming

@[legal_model] def art59Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art59Text, methods := [.literal]
     conclusion := "当事人一方不履行合同义务或者履行义务不符合约定的，应当依法承担违约责任；不履行与履行不符合约定两项中任一项成立，违约责任即成立。"
     scopeNote := "只判违约责任的触发要件，两项为或关系：第一项为积极事实'是否不履行合同义务'，第二项为积极事实'履行义务是否不符合约定'（非'是否符合约定'）；两项参数与外部事实同向，适当履行即两项均被否定。归责原则、违约金调整与损失赔偿范围转致合同法（现为民法典合同编），不在本条明文（interpretiveGap）。"
     externalFacts := ["当事人一方是否不履行合同义务", "当事人一方履行义务是否不符合约定"] },
   art59Breach⟩

theorem art59Breach_iff (nonPerformance nonConforming : FactStatus) :
    art59Breach nonPerformance nonConforming = .established ↔
      nonPerformance = .established ∨ nonConforming = .established := by
  simp [art59Breach, fs_or_established_iff]

/-- 不履行合同义务的，承担第五十九条的违约责任。 -/
theorem art59_nonperformance_breach :
    art59Breach .established .negated = .established := by decide

/-- 履行义务不符合约定的，承担第五十九条的违约责任。 -/
theorem art59_nonconforming_breach :
    art59Breach .negated .established = .established := by decide

/-- 全面适当履行（不履行被否定、履行不符合约定亦被否定）的，不落入第五十九条的违约责任。 -/
theorem art59_full_performance_no_breach :
    art59Breach .negated .negated = .negated := by decide

/-! ## 第 60 条 强迫互换、转让或者流转的无效 -/

/-- 第六十条涉及的被强迫行为。 -/
@[legal_auxiliary "第六十条被强迫行为（互换、转让、土地经营权流转）的分类标签"]
inductive ForcedTransaction where
  | exchange
  | transfer
  | managementRightTransfer
  deriving DecidableEq, Repr

/-- 互换、转让、土地经营权流转均在第六十条的无效范围之内。 -/
@[legal_model] def art60ActCovered : ForcedTransaction → Bool
  | .exchange => true
  | .transfer => true
  | .managementRightTransfer => true

/-- 第六十条：任何组织和个人强迫进行互换、转让或者流转的，该行为无效。 -/
@[legal_model] def art60ForcedInvalid
    (actor force : FactStatus) (_act : ForcedTransaction) : FactStatus :=
  actor.and force

@[legal_model] def art60Binding : LegalModel
    (FactStatus → FactStatus → ForcedTransaction → FactStatus) :=
  ⟨{ source := art60Text, methods := [.literal]
     conclusion := "任何组织和个人强迫进行土地承包经营权互换、转让或者土地经营权流转的，该互换、转让或者流转无效；强迫主体与强迫事实同时成立时，被强迫的互换、转让或者流转无效。"
     scopeNote := "只判强迫主体、强迫事实与无效的关系；'强迫'的认定标准、无效后的返还与折价补偿不在本条明文（interpretiveGap）。"
     externalFacts := ["是否为任何组织或个人", "是否存在强迫进行互换、转让或者土地经营权流转的事实", "被强迫的行为属于互换、转让还是土地经营权流转"] },
   art60ForcedInvalid⟩

theorem art60ActCovered_all (a : ForcedTransaction) :
    art60ActCovered a = true := by
  cases a <;> rfl

theorem art60ForcedInvalid_iff
    (actor force : FactStatus) (act : ForcedTransaction) :
    art60ForcedInvalid actor force act = .established ↔
      actor = .established ∧ force = .established := by
  simp [art60ForcedInvalid, FactStatus.and_eq_established_iff]

/-- 不存在强迫事实的，不落入第六十条的无效。 -/
theorem art60_no_force_no_invalidity
    (actor : FactStatus) (act : ForcedTransaction) :
    art60ForcedInvalid actor .negated act = .negated := by
  simp [art60ForcedInvalid, fs_and_right_negated]

/-- 强迫进行土地承包经营权互换的，该互换无效。 -/
theorem art60_forced_exchange_invalid :
    art60ForcedInvalid .established .established .exchange = .established := by decide

/-! ## 第 61 条 擅自截留、扣缴流转收益的退还义务 -/

/-- 第六十一条涉及的流转收益种类。 -/
@[legal_auxiliary "第六十一条流转收益（互换、转让、土地经营权流转收益）的分类标签"]
inductive ProceedsSource where
  | exchange
  | transfer
  | managementRightTransfer
  deriving DecidableEq, Repr

/-- 互换、转让、土地经营权流转的收益均在第六十一条范围之内。 -/
@[legal_model] def art61ProceedsCovered : ProceedsSource → Bool
  | .exchange => true
  | .transfer => true
  | .managementRightTransfer => true

/-- 第六十一条：任何组织和个人擅自截留、扣缴流转收益的，应当退还。 -/
@[legal_model] def art61ReturnDue
    (actor unauthorized interception : FactStatus) : FactStatus :=
  actor.and (unauthorized.and interception)

@[legal_model] def art61Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art61Text, methods := [.literal]
     conclusion := "任何组织和个人擅自截留、扣缴土地承包经营权互换、转让或者土地经营权流转收益的，应当退还；主体、擅自与截留扣缴事实三项同时成立时退还义务成立。"
     scopeNote := "只判退还义务的三项要件；'擅自'的认定标准、退还范围与无法返还时的处理不在本条明文（interpretiveGap）。"
     externalFacts := ["是否为任何组织或个人", "行为是否未经授权（擅自）", "是否存在截留、扣缴互换、转让或者土地经营权流转收益的事实"] },
   art61ReturnDue⟩

theorem art61ProceedsCovered_all (p : ProceedsSource) :
    art61ProceedsCovered p = true := by
  cases p <;> rfl

theorem art61ReturnDue_iff
    (actor unauthorized interception : FactStatus) :
    art61ReturnDue actor unauthorized interception = .established ↔
      actor = .established ∧ unauthorized = .established ∧
        interception = .established := by
  simp [art61ReturnDue, FactStatus.and_eq_established_iff]

/-- 不存在截留、扣缴事实的，不发生第六十一条的退还义务。 -/
theorem art61_no_interception_no_return
    (actor unauthorized : FactStatus) :
    art61ReturnDue actor unauthorized .negated = .negated := by
  simp [art61ReturnDue, fs_and_right_negated]

/-- 非擅自的截留、扣缴，不落入第六十一条的退还义务。 -/
theorem art61_unauthorized_required
    (actor interception : FactStatus) :
    art61ReturnDue actor .negated interception = .negated := by
  simp [art61ReturnDue, fs_and_left_negated, fs_and_right_negated]

/-! ## 第 63 条第二款 承包方造成永久性损害的制止与赔偿 -/

/-- 第六十三条第二款：承包方给承包地造成永久性损害的，发包方有权制止。
发包方资格与永久性损害两项同时成立时，制止权成立。 -/
@[legal_model] def art63p2StopRight
    (awardee permanentDamage : FactStatus) : FactStatus :=
  awardee.and permanentDamage

/-- 第六十三条第二款：承包方给承包地造成永久性损害的，发包方有权要求赔偿由此造成的损失。
发包方资格、永久性损害与由此造成的损失三项同时成立时，损害赔偿请求权成立。 -/
@[legal_model] def art63p2CompensationRight
    (awardee permanentDamage loss : FactStatus) : FactStatus :=
  awardee.and (permanentDamage.and loss)

@[legal_model] def art63p2StopBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art63p2Text, methods := [.literal]
     conclusion := "承包方给承包地造成永久性损害的，发包方有权制止；本发包方主体资格与永久性损害事实两项同时成立时，发包方的制止权成立，非发包方第三人不享有本条制止权。"
     scopeNote := "只判发包方制止权：要件为本发包方资格与承包方给承包地造成永久性损害两项，二者合取；'永久性损害'的认定标准不在本条明文（interpretiveGap）。第一款针对违法非农建设的行政处罚属外部行政裁量，本模块不构造谓词。"
     externalFacts := ["是否为本发包方", "承包方是否给承包地造成永久性损害"] },
   art63p2StopRight⟩

@[legal_model] def art63p2CompensationBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art63p2Text, methods := [.literal]
     conclusion := "承包方给承包地造成永久性损害的，发包方有权要求赔偿由此造成的损失；本发包方主体资格、承包方造成永久性损害、由此造成损失三项同时成立时，发包方的损害赔偿请求权成立，非发包方第三人或者未造成损失的不成立。"
     scopeNote := "只判发包方损害赔偿请求权：要件为本发包方资格、承包方给承包地造成永久性损害、由此造成损失三项，合取；'永久性损害'的认定标准与赔偿数额的计算不在本条明文（interpretiveGap），损失的范围与数额作为损失是否存在的核定内容，不改变本判断的三项要件结构。"
     externalFacts := ["是否为本发包方", "承包方是否给承包地造成永久性损害", "是否由此造成损失（损失的范围与数额）"] },
   art63p2CompensationRight⟩

theorem art63p2StopRight_iff (awardee permanentDamage : FactStatus) :
    art63p2StopRight awardee permanentDamage = .established ↔
      awardee = .established ∧ permanentDamage = .established := by
  simp [art63p2StopRight, FactStatus.and_eq_established_iff]

theorem art63p2CompensationRight_iff (awardee permanentDamage loss : FactStatus) :
    art63p2CompensationRight awardee permanentDamage loss = .established ↔
      awardee = .established ∧ permanentDamage = .established ∧ loss = .established := by
  simp [art63p2CompensationRight, FactStatus.and_eq_established_iff]

/-- 未造成永久性损害的，发包方不享有第六十三条第二款的制止与赔偿请求权。 -/
theorem art63p2_no_damage_no_remedy (awardee loss : FactStatus) :
    art63p2StopRight awardee .negated = .negated ∧
      art63p2CompensationRight awardee .negated loss = .negated := by
  cases awardee <;> cases loss <;> decide

/-- 非发包方第三人即使面对永久性损害，也不享有第六十三条第二款的制止权与赔偿请求权。 -/
theorem art63p2_non_awardee_no_remedy (permanentDamage loss : FactStatus) :
    art63p2StopRight .negated permanentDamage = .negated ∧
      art63p2CompensationRight .negated permanentDamage loss = .negated := by
  cases permanentDamage <;> cases loss <;> decide

/-- 承包方造成永久性损害且由此造成损失的，发包方同时享有制止权与损害赔偿请求权。 -/
theorem art63p2_permanent_damage_remedies :
    art63p2StopRight .established .established = .established ∧
      art63p2CompensationRight .established .established .established = .established := by decide

/-- 有永久性损害但未由此造成损失的，发包方仍有权制止，但损害赔偿请求权不成立。 -/
theorem art63p2_damage_without_loss_stop_only :
    art63p2StopRight .established .established = .established ∧
      art63p2CompensationRight .established .established .negated = .negated := by decide

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (art56RightProtected, art56CivilLiability,
   art57ViolationList, art57ViolationListed, art57Remedies, art57RemedyAvailable,
   art57Liability,
   art58ClauseInvalid, art59Breach,
   art60ActCovered, art60ForcedInvalid,
   art61ProceedsCovered, art61ReturnDue,
   art63p2StopRight, art63p2CompensationRight)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art56Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art55p1Text, .relatedProvision, "第五十五条第一款规定土地承包经营纠纷的协商与调解途径。"⟩,
         ⟨art55p2Text, .relatedProvision, "第五十五条第二款规定仲裁与诉讼途径。"⟩,
         ⟨art57Text, .relatedProvision, "第五十七条列举发包方八类侵权行为及民事责任形式。"⟩,
         ⟨art58Text, .relatedProvision, "第五十八条规定违背承包方意愿或者违反强制性规定的约定无效。"⟩,
         ⟨art59Text, .relatedProvision, "第五十九条规定不履行或者履行不符合约定的违约责任。"⟩,
         ⟨art60Text, .relatedProvision, "第六十条规定强迫互换、转让或者流转的无效。"⟩,
         ⟨art61Text, .relatedProvision, "第六十一条规定擅自截留、扣缴流转收益的退还义务。"⟩,
         ⟨art62Text, .relatedProvision, "第六十二条规定非法征收征用占用与贪污挪用补偿费用的外部法律责任。"⟩,
         ⟨art63p1Text, .relatedProvision, "第六十三条第一款规定违法将承包地用于非农建设的行政处罚。"⟩,
         ⟨art63p2Text, .relatedProvision, "第六十三条第二款规定承包方造成永久性损害时发包方的制止与赔偿请求权。"⟩,
         ⟨art65Text, .relatedProvision, "第六十五条规定国家机关及其工作人员职权侵害的赔偿、处分与刑事责任。"⟩,
         ⟨art68Text, .relatedProvision, "第六十八条授权省级人大常委会制定实施办法。"⟩,
         ⟨art69Text, .relatedProvision, "第六十九条规定成员身份确认的原则、程序由法律、法规规定。"⟩,
         ⟨art70Text, .relatedProvision, "第七十条规定本法自2003年3月1日起施行。"⟩]
      conclusion := "本模块核验农村土地承包法第四章与第五章第 56 至 61 条及第 63 条第二款：任何组织和个人侵害土地承包经营权、土地经营权的，承担民事责任；发包方有干涉生产经营自主权、违法收回调整承包地、强迫或阻碍互换转让流转、假借少数服从多数强迫放弃或变更承包经营权、以划分口粮田责任田等为由收回承包地搞招标承包、收回承包地抵顶欠款、剥夺侵害妇女承包经营权及其他侵害行为八类之一的，承担停止侵害、排除妨碍、消除危险、返还财产、恢复原状、赔偿损失等民事责任。承包合同中违背承包方意愿或者违反法律、行政法规有关不得收回、调整承包地等强制性规定的约定无效；一方不履行合同义务或者履行义务不符合约定的，依法承担违约责任；任何组织和个人强迫进行土地承包经营权互换、转让或者土地经营权流转的，该互换、转让或者流转无效；擅自截留、扣缴互换、转让或者土地经营权流转收益的，应当退还。承包方给承包地造成永久性损害的，发包方有权制止，并有权要求赔偿由此造成的损失。"
      scopeNote := "覆盖第 55 至 65、68 至 70 条共 14 条（跳过已在 TransferRemedies 建模的第 64 条）；其中第 56 至 61 条与第 63 条第二款共 7 条建模。第 55 条为争议解决途径宣示，第 62、65 条为刑事责任与处分等 external 条款，第 68、69 条为 delegation 授权条款，第 70 条为施行日期，均只登记法源；第 63 条第一款行政处罚属 external，不构造谓词。规范空白（interpretiveGap）包括：民事责任归责原则与损失计算、第 57 条兜底责任范围与并用、第 58 条违背意愿与强制性规定范围的认定、第 59 条违约责任转致合同法、第 60 条强迫的认定与无效后果、第 61 条擅自的认定与退还范围、第 63 条第二款永久性损害的认定与赔偿计算；均以外部事实或解释填补，不据此登记立法缺陷。"
      assumptions := ["事实状态采用三值逻辑：成立、否定、待定，待定绝不推定为成立或否定",
        "第 59 条第二项外部事实为'履行义务是否不符合约定'，与参数 nonConforming 同向；适当履行时两项均被否定",
        "第 63 条第二款以本发包方资格为要件，赔偿请求权另须由此造成损失；非发包方第三人不享有制止权与赔偿请求权",
        "第 58、59 条的并列要件采用强 Kleene 析取：任一项成立即成立，均否定才否定，待定保持待定",
        "第 57 条八类行为与六项民事责任形式按原文列举，第八类行为为兜底，六项责任后的'等'不在清单中另行臆造",
        "第 56、60、61 条的主体为任何组织和个人，三值输入只标识主体与行为要件是否成立",
        "第 63 条第二款只建模发包方的制止权与损害赔偿请求权，行政处罚与刑事责任的认定转致其他法域"]
      externalFacts := ["是否存在侵害土地承包经营权、土地经营权的事实及侵害主体",
        "发包方是否存在第五十七条列举的八类行为之一",
        "合同约定是否违背承包方意愿、是否违反不得收回调整承包地等强制性规定",
        "当事人一方是否不履行合同义务、履行义务是否不符合约定",
        "是否存在强迫互换、转让或者土地经营权流转的组织或个人及强迫事实",
        "是否存在擅自截留、扣缴互换、转让或者土地经营权流转收益的组织或个人及截留扣缴事实",
        "是否为本发包方、承包方是否给承包地造成永久性损害、是否由此造成损失（损失的范围与数额）",
        "争议解决途径的选择、外部刑事与行政法律责任的认定、地方实施办法与成员身份确认标准"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.DisputeLiability
