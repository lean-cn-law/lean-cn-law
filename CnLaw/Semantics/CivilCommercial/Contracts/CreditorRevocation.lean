import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.InvalidConsequences

/-!
# 《民法典》债权人撤销权成立要件、一年/五年期间与行使范围核验（第 538–542 条及《合同编通则解释》第 42、45 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 538–542 条）及
`corpus/civil_code_contract_general_interp.md`（第 42、45 条），对无偿处分型撤销权（第 538 条）、
有偿处分型撤销权与相对人主观要件（第 539 条）、70% 低价 / 130% 高价精确交叉乘法边界及亲属/关联关系不受比例限制（解释第 42 条）、
可分/不可分标的行使范围上限（第 540 条、解释第 45 条）、一年与五年双除斥期间截断（第 541 条）及被撤销后自始没有法律约束力的后果（第 542 条）
进行 Lean 4 正面核验。

与既有模块的关系：
- 与 `CnLaw/Semantics/CivilCommercial/Contracts/CreditorSubrogation.lean`（第 535–537 条债权人代位权）共同构成《民法典》合同编第五章“合同的保全”一组，条文完全不重叠；
- 与 `CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits.lean`（第 148、152、188、192、195(1)、199 条）在双期限取较小值（`min (known + 1yr) (act + 5yr)`）
  与起止闭区间（`start ≤ exercise ≤ deadline`）上口径一致；既有模块使用外部公历序号跨度（含第 200–204 条节假日调整），
  本模块建模第 541 条并采用 365 日 / 1825 日平年整日算术近似以便 Lean 内核直接自包含判定具体数字锚。

## 整日算术口径与未建模范围声明
- 第 541 条中的“一年”按 `365` 日、“五年”按 `1825` 日（`5 × 365` 平年整日算术近似）建模，不替代具体个案的闰年或自然年日历核算及节假日顺延。
- 价格比较统一采用精确整数交叉乘法（`price * 100 < marketPrice * 70` 与 `marketPrice * 130 < price * 100`），杜绝整数除法截断误差。
- 债务人“影响债权人的债权实现”之实质判断、相对人“知道或者应当知道”之举证、必要费用（律师费/差旅费）数额核定及撤销权诉讼管辖与合并审理（解释第 44、46 条）均属外部事实与程序审查范围，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art541_one_year_and_five_year_cliff_concrete`（`decide` 具体数字锚 #1：行为日第 100 日、知道日第 200 日时第 565 日有效 vs 第 566 日消灭；晚至第 1800 日知道时受五年绝对上限截断，第 1925 日有效 vs 第 1926 日消灭；`exerciseDay = none` 返回 `.unexercised`）；
  2. `interp42_price_threshold_cross_mul_concrete`（`decide` 具体数字锚 #2：市场价 1000 时 699 构成低价 `true`、700 为 `false`；1300 不构成高价 `false`、1301 构成高价 `true`；市场价 0 兜底为 `false`）；
  3. `art541_five_year_absolute_cap_extinguishes`（全称锚：无论何时知道，超过行为日 + 1825 日撤销权恒消灭）。
- **接口与边界规格定理**：
  `art538_gratuitous_no_counterparty_knowledge_needed`、`art539_onerous_requires_counterparty_knowledge`、
  `interp42_related_party_not_bound_by_70_130_threshold`、`art540_divisible_revocable_le_claim`、
  `interp45_indivisible_revokes_full_act`、`art541_missing_known_day_within_five_years_undetermined`、
  `art541_unexercised_none_is_unexercised`、`art542_revoked_act_void_ab_initio`、
  `art542_effect_scope`、`art542_unrevoked_collusion`、`art542_collusion_controls`、`revocation_source_locations`。
-/

namespace CnLaw.Semantics.CreditorRevocation

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 《民法典》第 538 条：无偿处分型行为类别。 -/
@[legal_model, legal_action] inductive GratuitousAct where
  | waiveClaim
  | waiveSecurity
  | gratuitousTransfer
  | maliciousExtensionOfDueClaim
  deriving Repr, DecidableEq

/-- 《民法典》第 539 条：有偿处分型或为他人提供担保行为类别。 -/
@[legal_model, legal_action] inductive OnerousAct where
  | lowPriceTransfer (price marketPrice : Nat)
  | highPriceAcquisition (price marketPrice : Nat)
  | guaranteeForOther
  deriving Repr, DecidableEq

/-- 《合同编通则解释》第 42 条第 2 款：
“转让价格未达到交易时交易地的市场交易价或者指导价百分之七十的，一般可以认定为‘明显不合理的低价’”。
采用精确整数交叉乘法 `price * 100 < marketPrice * 70`（市场价为 0 时返回 `false`）。 -/
@[legal_model] def isUnreasonablyLowPrice (price marketPrice : Nat) : Bool :=
  decide (0 < marketPrice ∧ price * 100 < marketPrice * 70)

/-- 《合同编通则解释》第 42 条第 2 款：
“受让价格高于交易时交易地的市场交易价或者指导价百分之三十的，一般可以认定为‘明显不合理的高价’”。
采用精确整数交叉乘法 `marketPrice * 130 < price * 100`（市场价为 0 时返回 `false`）。 -/
@[legal_model] def isUnreasonablyHighPrice (price marketPrice : Nat) : Bool :=
  decide (0 < marketPrice ∧ marketPrice * 130 < price * 100)

/-- 《民法典》第 538–539 条及《合同编通则解释》第 42 条撤销权成立要件输入。 -/
@[legal_model, legal_non_action] inductive RevocationBasis where
  | gratuitous (act : GratuitousAct) (impairsClaim : Bool)
  | onerous (act : OnerousAct) (impairsClaim : Bool)
      (counterpartyKnewOrOught : Bool) (relatedParty : Bool)
      (courtFindsUnreasonableDespiteThreshold : Bool)
  deriving Repr, DecidableEq

/-- 《民法典》第 538、539 条及《合同编通则解释》第 42 条第 3 款：
- 第 538 条：“债务人以放弃其债权、放弃债权担保、无偿转让财产等方式无偿处分财产权益，或者恶意延长其到期债权的履行期限，影响债权人的债权实现的，债权人可以请求人民法院撤销债务人的行为。”
- 第 539 条：“债务人以明显不合理的低价转让财产、以明显不合理的高价受让他人财产或者为他人的债务提供担保，影响债权人的债权实现，债务人的相对人知道或者应当知道该情形的，债权人可以请求人民法院撤销债务人的行为。”
- 解释第 42 条第 3 款：“债务人与相对人存在亲属关系、关联关系的，不受前款规定的百分之七十、百分之三十的限制。” -/
@[legal_model] def hasSubstantiveRevocationRight (b : RevocationBasis) : Bool :=
  match b with
  | .gratuitous _ impairs => impairs
  | .onerous act impairs knew related courtUnreasonable =>
    if !impairs || !knew then false
    else
      match act with
      | .guaranteeForOther => true
      | .lowPriceTransfer p m =>
        isUnreasonablyLowPrice p m || (related && courtUnreasonable)
      | .highPriceAcquisition p m =>
        isUnreasonablyHighPrice p m || (related && courtUnreasonable)

/-- 《民法典》第 541 条：撤销权除斥期间输入参数（全部可选日期采用 `Option Nat`）。
输入约定：`knownDay = none` 表示债权人知道或者应当知道撤销事由之日缺失或证据不足（未查明）；
若债权人系于行使当日始知悉撤销事由，调用方应传入 `knownDay := some exerciseDay`。 -/
@[legal_model] structure RevocationPeriodInput where
  actDay : Option Nat
  knownDay : Option Nat
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 541 条除斥期间评估结果。 -/
@[legal_model, legal_non_action] inductive RevocationPeriodStatus where
  | undetermined
  | unexercised
  | extinguished
  | timely
  deriving Repr, DecidableEq

attribute [legal_auxiliary "日期未明或先后矛盾，无法判断期间的技术状态"]
  RevocationPeriodStatus.undetermined

/-- 《民法典》第 541 条：
“撤销权自债权人知道或者应当知道撤销事由之日起一年内行使。自债务人的行为发生之日起五年内没有行使撤销权的，该撤销权消灭。”
整日算术口径：一年按 `365` 日、五年按 `1825` 日（平年整日算术近似）；两者同时适用时取较早届满日 `min (k + 365) (a + 1825)`。
防御性口径：当 `knownDay = none`（知悉日未查明）时，若 `exerciseDay` 已超五年绝对上限则恒归 `.extinguished`，
但在五年上限以内因一年相对除斥期间无法核验，必须 fail-closed 返回 `.undetermined` 而不得静默判为 `.timely`。 -/
@[legal_model] def evaluateRevocationPeriod (inp : RevocationPeriodInput) : RevocationPeriodStatus :=
  match inp.exerciseDay with
  | none => .unexercised
  | some e =>
    match inp.actDay with
    | none => .undetermined
    | some a =>
      if e < a then .undetermined
      else
        let fiveYrEnd := a + 1825
        match inp.knownDay with
        | none =>
          if e ≤ fiveYrEnd then .undetermined else .extinguished
        | some k =>
          if k < a ∨ e < k then .undetermined
          else
            let effEnd := min (k + 365) fiveYrEnd
            if e ≤ effEnd then .timely else .extinguished

/-- 《民法典》第 540 条及《合同编通则解释》第 45 条第 1 款：
- 第 540 条：“撤销权的行使范围以债权人的债权为限。债权人行使撤销权的必要费用，由债务人负担。”
- 解释第 45 条第 1 款：“在债权人撤销权诉讼中，被撤销行为的标的可分，当事人主张在受影响的债权范围内撤销债务人的行为的，人民法院应予支持；被撤销行为的标的不可分，债权人主张将债务人的行为全部撤销的，人民法院应予支持。” -/
@[legal_model] def revocableAmount (claimAmount actValue : Nat) (subjectDivisible : Bool) : Nat :=
  if subjectDivisible then min claimAmount actValue else actValue

/-- 《民法典》第 542 条：
“债务人影响债权人的债权实现的行为被撤销的，自始没有法律约束力。”
已撤销时返回 `some false`。未撤销时本条不判断行为的约束力。 -/
@[legal_model] def isBindingAfterRevocation (revoked : Bool) : Option Bool :=
  if revoked then some false else none

@[legal_source] def art538Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 538, "1"⟩
  quotation := "债务人以放弃其债权、放弃债权担保、无偿转让财产等方式无偿处分财产权益，或者恶意延长其到期债权的履行期限，影响债权人的债权实现的，债权人可以请求人民法院撤销债务人的行为。"

@[legal_source] def art539Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 539, "1"⟩
  quotation := "债务人以明显不合理的低价转让财产、以明显不合理的高价受让他人财产或者为他人的债务提供担保，影响债权人的债权实现，债务人的相对人知道或者应当知道该情形的，债权人可以请求人民法院撤销债务人的行为。"

@[legal_source] def interp42p2Source : SourceText where
  provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 42, "2"⟩
  quotation := "转让价格未达到交易时交易地的市场交易价或者指导价百分之七十的，一般可以认定为“明显不合理的低价”；受让价格高于交易时交易地的市场交易价或者指导价百分之三十的，一般可以认定为“明显不合理的高价”。"

@[legal_source] def interp42p3Source : SourceText where
  provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 42, "3"⟩
  quotation := "债务人与相对人存在亲属关系、关联关系的，不受前款规定的百分之七十、百分之三十的限制。"

@[legal_source] def art540Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 540, "1"⟩
  quotation := "撤销权的行使范围以债权人的债权为限。债权人行使撤销权的必要费用，由债务人负担。"

@[legal_source] def interp45Source : SourceText where
  provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 45, "1"⟩
  quotation := "在债权人撤销权诉讼中，被撤销行为的标的可分，当事人主张在受影响的债权范围内撤销债务人的行为的，人民法院应予支持；被撤销行为的标的不可分，债权人主张将债务人的行为全部撤销的，人民法院应予支持。"

@[legal_source] def art541Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 541, "1"⟩
  quotation := "撤销权自债权人知道或者应当知道撤销事由之日起一年内行使。自债务人的行为发生之日起五年内没有行使撤销权的，该撤销权消灭。"

@[legal_source] def art542Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 542, "1"⟩
  quotation := "债务人影响债权人的债权实现的行为被撤销的，自始没有法律约束力。"

/-! 第 538、539 条分别列举的行为与成立要件。
有价格或判断参数的值是具体适用例，价格单位相同，其他数额仍由原要件函数判断。 -/

open CnLaw.Semantics.Shared.ActionVocabulary

@[legal_model] def gratuitousActs : LegalModel (List GratuitousAct) :=
  ⟨.literal art538Source "第 538 条举出四种影响债权实现的行为。"
    "无偿处分还可能有其他方式。此表只列明文例子和恶意延期。",
    [.waiveClaim, .waiveSecurity, .gratuitousTransfer, .maliciousExtensionOfDueClaim]⟩

@[legal_model] def gratuitousActMapping : EnumerationMapping gratuitousActs :=
  .ofAtoms [("放弃其债权", .waiveClaim), ("放弃债权担保", .waiveSecurity),
    ("无偿转让财产", .gratuitousTransfer), ("恶意延长其到期债权的履行期限", .maliciousExtensionOfDueClaim)]

@[legal_model] def gratuitousActionConcepts : LegalModel (GratuitousAct → List Action) :=
  ⟨.literal art538Source "延期归入延长，放弃和无偿转让归入一般行为。"
    "具体标的、无偿性和恶意均由本条的行为类型保留。",
   fun
    | .maliciousExtensionOfDueClaim => [.extend]
    | .waiveClaim | .waiveSecurity | .gratuitousTransfer => [.conduct]⟩

@[legal_model] def onerousActs : LegalModel (List OnerousAct) :=
  ⟨.literal art539Source "低价转让、高价受让和为他人提供担保是三种行为。"
    "市场价取 100，转让价 69、受让价 131 各举一例。是否影响债权实现及相对人知情另查。"
    [.authoritative interp42p2Source "第一例低于市场价的 70%，第二例高于市场价的 130%。"],
    [.lowPriceTransfer 69 100, .highPriceAcquisition 131 100, .guaranteeForOther]⟩

@[legal_model] def onerousActMapping : EnumerationMapping onerousActs :=
  .ofAtoms [("以明显不合理的低价转让财产", .lowPriceTransfer 69 100),
    ("以明显不合理的高价受让他人财产", .highPriceAcquisition 131 100),
    ("为他人的债务提供担保", .guaranteeForOther)]

@[legal_model] def onerousActionConcepts : LegalModel (OnerousAct → List Action) :=
  ⟨.literal art539Source "担保归入担保，转让和受让归入一般行为。"
    "行为的方向、价格与担保对象由本条的行为类型保留。"
    [.related art538Source "与第 538 条的放弃债权担保区分，给他人提供担保须适用第 539 条知情要件。"],
   fun
    | .guaranteeForOther => [.guarantee]
    | .lowPriceTransfer .. | .highPriceAcquisition .. => [.conduct]⟩

@[legal_model] def revocationGrounds : LegalModel (List RevocationBasis) :=
  ⟨{ source := art538Source, methods := [.literal, .systematic]
     conclusion := "分别以放弃债权和为他人担保举例，两例均已影响债权实现，担保例相对人知情。"
     scopeNote := "担保例不涉及价格，关联关系和特别价格认定均取否。成立要件不等于法院已撤销。"
     supporting := [.related art539Source "担保及相对人知道或应当知道的要件。"] },
    [.gratuitous .waiveClaim true, .onerous .guaranteeForOther true true false false]⟩

@[legal_model] def revocationGroundMapping : EnumerationMapping revocationGrounds :=
  .ofAtoms [("放弃其债权", .gratuitous .waiveClaim true),
    ("为他人的债务提供担保", .onerous .guaranteeForOther true true false false)]

@[legal_model] def periodStates : LegalModel (List RevocationPeriodStatus) :=
  ⟨.literal art541Source "按是否行使、是否在期内区分未行使、及时行使、权利消灭。"
    "未行使只记录欠缺行使行为。日期不明或次序异常时的待核状态另列。",
    [.unexercised, .timely, .extinguished]⟩

@[legal_model] def periodStateMapping : EnumerationMapping periodStates :=
  .ofAtoms [("没有行使撤销权", .unexercised), ("一年内行使", .timely),
    ("该撤销权消灭", .extinguished)]

@[legal_model] def lowPriceThresholdModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := interp42p2Source, methods := [.literal]
     conclusion := "转让价格未达到市场交易价或指导价 70%（精确整数交叉乘法，市场价为 0 时 fail-closed 为 false）认定为明显不合理的低价。"
     scopeNote := "限解释第 42 条第 2 款前段 70% 价格阈值计算。"
     externalFacts := ["交易价格与交易时交易地市场交易价或指导价。"] },
    isUnreasonablyLowPrice⟩

@[legal_model] def highPriceThresholdModel : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := interp42p2Source, methods := [.literal]
     conclusion := "受让价格高于市场交易价或指导价 30%（精确整数交叉乘法，市场价为 0 时 fail-closed 为 false）认定为明显不合理的高价。"
     scopeNote := "限解释第 42 条第 2 款后段 130% 价格阈值计算。"
     externalFacts := ["受让价格与交易时交易地市场交易价或指导价。"] },
    isUnreasonablyHighPrice⟩

@[legal_model] def substantiveRevocationModel : LegalModel (RevocationBasis → Bool) :=
  ⟨{ source := art538Source, methods := [.literal, .systematic]
     conclusion := "无偿处分型以影响债权实现为要件；有偿处分型须另具相对人知道或应当知道及明显不合理价格（70%/130%交叉乘法或亲属/关联关系个案认定）或担保要件。"
     scopeNote := "仅限第 538–539 条及解释第 42 条实体成立要件，不含互易、以物抵债等第 43 条扩展情形。"
     supporting := [⟨art539Source, .relatedProvision, "有偿处分型与担保型撤销权要件。"⟩,
       ⟨interp42p3Source, .authoritativeInterpretation, "亲属关系或关联关系不受比例限制。"⟩,
       ⟨interp42p2Source, .authoritativeInterpretation, "明显不合理价格的一般判断标准。"⟩]
     externalFacts := ["是否影响债权实现、市场交易价或指导价、相对人主观状态、是否存在亲属或关联关系。"] },
    hasSubstantiveRevocationRight⟩

@[legal_model] def revocationPeriodModel : LegalModel (RevocationPeriodInput → RevocationPeriodStatus) :=
  ⟨{ source := art541Source, methods := [.literal]
     conclusion := "一年相对期与五年绝对期取较早届满日；超五年恒消灭，五年内缺知悉日保持未定而不静默判为及时。"
     scopeNote := "本模块为 365/1825 平年整日算术近似；精确公历核算见 StatutoryTimePeriodBridge.evaluateCreditorRevocationExact。"
     assumptions := ["knownDay = none 表示知悉日缺失或证据不足；行使当日始知悉应传入 some exerciseDay。"]
     externalFacts := ["债务人行为发生日、债权人知道或应当知道撤销事由日、撤销权行使日。"] },
    evaluateRevocationPeriod⟩

@[legal_model] def revocableAmountModel : LegalModel (Nat → Nat → Bool → Nat) :=
  ⟨{ source := art540Source, methods := [.literal, .systematic]
     conclusion := "标的可分时以债权额与行为标的额较小值为限，标的不可分时支持全部撤销。"
     scopeNote := "限第 540 条首句及解释第 45 条第 1 款行使范围，不核算必要费用具体数额。"
     supporting := [⟨interp45Source, .authoritativeInterpretation, "可分与不可分标的行使范围规则。"⟩]
     externalFacts := ["债权额、被撤销行为标的额、标的是否可分。"] },
    revocableAmount⟩

@[legal_model] def bindingAfterRevocationModel : LegalModel (Bool → Option Bool) :=
  ⟨{ source := art542Source, methods := [.literal]
     conclusion := "债务人行为被撤销的自始没有法律约束力。"
     scopeNote := "未撤销时不作效力判断。其他无效事由、返还财产或折价补偿另查。"
     externalFacts := ["撤销权诉讼是否已生效撤销该行为。"] },
    isBindingAfterRevocation⟩

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 541 条一年期间（第 565 日有效 vs 第 566 日消灭）、
五年绝对上限截断（晚知情形第 1925 日有效 vs 第 1926 日消灭）、五年内缺失知悉日 fail-closed 为 `.undetermined`
（对照不同知悉日分别导出 `.extinguished` 与 `.timely`）及 `none` 未行使。 -/
theorem art541_one_year_and_five_year_cliff_concrete :
    evaluateRevocationPeriod ⟨some 100, some 200, some 565⟩ = .timely ∧
    evaluateRevocationPeriod ⟨some 100, some 200, some 566⟩ = .extinguished ∧
    evaluateRevocationPeriod ⟨some 100, some 1800, some 1925⟩ = .timely ∧
    evaluateRevocationPeriod ⟨some 100, some 1800, some 1926⟩ = .extinguished ∧
    evaluateRevocationPeriod ⟨some 100, some 465, some 1200⟩ = .extinguished ∧
    evaluateRevocationPeriod ⟨some 100, some 900, some 1200⟩ = .timely ∧
    evaluateRevocationPeriod ⟨some 100, none, some 1200⟩ = .undetermined ∧
    evaluateRevocationPeriod ⟨some 100, none, some 1926⟩ = .extinguished ∧
    evaluateRevocationPeriod ⟨some 100, some 200, none⟩ = .unexercised ∧
    evaluateRevocationPeriod ⟨none, none, none⟩ = .unexercised := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：《合同编通则解释》第 42 条 70% 低价与 130% 高价精确交叉乘法边界。 -/
theorem interp42_price_threshold_cross_mul_concrete :
    isUnreasonablyLowPrice 699 1000 = true ∧
    isUnreasonablyLowPrice 700 1000 = false ∧
    isUnreasonablyHighPrice 1300 1000 = false ∧
    isUnreasonablyHighPrice 1301 1000 = true ∧
    isUnreasonablyLowPrice 0 0 = false ∧
    isUnreasonablyHighPrice 100 0 = false := by
  decide

/-- 规格定理：第 538 条无偿处分型撤销权仅以影响债权实现为要件，不要求相对人恶意。 -/
theorem art538_gratuitous_no_counterparty_knowledge_needed
    (act : GratuitousAct) :
    hasSubstantiveRevocationRight (.gratuitous act true) = true ∧
    hasSubstantiveRevocationRight (.gratuitous act false) = false := by
  exact ⟨rfl, rfl⟩

/-- 规格定理：第 539 条有偿处分型撤销权在相对人不知情且不应当知道时恒不成立。 -/
theorem art539_onerous_requires_counterparty_knowledge
    (act : OnerousAct) (impairs rel cu : Bool) :
    hasSubstantiveRevocationRight (.onerous act impairs false rel cu) = false := by
  cases impairs <;> simp [hasSubstantiveRevocationRight]

/-- 规格定理：《合同编通则解释》第 42 条第 3 款亲属/关联关系不受 70%/130% 比例限制。 -/
theorem interp42_related_party_not_bound_by_70_130_threshold
    (p m : Nat) :
    hasSubstantiveRevocationRight (.onerous (.lowPriceTransfer p m) true true true true) = true ∧
    hasSubstantiveRevocationRight (.onerous (.highPriceAcquisition p m) true true true true) = true := by
  simp [hasSubstantiveRevocationRight]

/-- 规格定理：第 540 条与解释第 45 条可分标的可撤销额全称不超过债权额且不超过行为标的额。 -/
theorem art540_divisible_revocable_le_claim (claim act : Nat) :
    revocableAmount claim act true ≤ claim ∧ revocableAmount claim act true ≤ act := by
  simp [revocableAmount, Nat.min_le_left, Nat.min_le_right]

/-- 规格定理：《合同编通则解释》第 45 条标的不可分时支持全部撤销。 -/
theorem interp45_indivisible_revokes_full_act (claim act : Nat) :
    revocableAmount claim act false = act := by
  rfl

/-- 反空洞全称锚定理：第 541 条超过行为日 + 1825 日（五年平年近似），撤销权恒消灭。 -/
theorem art541_five_year_absolute_cap_extinguishes
    (a e : Nat) (known : Option Nat) (h5 : a + 1825 < e)
    (hk : ∀ k, known = some k → a ≤ k ∧ k ≤ e) :
    evaluateRevocationPeriod ⟨some a, known, some e⟩ = .extinguished := by
  have hge : ¬ e < a := by omega
  cases known with
  | none =>
    simp [evaluateRevocationPeriod, hge, Nat.not_le.mpr h5]
  | some k =>
    obtain ⟨h1, h2⟩ := hk k rfl
    have hnot : ¬ (k < a ∨ e < k) := by omega
    simp [evaluateRevocationPeriod, hge, hnot]
    omega

/-- 反空洞全称锚定理：第 541 条五年绝对上限内但 `knownDay = none`（知悉日缺失）时，
因无法核验一年相对除斥期间，模型恒 fail-closed 返回 `.undetermined`。 -/
theorem art541_missing_known_day_within_five_years_undetermined
    (a e : Nat) (hge : a ≤ e) (h5 : e ≤ a + 1825) :
    evaluateRevocationPeriod ⟨some a, none, some e⟩ = .undetermined := by
  have hnotlt : ¬ e < a := by omega
  simp [evaluateRevocationPeriod, hnotlt, h5]

/-- 规格定理：第 541 条 `exerciseDay = none` 时恒返回 `.unexercised`。 -/
theorem art541_unexercised_none_is_unexercised (a k : Option Nat) :
    evaluateRevocationPeriod ⟨a, k, none⟩ = .unexercised := by
  rfl

/-- 第 542 条只给出被撤销后的法律效果。 -/
theorem art542_revoked_act_void_ab_initio :
    bindingAfterRevocationModel.expected true = some false := by
  decide +kernel

/-- 穷尽入口的返回值。对未撤销的行为保留其他效力判断。 -/
theorem art542_effect_scope (revoked binding : Bool) :
    (bindingAfterRevocationModel.expected revoked = some binding ↔
      revoked = true ∧ binding = false) ∧
    (bindingAfterRevocationModel.expected revoked = none ↔ revoked = false) := by
  cases revoked <;> cases binding <;> decide +kernel

open CnLaw.Organization CnLaw.Semantics.CivilCommercial.InvalidConsequences in
/-- 即使未被撤销，恶意串通损害他人合法权益仍可经第 154、155 条推出自始无约束力。 -/
theorem art542_unrevoked_collusion (f : MaliciousCollusionFacts)
    (hc : f.maliciousCollusion = .established) (hh : f.harmsOthersLawfulRights = .established) :
    bindingAfterRevocationModel.expected false = none ∧
    art155NoBindingForce.expected
      ⟨(art154MaliciousCollusion.expected f).or .negated⟩ = .established := by
  refine ⟨by decide +kernel, ?_⟩
  rw [art155_no_binding_force_exact, (art154_malicious_collusion_iff f).mpr ⟨hc, hh⟩]
  rfl

open CnLaw.Semantics.CivilCommercial.InvalidConsequences in
/-- 同为未撤销，保持串通已查明，只改变是否损害他人合法权益。 -/
theorem art542_collusion_controls :
    bindingAfterRevocationModel.expected false = none ∧
    art154MaliciousCollusion.expected ⟨.established, .established⟩ = .established ∧
    art154MaliciousCollusion.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art154MaliciousCollusion.expected ⟨.established, .negated⟩ = .negated := by
  decide +kernel

/-- 定位实际规则及其解释依据。第 42 条的价格标准和亲属、关联例外分属不同款。 -/
theorem revocation_source_locations :
    ([substantiveRevocationModel.reading.source] ++ substantiveRevocationModel.supporting ++
      [revocableAmountModel.reading.source] ++ revocableAmountModel.supporting ++
      [revocationPeriodModel.reading.source, bindingAfterRevocationModel.reading.source]).map
        (·.provision) =
    [⟨.registered "cn_03_001", "2020-05-28", .ordinary 538, "1"⟩,
     ⟨.registered "cn_03_001", "2020-05-28", .ordinary 539, "1"⟩,
     ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 42, "3"⟩,
     ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 42, "2"⟩,
     ⟨.registered "cn_03_001", "2020-05-28", .ordinary 540, "1"⟩,
     ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 45, "1"⟩,
     ⟨.registered "cn_03_001", "2020-05-28", .ordinary 541, "1"⟩,
     ⟨.registered "cn_03_001", "2020-05-28", .ordinary 542, "1"⟩] := by
  decide +kernel

end CnLaw.Semantics.CreditorRevocation
