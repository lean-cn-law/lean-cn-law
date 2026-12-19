import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp2
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation

/-!
# 离婚协议财产分割条款的债权人撤销边界
# ——《婚姻家庭编解释（二）》第 3 条 ↔《民法典》第 538–542 条桥接核验

本模块对《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（二）》
（法释〔2025〕1号，2025 年 2 月 1 日施行，逐字语料见 `corpus/civil_code_family_interp2.md`）第 3 条
进行可执行语义建模，并桥接既有的 `CnLaw.Semantics.CreditorRevocation` 模块
（《民法典》第 538–542 条及《合同编通则解释》第 42、45 条）。

第 3 条允许**夫妻一方的债权人**在证明离婚协议中财产分割条款影响其债权实现时，
**参照适用**民法典第 538 条（无偿处分型）或第 539 条（有偿处分型/为他人提供担保型）撤销相关条款；
人民法院**综合考虑**夫妻共同财产整体分割及履行情况、子女抚养费负担、离婚过错等因素后依法支持。

模型结构（两层，忠实呈现条文，不平行重实现通则）：

1. **参照要件层**：`DivorceClauseAct` 枚举离婚协议中债务人一方的三类处分样态；
   `hasReferralRevocationRight` 逐项桥接 `CreditorRevocation.hasSubstantiveRevocationRight`
   的 538/539 要件——无偿型不要求相对人恶意；有偿型要求相对人知道或应当知道 +
   解释第 42 条 70% 低价阈值，亲属/关联关系不受比例限制但须法院另行认定不合理。
2. **综合考虑裁量层**：第 3 条明文列举的因素（整体分割及履行情况、抚养费负担、离婚过错、
   「等」字兜底）**不是撤销权的法定成立要件**——规格定理
   `art3_consideration_factors_are_not_referral_elements` 证明它们对参照要件结论零影响；
   条文用语「综合考虑……依法予以支持」引发解释分歧：口径 A（裁量限缩说：要件成立即应支持，
   四因素仅调节支持范围与程度）与口径 B（独立过滤说：四因素构成独立衡平过滤层，要件成立后仍可
   综合裁量不予支持）。两种口径由 `CnLaw.Interpretation.DisagreeOn` 并列呈现
   （反隐藏冲突铁律），见 `art3_consideration_readings_disagree`。
3. **期间与效果层**：第 541 条一年/五年双除斥期间与第 542 条自始无效效果**整体复用**
   `CreditorRevocation.evaluateRevocationPeriod` 与 `isBindingAfterRevocation`
   （解释第 3 条未另设期间），期间消灭时裁量层短路不参与结论。

未建模范围（如实留白）：
- 「影响债权实现」的实质认定与举证标准（司法裁量外部输入）；
- 相对人「知道或者应当知道」的举证（外部事实输入）；
- 综合考虑因素的具体权重及「等」字因素的识别（开放裁量）；
- 第 541 条平年整日算术近似（365/1825 日口径沿 `CreditorRevocation` 既有约定）；
- 解释（二）第 20、21 条（离婚协议约定给予子女财产之夫妻间/对子女撤销）属相邻专题，
  与债权人撤销的主体结构不同，不在本模块。
-/

namespace CnLaw.Semantics.DivorceAgreementCreditorRevocation

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.Semantics.CreditorRevocation

/-- 解释二第 3 条下，离婚协议财产分割条款中债务人一方处分其财产权益的类型
（参照第 538/539 条两条路径）。 -/
@[legal_model] inductive DivorceClauseAct where
  /-- 无偿放弃其应分得份额（参照第 538 条：放弃债权、无偿转让财产等无偿处分财产权益）。 -/
  | gratuitousWaiver
  /-- 以明显不合理对价向配偶或第三人处分其应分得份额
      （参照第 539 条 + 解释第 42 条第 2 款 70% 低价阈值）。 -/
  | onerousTransfer (price marketPrice : Nat)
  /-- 为第三人的债务提供担保（参照第 539 条第三项）。 -/
  | guaranteeForOther
  deriving Repr, DecidableEq

/-- 解释二第 3 条输入事实。前五个字段对应参照要件层（处分样态、影响债权实现、相对人知情、
关联关系、关联情形下法院认定不合理）；`courtSupportsAfterConsideration` 与随后四字段对应
综合考虑裁量层（法院支持结论 + 条文列举因素），全部由外部司法认定提供。 -/
@[legal_model] structure DivorceClauseRevocationInput where
  act : DivorceClauseAct
  /-- 债权人证明离婚协议财产分割条款影响其债权实现（第 3 条事实前提与第 538/539 条共同要件）。 -/
  impairsClaim : Bool
  /-- 相对人（受分配偶/第三人）知道或者应当知道该情形（参照第 539 条主观要件）。 -/
  counterpartyKnewOrOught : Bool
  /-- 债务人与相对人存在亲属关系、关联关系（解释第 42 条第 3 款：不受 70%/130% 比例限制）。 -/
  relatedParty : Bool
  /-- 关联关系情形下，法院认定对价明显不合理（解释第 42 条第 3 款裁量输入）。 -/
  courtFindsUnreasonableDespiteThreshold : Bool
  /-- 裁量层输入：法院综合考虑条文列举因素后是否支持（口径 B 下生效）。 -/
  courtSupportsAfterConsideration : Bool
  /-- 综合考虑因素①：夫妻共同财产整体分割及履行情况。 -/
  overallDivisionPerformed : Bool
  /-- 综合考虑因素②：子女抚养费负担。 -/
  childSupportBurdenOnDebtor : Bool
  /-- 综合考虑因素③：离婚过错。 -/
  divorceFaultOfDebtor : Bool
  /-- 综合考虑因素④（「等」字兜底）：其他有利于债权实现的因素概览。 -/
  otherFactorsFavorEnforcement : Bool
  /-- 行为日（离婚登记日，第 541 条五年绝对上限起算点）。 -/
  actDay : Option Nat
  /-- 债权人知道或应当知道撤销事由之日（第 541 条一年相对除斥期间起算点）。 -/
  knownDay : Option Nat
  /-- 行使撤销权之日（起诉/申请日）。 -/
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 解释二第 3 条参照要件层：桥接 `CreditorRevocation.hasSubstantiveRevocationRight`。
无偿型（参照 538）仅以影响债权实现为要件；有偿型（参照 539）另需相对人知情 +
解释第 42 条低价阈值，或关联关系下法院认定不合理；担保型（参照 539 第三项）以
影响实现加相对人知情为要件。裁量层字段一律不参与本判断。 -/
@[legal_model] def hasReferralRevocationRight (inp : DivorceClauseRevocationInput) : Bool :=
  match inp.act with
  | .gratuitousWaiver => inp.impairsClaim
  | .onerousTransfer p m =>
    if !inp.impairsClaim || !inp.counterpartyKnewOrOught then false
    else isUnreasonablyLowPrice p m ||
      (inp.relatedParty && inp.courtFindsUnreasonableDespiteThreshold)
  | .guaranteeForOther => inp.impairsClaim && inp.counterpartyKnewOrOught

/-- 第 3 条「综合考虑……依法予以支持」的解释口径（法学复核议题，`interpretiveGap`）。 -/
@[legal_model] inductive Art3ConsiderationReading where
  /-- 口径 A（裁量限缩说）：参照要件成立且期间及时，法院即应支持；四因素仅调节支持范围与程度。 -/
  | limitsDiscretionA
  /-- 口径 B（独立过滤说）：四因素构成独立衡平过滤层，参照成立后法院仍可综合裁量不予支持。 -/
  | independentFilterB
  deriving Repr, DecidableEq

/-- 解释二第 3 条两阶段裁决结论。 -/
@[legal_model] inductive DivorceClauseVerdict where
  /-- 参照成立 + 期间及时：口径 A 下，或口径 B 下法院综合裁量支持。 -/
  | referredSupported
  /-- 参照成立 + 期间及时，但口径 B 下综合裁量不予支持（两口径分歧的唯一出口）。 -/
  | referredDeniedByConsideration
  /-- 参照要件不成立（不影响债权实现 / 有偿型相对人不知情 / 价格未越阈值且无关联认定等）。 -/
  | notEstablished
  /-- 第 541 条除斥期间经过（一年或五年），撤销权消灭。 -/
  | extinguished
  /-- fail-closed：期间事实缺失无法核验。 -/
  | undetermined
  /-- 撤销权尚未行使。 -/
  | unexercised
  deriving Repr, DecidableEq

/-- 两阶段裁决：期间（复用 `CreditorRevocation.evaluateRevocationPeriod`）→ 参照要件 →
口径选择下的裁量层。期间未行使 / 无法核验 / 已消灭时裁量层短路不参与结论。 -/
@[legal_model] def evaluateDivorceClauseRevocation
    (reading : Art3ConsiderationReading) (inp : DivorceClauseRevocationInput) : DivorceClauseVerdict :=
  match evaluateRevocationPeriod ⟨inp.actDay, inp.knownDay, inp.exerciseDay⟩ with
  | .undetermined => .undetermined
  | .unexercised => .unexercised
  | .extinguished => .extinguished
  | .timely =>
    if !hasReferralRevocationRight inp then .notEstablished
    else match reading with
      | .limitsDiscretionA => .referredSupported
      | .independentFilterB =>
        if inp.courtSupportsAfterConsideration then .referredSupported
        else .referredDeniedByConsideration

@[legal_source] def interp2Art3Source : SourceText where
  provision := ⟨.pending "spc_family_interp_2025"
    "最高人民法院关于适用《中华人民共和国民法典》婚姻家庭编的解释（二）",
    "2025-02-01", ⟨3, 0⟩, "1"⟩
  quotation := "夫妻一方的债权人有证据证明离婚协议中财产分割条款影响其债权实现，请求参照适用民法典第五百三十八条或者第五百三十九条规定撤销相关条款的，人民法院应当综合考虑夫妻共同财产整体分割及履行情况、子女抚养费负担、离婚过错等因素，依法予以支持。"

/-- 参照要件层模型声明。 -/
@[legal_model] def referralRightModel : LegalModel (DivorceClauseRevocationInput → Bool) :=
  ⟨{ source := interp2Art3Source, methods := [.literal, .systematic]
     conclusion := "离婚协议财产分割条款影响债权实现时：无偿型参照第 538 条仅以影响实现为要件；有偿型参照第 539 条另需相对人知道或应当知道及明显不合理对价（解释第 42 条 70% 阈值；亲属/关联关系不受比例限制但须法院另行认定不合理）；担保型以影响实现加相对人知情为要件。"
     scopeNote := "仅第 3 条参照要件层；「影响债权实现」与相对人知情的实质认定属外部司法输入；综合考虑四因素不是成立要件（见 art3_consideration_factors_are_not_referral_elements）。"
     supporting := [
       ⟨art538Source, .companionNorm, "无偿处分型被参照规则（民法典第 538 条）。"⟩,
       ⟨art539Source, .companionNorm, "有偿处分型与担保型被参照规则（民法典第 539 条）。"⟩,
       ⟨interp42Source, .authoritativeInterpretation, "明显不合理低价/高价的 70%/130% 阈值与关联关系不受限（合同编通则解释第 42 条）。"⟩]
     externalFacts := ["债权人对影响债权实现的举证", "相对人知道或应当知道的认定",
       "交易时交易地市场交易价与关联关系的认定"] },
    hasReferralRevocationRight⟩

/-- 两阶段裁决模型声明。 -/
@[legal_model] def divorceClauseRevocationModel : LegalModel (Art3ConsiderationReading → DivorceClauseRevocationInput → DivorceClauseVerdict) :=
  ⟨{ source := interp2Art3Source, methods := [.literal, .systematic]
     conclusion := "第 541 条期间内，参照要件成立的，口径 A 下法院应支持；口径 B 下依法院综合裁量结论支持或不予支持；参照不成立或期间消灭的，两口径同判。"
     scopeNote := "裁量分歧仅在「参照成立 + 期间及时 + 法院综合裁量不予支持」情形下出现（interpretiveGap）；期间复用 CreditorRevocation 口径（平年 365/1825 日近似）。"
     supporting := [
       ⟨art541Source, .companionNorm, "一年相对/五年绝对双除斥期间（民法典第 541 条）。"⟩,
       ⟨art542Source, .companionNorm, "撤销后自始没有法律约束力（民法典第 542 条）。"⟩]
     assumptions := ["「综合考虑……依法予以支持」的口径分歧属法学复核议题，两解释并列不裁决",
       "参照适用不排除第 541 条除斥期间与第 542 条效果"]
     externalFacts := ["行为日（离婚登记日）、知悉日与行使日的查明"] },
    evaluateDivorceClauseRevocation⟩

/-! ## 零、语料与法条段落锚点核验 -/

/-- 本模块所引解释（二）第 3 条锚定仓库已收录语料骨架，施行日与登记状态一致。 -/
theorem interp2_art3_anchor :
    Generated.CivilCodeFamilyInterp2.sec_3.articleNo = 3 ∧
    Generated.CivilCodeFamilyInterp2.sec_3.sourceFile = "corpus/civil_code_family_interp2.md" ∧
    Generated.CivilCodeFamilyInterp2.sec_3.status = Status.inForce ∧
    Generated.CivilCodeFamilyInterp2.statute.effectiveDate = "2025-02-01" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 一、参照要件层 ↔ 通则模块桥接规格定理 -/

/-- 规格定理（跨模块桥接 #1）：无偿放弃应得份额（第 538 条路径）参照结论
在定义上等值于通则模块的无偿处分测试——仅以影响债权实现为要件，不要求相对人恶意。 -/
theorem art3_referral_gratuitous_bridge
    (impairs knew rel cu courtS o ch f x : Bool) (a k e : Option Nat) :
    hasReferralRevocationRight
      ⟨.gratuitousWaiver, impairs, knew, rel, cu, courtS, o, ch, f, x, a, k, e⟩ =
    hasSubstantiveRevocationRight (.gratuitous .gratuitousTransfer impairs) := by
  cases impairs <;> rfl

/-- 规格定理（跨模块桥接 #2）：有偿低价处分（第 539 条 + 解释第 42 条路径）参照结论
在定义上等值于通则模块的有偿低价处分测试。 -/
theorem art3_referral_onerous_bridge
    (p m : Nat) (impairs knew rel cu courtS o ch f x : Bool) (a k e : Option Nat) :
    hasReferralRevocationRight
      ⟨.onerousTransfer p m, impairs, knew, rel, cu, courtS, o, ch, f, x, a, k, e⟩ =
    hasSubstantiveRevocationRight (.onerous (.lowPriceTransfer p m) impairs knew rel cu) := by
  cases impairs <;> cases knew <;> cases rel <;> cases cu <;> rfl

/-- 规格定理（跨模块桥接 #3）：为第三人债务提供担保（第 539 条第三项路径）参照结论
在定义上等值于通则模块的担保型测试。 -/
theorem art3_referral_guarantee_bridge
    (impairs knew rel cu courtS o ch f x : Bool) (a k e : Option Nat) :
    hasReferralRevocationRight
      ⟨.guaranteeForOther, impairs, knew, rel, cu, courtS, o, ch, f, x, a, k, e⟩ =
    hasSubstantiveRevocationRight (.onerous .guaranteeForOther impairs knew rel cu) := by
  cases impairs <;> cases knew <;> rfl

/-- 规格定理：有偿型参照以相对人知道或应当知道为要件——相对人不知情时恒不成立
（与 `CreditorRevocation.art539_onerous_requires_counterparty_knowledge` 同构）。 -/
theorem art3_onerous_requires_counterparty_knowledge
    (p m : Nat) (rel cu courtS o ch f x : Bool) (a k e : Option Nat) :
    hasReferralRevocationRight
      ⟨.onerousTransfer p m, true, false, rel, cu, courtS, o, ch, f, x, a, k, e⟩ = false := by
  simp [hasReferralRevocationRight]

/-- 规格定理（桥接解释第 42 条第 3 款）：关联关系下不受 70%/130% 比例限制——
只要法院另行认定对价不合理，无论价格是否落入阈值均参照成立
（与 `CreditorRevocation.interp42_related_party_not_bound_by_70_130_threshold` 同构）。 -/
theorem art3_related_party_unbound_by_threshold
    (p m : Nat) (o ch f x : Bool) (a k e : Option Nat) :
    hasReferralRevocationRight
      ⟨.onerousTransfer p m, true, true, true, true, true, o, ch, f, x, a, k, e⟩ = true := by
  simp [hasReferralRevocationRight]

/-- 反空洞数字锚：对价未越低价阈值（市场价 1000 时 900 ≥ 70%）且无关联关系认定 →
参照要件不成立，两口径下同判 `.notEstablished`。 -/
theorem art3_reasonable_price_not_established :
    hasReferralRevocationRight
      ⟨.onerousTransfer 900 1000, true, true, false, false, true, true, true, true, true,
        some 0, some 0, some 0⟩ = false := by
  decide

/-- 核心规格定理：第 3 条综合考虑因素**不是**撤销权成立要件——
对同一处分样态与同一参照要件输入，无论裁量层字段（法院支持结论、四因素）如何取值，
`hasReferralRevocationRight` 结论不变。裁量只发生在参照成立之后（第二阶段）。 -/
theorem art3_consideration_factors_are_not_referral_elements
    (act : DivorceClauseAct) (impairs knew rel cu courtS : Bool)
    (o₁ o₂ ch₁ ch₂ f₁ f₂ x₁ x₂ : Bool) :
    hasReferralRevocationRight
      ⟨act, impairs, knew, rel, cu, courtS, o₁, ch₁, f₁, x₁, none, none, none⟩ =
    hasReferralRevocationRight
      ⟨act, impairs, knew, rel, cu, courtS, o₂, ch₂, f₂, x₂, none, none, none⟩ := by
  cases act <;> cases impairs <;> cases knew <;> cases rel <;> cases cu <;> rfl

/-! ## 二、期间层桥接与数字锚 -/

/-- 反空洞数字锚 #1（第 541 条一年期间）：行为日（离婚登记日）第 0 日、债权人第 200 日知悉、
第 400 日起诉——未超一年相对期间（565 日）与五年绝对上限（1825 日），期间及时；
无偿放弃全部应得份额 + 影响债权实现 → 参照成立；口径 A 下法院应支持。 -/
theorem art3_timely_gratuitous_supported_under_A_concrete :
    evaluateDivorceClauseRevocation .limitsDiscretionA
      ⟨.gratuitousWaiver, true, false, false, false, false, false, false, false, false,
        some 0, some 200, some 400⟩ = .referredSupported := by
  decide

/-- 反空洞数字锚 #2（一年期间届满悬崖）：同案第 566 日起诉（超一年相对期间，虽在五年上限内）
→ 撤销权消灭，裁量层短路，两口径下同判 `.extinguished`。 -/
theorem art3_one_year_cliff_extinguishes_concrete :
    evaluateDivorceClauseRevocation .limitsDiscretionA
      ⟨.gratuitousWaiver, true, false, false, false, false, false, false, false, false,
        some 0, some 200, some 566⟩ = .extinguished := by
  decide

/-- 反空洞数字锚 #3（第 541 条五年绝对上限截断）：行为（离婚登记）后第 100 日，债权人迟至
第 1800 日才知悉（一年期间自第 1800 日起算至第 2165 日），第 1925 日起诉未超行为日 + 1825 日
仍有效；第 1926 日起诉越过绝对上限消灭——晚知情形由五年绝对上限截断。 -/
theorem art3_late_known_five_year_cap_concrete :
    evaluateDivorceClauseRevocation .independentFilterB
      ⟨.gratuitousWaiver, true, false, false, false, true, false, false, false, false,
        some 100, some 1800, some 1925⟩ = .referredSupported ∧
    evaluateDivorceClauseRevocation .independentFilterB
      ⟨.gratuitousWaiver, true, false, false, false, true, false, false, false, false,
        some 100, some 1800, some 1926⟩ = .extinguished := by
  decide

/-- 全称锚定理（跨模块桥接第 541 条五年绝对上限）：
无论解释口径如何，起诉日晚于行为日 + 1825 日（平年近似）且知悉日合法
（行为日 ≤ 知悉日 ≤ 起诉日）时，撤销权恒消灭。 -/
theorem art3_five_year_cap_extinguishes_universal
    (reading : Art3ConsiderationReading) (a e : Nat) (known : Option Nat)
    (h5 : a + 1825 < e) (hk : ∀ k, known = some k → a ≤ k ∧ k ≤ e) :
    evaluateDivorceClauseRevocation reading
      ⟨.gratuitousWaiver, true, true, false, false, true, true, true, true, true,
        some a, known, some e⟩ = .extinguished := by
  have h := art541_five_year_absolute_cap_extinguishes a e known h5 hk
  simp [evaluateDivorceClauseRevocation, h]

/-- 全称锚定理（跨模块桥接 fail-closed 口径）：五年上限内但知悉日缺失（无法核验一年相对期间）
时，恒 fail-closed 返回 `.undetermined`，不得静默判为及时。 -/
theorem art3_missing_known_day_undetermined_bridge
    (reading : Art3ConsiderationReading) (a e : Nat)
    (hae : a ≤ e) (h5 : e ≤ a + 1825) :
    evaluateDivorceClauseRevocation reading
      ⟨.gratuitousWaiver, true, true, false, false, true, true, true, true, true,
        some a, none, some e⟩ = .undetermined := by
  have h := art541_missing_known_day_within_five_years_undetermined a e hae h5
  simp [evaluateDivorceClauseRevocation, h]

/-- 规格定理：撤销权尚未行使（`exerciseDay = none`）时恒返回 `.unexercised`，
与处分样态、参照要件、裁量层无关（复用 `CreditorRevocation` 首分支短路）。 -/
theorem art3_unexercised_bridge
    (reading : Art3ConsiderationReading) (act : DivorceClauseAct)
    (impairs knew rel cu courtS o ch f x : Bool) (a k : Option Nat) :
    evaluateDivorceClauseRevocation reading
      ⟨act, impairs, knew, rel, cu, courtS, o, ch, f, x, a, k, none⟩ = .unexercised := by
  simp [evaluateDivorceClauseRevocation, evaluateRevocationPeriod]

/-! ## 三、裁量分歧：两口径内核并列（反隐藏冲突铁律） -/

/-- 参照已成立且期间及时之适用域。 -/
abbrev ReferredTimelyDomain (inp : DivorceClauseRevocationInput) : Prop :=
  evaluateRevocationPeriod ⟨inp.actDay, inp.knownDay, inp.exerciseDay⟩ = .timely ∧
  hasReferralRevocationRight inp = true

/-- 口径 A 下支持。 -/
abbrev SupportedUnderReadingA (inp : DivorceClauseRevocationInput) : Prop :=
  evaluateDivorceClauseRevocation .limitsDiscretionA inp = .referredSupported

/-- 口径 B 下支持。 -/
abbrev SupportedUnderReadingB (inp : DivorceClauseRevocationInput) : Prop :=
  evaluateDivorceClauseRevocation .independentFilterB inp = .referredSupported

/-- 反隐藏冲突核心对比定理（内核 `CnLaw.Interpretation.DisagreeOn`）：
第 3 条「综合考虑……依法予以支持」的两种合法解释口径，在
「无偿放弃全部应得份额 + 影响债权实现 + 期间及时 + 法院综合裁量不予支持」情形下
给出相反结论：口径 A 应支持，口径 B 不予支持。
本条系司法解释内部裁量结构之法学复核议题（`interpretiveGap`），交由司法解释配套案例
或后续规范收敛；本模块不裁决两口径。 -/
theorem art3_consideration_readings_disagree :
    CnLaw.Interpretation.DisagreeOn ReferredTimelyDomain SupportedUnderReadingA SupportedUnderReadingB := by
  refine ⟨⟨.gratuitousWaiver, true, false, false, false, false, false, false, false, false,
    some 0, some 200, some 400⟩, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> decide

/-- 规格定理：裁量分歧仅在「参照成立 + 期间及时」时发生——参照不成立的两口径结论恒同判
`.notEstablished`，期间消灭/未行使/无法核验时两口径亦同判。 -/
theorem art3_not_established_independent_of_reading
    (reading₁ reading₂ : Art3ConsiderationReading) (inp : DivorceClauseRevocationInput)
    (hper : evaluateRevocationPeriod ⟨inp.actDay, inp.knownDay, inp.exerciseDay⟩ = .timely)
    (h : hasReferralRevocationRight inp = false) :
    evaluateDivorceClauseRevocation reading₁ inp = .notEstablished ∧
    evaluateDivorceClauseRevocation reading₂ inp = .notEstablished := by
  simp [evaluateDivorceClauseRevocation, hper, h]

/-- 同案双口径算例：参照成立 + 期间及时时，口径 B 随法院裁量结论在支持与不支持间切换
（口径 A 恒支持）——四因素的分量由裁量层吸收，不反流要件层。 -/
theorem art3_same_case_reading_B_supports :
    evaluateDivorceClauseRevocation .independentFilterB
      ⟨.gratuitousWaiver, true, false, false, false, true, false, false, false, false,
        some 0, some 200, some 400⟩ = .referredSupported := by
  decide

theorem art3_same_case_reading_B_denies :
    evaluateDivorceClauseRevocation .independentFilterB
      ⟨.gratuitousWaiver, true, false, false, false, false, false, false, false, false,
        some 0, some 200, some 400⟩ = .referredDeniedByConsideration := by
  decide

/-! ## 四、撤销效果桥接（第 542 条） -/

/-- 效果桥接：被撤销的离婚协议财产分割条款自始没有法律约束力；未被撤销的条款保持有效。
直接复用 `CreditorRevocation.isBindingAfterRevocation`，不做平行重实现。 -/
theorem art3_art542_effect_bridge :
    isBindingAfterRevocation true = false ∧
    isBindingAfterRevocation false = true :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.DivorceAgreementCreditorRevocation
