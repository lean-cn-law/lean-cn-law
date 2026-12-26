import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LawSource

/-!
# 《保险法》与《企业破产法》三项跨条文算术与顺位张力的 Lean 4 形式化证明

本模块承接对全国 300 部现行法律 2,079 组同主体规范张力候选的全量去重筛查，精选既有 770 项复核总清单
尚未收录、且官方逐字全文均已核对的三项民商法典型跨条文张力，逐字绑定仓内固定官方语料与关联司法解释，
在纯 Lean 4.36.0 内核中给出精确整数算术（“分”/交叉相乘）证明、单调性倒挂定理、正常对照、单字段翻转回归，
以及严格分域的 `CnLaw.Kernel.Interpretation` 多解释并列分析：

1. **《保险法》（2015 修正，2015-04-24 施行）第 32 条第 1–2 款 × 第 16 条第 2、4 款**：
   投保人故意虚报被保险人年龄但真实年龄符合合同约定的承保上限、且致实付保费低于应付保费时，
   第 32 条第 2 款要求不得解约而按实付/应付保费比例给付，第 16 条第 2、4 款则允许解约、给付 0 元且不退保费；
   且若对未超龄故意虚报强行适用第 16 条第 4 款（退费 0），将与超龄不可保情形适用第 32 条第 1 款（退还现金价值 > 0）
   构成严格的退费单调性倒挂。
2. **《保险法》第 42 条第 1 款第（三）项 × 第 43 条第 1–2 款（衔接《保险法司法解释（三）》第 16 条第 2 款）**：
   投保人与唯一受益人身份竞合并故意杀害被保险人时，第 43 条第 2 款触发受益权丧失并满足第 42 条第 1 款第（三）项
   导出全额保险金作为遗产给付，而第 43 条第 1 款及《保险法司法解释（三）》第 16 条第 2 款导出保险人不承担给付责任
   （满两年仅向被保险人继承人退还现金价值）。
3. **《企业破产法》（2006 通过，2007-06-01 施行）第 100 条第 2–3 款 × 第 103 条第 1–2 款**：
   和解协议因欺诈被裁定无效时，因第 100 条第 3 款强制禁止未申报债权人在执行期间行使权利（其执行期受偿恒为 0），
   在“静态全员口径”下第 103 条第 2 款“同等比例不予返还”保护盾整体坍塌归零；在“静态仅限已申报口径”下则破坏同顺位
   平等受偿原则；模块并列静态全员、静态仅已申报、动态清算均分三派口径并证成两两实质分歧。

全部证明严格遵守纯内核准则：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零顶层 `set_option maxRecDepth`、零自定义 `axiom`，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。全部结论作为待法学专家复核的规范张力对照，
不替代人类法学定性。
-/

namespace CnLaw.Findings.InsuranceBankruptcyTensionDiscoveries

open CnLaw.Interpretation
open CnLaw.LawSource

/-! ## 官方语料与关联司法解释逐字法源绑定 -/

def insurance2015Ref : CnLaw.Edition.Reference :=
  ⟨"cn_03_010", "2015-04-24"⟩

def bankruptcy2007Ref : CnLaw.Edition.Reference :=
  ⟨"cn_03_020", "2007-06-01"⟩

def insArt16Para4Source : SourceText :=
  SourceText.inEdition insurance2015Ref (ArticleId.ordinary 16) "4"
    "投保人故意不履行如实告知义务的，保险人对于合同解除前发生的保险事故，不承担赔偿或者给付保险金的责任，并不退还保险费。"

def insArt32Para1Source : SourceText :=
  SourceText.inEdition insurance2015Ref (ArticleId.ordinary 32) "1"
    "投保人申报的被保险人年龄不真实，并且其真实年龄不符合合同约定的年龄限制的，保险人可以解除合同，并按照合同约定退还保险单的现金价值。保险人行使合同解除权，适用本法第十六条第三款、第六款的规定。"

def insArt32Para2Source : SourceText :=
  SourceText.inEdition insurance2015Ref (ArticleId.ordinary 32) "2"
    "投保人申报的被保险人年龄不真实，致使投保人支付的保险费少于应付保险费的，保险人有权更正并要求投保人补交保险费，或者在给付保险金时按照实付保险费与应付保险费的比例支付。"

def insArt42Para1Source : SourceText :=
  SourceText.inEdition insurance2015Ref (ArticleId.ordinary 42) "1.3"
    "被保险人死亡后，有下列情形之一的，保险金作为被保险人的遗产，由保险人依照《中华人民共和国继承法》的规定履行给付保险金的义务：（三）受益人依法丧失受益权或者放弃受益权，没有其他受益人的。"

def insArt43Source : SourceText :=
  SourceText.inEdition insurance2015Ref (ArticleId.ordinary 43) "1"
    "投保人故意造成被保险人死亡、伤残或者疾病的，保险人不承担给付保险金的责任。投保人已交足二年以上保险费的，保险人应当按照合同约定向其他权利人退还保险单的现金价值。"

def spcInsInterp3Art16Para2Source : SourceText :=
  ⟨⟨.pending "spc-insurance-interp-3-2015" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）",
    "2015-12-01", ArticleId.ordinary 16, "2"⟩,
   "投保人故意造成被保险人死亡、伤残或者疾病，保险人依照保险法第四十三条规定退还保险单的现金价值的，其他权利人按照被保险人、被保险人继承人的顺序确定。"⟩

def bankArt100Para3Source : SourceText :=
  SourceText.inEdition bankruptcy2007Ref (ArticleId.ordinary 100) "3"
    "和解债权人未依照本法规定申报债权的，在和解协议执行期间不得行使权利；在和解协议执行完毕后，可以按照和解协议规定的清偿条件行使权利。"

def bankArt103Para2Source : SourceText :=
  SourceText.inEdition bankruptcy2007Ref (ArticleId.ordinary 103) "2"
    "有前款规定情形的，和解债权人因执行和解协议所受的清偿，在其他债权人所受清偿同等比例的范围内，不予返还。"

/-!
## 一、《保险法》第 32 条第 1–2 款 × 第 16 条第 2、4 款：
未超承保上限故意虚报年龄的规则碰撞与退费单调性倒挂
-/

/-- 人身保险年龄不真实申报场景（全部金额以精确整数“分”计）。 -/
structure LifeAgeMisstatementCase where
  trueAge : Nat
  declaredAge : Nat
  ageLimit : Nat
  paidPremFen : Nat
  duePremFen : Nat
  insuredSumFen : Nat
  cashValueFen : Nat
  isIntentional : Bool
  affectsRate : Bool
  withinStatutoryWindow : Bool -- 未逾第16条第3款两年不可抗辩期及30日除斥期间
  deriving DecidableEq, Repr

/-- 合法输入前提：年龄申报不真实、实付保费为正且低于应付保费、保额与现金价值均为正且处于法定审查期内。 -/
def LifeAgeMisstatementCase.valid (c : LifeAgeMisstatementCase) : Prop :=
  c.trueAge ≠ c.declaredAge ∧
  0 < c.paidPremFen ∧ c.paidPremFen < c.duePremFen ∧
  0 < c.insuredSumFen ∧ 0 < c.cashValueFen ∧
  c.affectsRate = true ∧ c.withinStatutoryWindow = true

/-- 理赔与解约结果快照（分）。 -/
structure AgeClaimOutcome where
  canRescind : Bool
  payoutFen : Nat
  refundFen : Nat
  deriving DecidableEq, Repr

/-- 第 32 条特别法优位读法：
- 若真实年龄超承保上限（`trueAge > ageLimit`）：可依第 32 条第 1 款解约并退还保单现金价值；
- 若真实年龄未超限（`trueAge ≤ ageLimit`）：不得解约，按第 32 条第 2 款按实付/应付保费比例给付（精确向下取整分）。 -/
def evalAgeArt32Special (c : LifeAgeMisstatementCase) : AgeClaimOutcome :=
  if c.trueAge > c.ageLimit then
    { canRescind := true, payoutFen := 0, refundFen := c.cashValueFen }
  else
    { canRescind := false
      payoutFen := (c.insuredSumFen * c.paidPremFen) / c.duePremFen
      refundFen := 0 }

/-- 第 16 条故意欺诈优先读法（将第 32 条第 2 款限缩为非故意年龄误告）：
- 若真实年龄超限：适用第 32 条第 1 款解约并退还保单现金价值；
- 若真实年龄未超限但系故意虚报（`isIntentional = true`）：回落第 16 条第 2、4 款，可解约、给付 0 元且不退保费（`refundFen = 0`）；
- 若未超限且非故意：与第 32 条第 2 款一致。 -/
def evalAgeArt16IntentionalOverride (c : LifeAgeMisstatementCase) : AgeClaimOutcome :=
  if c.trueAge > c.ageLimit then
    { canRescind := true, payoutFen := 0, refundFen := c.cashValueFen }
  else if c.isIntentional then
    { canRescind := true, payoutFen := 0, refundFen := 0 }
  else
    { canRescind := false
      payoutFen := (c.insuredSumFen * c.paidPremFen) / c.duePremFen
      refundFen := 0 }

/-- 典型反例见证：承保上限 60 岁，真实年龄 55 岁（可保）故意虚报 35 岁，实付 4,000 元、应付 10,000 元、保额 100 万元、现价 2,000 元。 -/
def insurableIntentionalWitness : LifeAgeMisstatementCase :=
  { trueAge := 55
    declaredAge := 35
    ageLimit := 60
    paidPremFen := 400_000
    duePremFen := 1_000_000
    insuredSumFen := 100_000_000
    cashValueFen := 200_000
    isIntentional := true
    affectsRate := true
    withinStatutoryWindow := true }

/-- 仅将真实年龄改为 65 岁（超龄不可保）的对比见证（其余金额、主观故意与期间字段完全相同）。 -/
def uninsurableIntentionalWitness : LifeAgeMisstatementCase :=
  { insurableIntentionalWitness with trueAge := 65 }

/-- 1. 未超龄故意虚报年龄的直接规则碰撞定理：
在同一可保故意虚报见证下，第 32 条第 2 款禁止解约并须比例给付 40 万元（`40_000_000` 分），
而第 16 条第 2、4 款允许解约且给付 0 元。 -/
theorem insurance_art32_art16_deliberate_age_misstatement_clash :
    insurableIntentionalWitness.valid ∧
    (evalAgeArt32Special insurableIntentionalWitness).canRescind = false ∧
    (evalAgeArt32Special insurableIntentionalWitness).payoutFen = 40_000_000 ∧
    (evalAgeArt16IntentionalOverride insurableIntentionalWitness).canRescind = true ∧
    (evalAgeArt16IntentionalOverride insurableIntentionalWitness).payoutFen = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [LifeAgeMisstatementCase.valid, insurableIntentionalWitness]
  · decide
  · decide
  · decide
  · decide

/-- 2. 退费单调性倒挂定理：
在“未超龄故意虚报适用第 16 条第 4 款”的路径下，比较仅真实年龄不同的两位故意虚报投保人：
可保风险（55 岁 ≤ 60 岁）被全额没收保费（`refundFen = 0`），而更严重的超龄不可保风险（65 岁 > 60 岁）
反而依第 32 条第 1 款获退保单现金价值（`refundFen = 200_000 > 0`），形成严格的轻重倒挂。 -/
theorem insurance_art32_art16_refund_monotonicity_inversion :
    insurableIntentionalWitness.trueAge ≤ insurableIntentionalWitness.ageLimit ∧
    uninsurableIntentionalWitness.trueAge > uninsurableIntentionalWitness.ageLimit ∧
    (evalAgeArt16IntentionalOverride insurableIntentionalWitness).refundFen <
    (evalAgeArt16IntentionalOverride uninsurableIntentionalWitness).refundFen := by
  decide

/-- 3. 正常无冲突对照：当投保人非故意误报年龄（`isIntentional = false`）时，两派读法对全部字段输出完全相同。 -/
theorem insurance_art32_art16_non_intentional_control
    (c : LifeAgeMisstatementCase) (hNoIntent : c.isIntentional = false) :
    evalAgeArt32Special c = evalAgeArt16IntentionalOverride c := by
  unfold evalAgeArt32Special evalAgeArt16IntentionalOverride
  split <;> simp [hNoIntent]

/-- 严格分域（仅限合法、未超龄、故意虚报）的两派多解释候选与非故意共识分支。 -/
def ageInsurableDisputedDomain (c : LifeAgeMisstatementCase) : Prop :=
  c.valid ∧ c.trueAge ≤ c.ageLimit ∧ c.isIntentional = true

def ageNonIntentionalAgreedCand : Candidate LifeAgeMisstatementCase :=
  { id := "insurance-art32-non-intentional-consensus"
    provisionId := "cn_03_010:32(2)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国保险法（2015年修正）第32条第2款（非故意年龄误告无争议适用）"
               effectiveDate := some 20150424
               scopeNote := "仅适用于未超承保年龄上限且非故意误报年龄的无争议情形" }
    status := .activeAuthoritative
    applies := fun c => c.valid ∧ c.trueAge ≤ c.ageLimit ∧ c.isIntentional = false
    holds := fun c => (evalAgeArt32Special c).canRescind = false }

def ageArt32SpecialCand : Candidate LifeAgeMisstatementCase :=
  { id := "insurance-art32-lex-specialis-bars-rescission"
    provisionId := "cn_03_010:32(2)+16(4)"
    methods := [.literal, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "第32条特别法优位读法：未超龄年龄不真实一律适用第32条第2款比例赔付，排除第16条第4款解除权"
               effectiveDate := some 20150424
               scopeNote := "仅适用于未超龄故意虚报年龄的争议域" }
    status := .admissibleOpen
    applies := ageInsurableDisputedDomain
    holds := fun c => (evalAgeArt32Special c).canRescind = false }

def ageArt16FraudOverrideCand : Candidate LifeAgeMisstatementCase :=
  { id := "insurance-art16-4-intentional-fraud-override"
    provisionId := "cn_03_010:32(2)+16(4)"
    methods := [.purposive, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "主观状态限缩读法：第32条第2款仅规制过失/善意误告，故意虚报适用第16条第2、4款解除且不退费"
               effectiveDate := some 20150424
               scopeNote := "仅适用于未超龄故意虚报年龄的争议域；伴随与第32条第1款超龄退现价的倒挂张力" }
    status := .admissibleOpen
    applies := ageInsurableDisputedDomain
    holds := fun c => (evalAgeArt16IntentionalOverride c).canRescind = false }

/-- 4. 仅翻转 `isIntentional` 字段的回归证明：
- `isIntentional = false` 时：争议候选均退出适用域，现行规则集给出唯一不得解约结论（`ConclusionAt ... True`）；
- 仅将 `isIntentional` 翻转为 `true` 后：落入争议域，第 32 条优位与第 16 条优先得出相反结论。 -/
theorem insurance_art32_art16_intentional_toggle_regression :
    let cUnintentional : LifeAgeMisstatementCase := { insurableIntentionalWitness with isIntentional := false }
    (¬ ageArt32SpecialCand.applies cUnintentional ∧
      ¬ ageArt16FraudOverrideCand.applies cUnintentional ∧
      ConclusionAt [ageNonIntentionalAgreedCand, ageArt32SpecialCand, ageArt16FraudOverrideCand]
        20261225 cUnintentional True) ∧
    (ageArt32SpecialCand.holds insurableIntentionalWitness ∧
      ¬ ageArt16FraudOverrideCand.holds insurableIntentionalWitness) := by
  dsimp only
  have hUValid : ({ insurableIntentionalWitness with isIntentional := false } : LifeAgeMisstatementCase).valid := by
    simp [LifeAgeMisstatementCase.valid, insurableIntentionalWitness]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h.2.2
  · intro h; exact Bool.noConfusion h.2.2
  · refine ⟨⟨ageNonIntentionalAgreedCand, by simp, ⟨rfl, by decide, ⟨hUValid, by decide, rfl⟩⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => by simp [ageNonIntentionalAgreedCand, evalAgeArt32Special, insurableIntentionalWitness]⟩
    · exact False.elim (Bool.noConfusion hElig.2.2.2.2)
    · exact False.elim (Bool.noConfusion hElig.2.2.2.2)
  · simp [ageArt32SpecialCand, evalAgeArt32Special, insurableIntentionalWitness]
  · simp [ageArt16FraudOverrideCand, evalAgeArt16IntentionalOverride, insurableIntentionalWitness]

/-- 5. 精确分歧定理：在未超龄故意虚报域内，第 32 条特别法优位与第 16 条故意欺诈优先必然对解除权给出相反结论。 -/
theorem insurance_art32_art16_interpretations_disagree_exact :
    DisagreeOn ageInsurableDisputedDomain
      ageArt32SpecialCand.holds ageArt16FraudOverrideCand.holds ∧
    (∀ c : LifeAgeMisstatementCase, ageInsurableDisputedDomain c →
      ageArt32SpecialCand.holds c ∧ ¬ ageArt16FraudOverrideCand.holds c) := by
  refine ⟨⟨insurableIntentionalWitness,
    ⟨by simp [LifeAgeMisstatementCase.valid, insurableIntentionalWitness], by decide, rfl⟩,
    Or.inl ⟨by simp [ageArt32SpecialCand, evalAgeArt32Special, insurableIntentionalWitness],
            by simp [ageArt16FraudOverrideCand, evalAgeArt16IntentionalOverride, insurableIntentionalWitness]⟩⟩, ?_⟩
  intro c ⟨_, hLe, hInt⟩
  have hNotGt : ¬ (c.trueAge > c.ageLimit) := Nat.not_lt.mpr hLe
  constructor
  · simp [ageArt32SpecialCand, evalAgeArt32Special, hNotGt]
  · simp [ageArt16FraudOverrideCand, evalAgeArt16IntentionalOverride, hNotGt, hInt]

/-!
## 二、《保险法》第 42 条第 1 款第（三）项 × 第 43 条第 1–2 款
（衔接《保险法司法解释（三）》第 16 条第 2 款）：投保人与唯一受益人竞合故意杀害被保险人
-/

/-- 人身保险故意杀害被保险人主体角色模型。 -/
structure LifeMurderIdentityCase where
  actorIsPolicyholder : Bool     -- 行为人是否为投保人
  actorIsSoleBeneficiary : Bool  -- 行为人是否为唯一受益人（无其他受益人）
  intentionalKill : Bool         -- 是否故意造成被保险人死亡
  premiumPaidTwoYears : Bool     -- 是否已交足二年以上保险费（决定是否依第43条第1款与解释三第16条退现价）
  deriving DecidableEq, Repr

/-- 第 43 条第 1 款字面免责触发：投保人故意造成被保险人死亡，保险人不承担给付保险金责任。 -/
def art43Para1ExemptsBenefit (c : LifeMurderIdentityCase) : Prop :=
  c.actorIsPolicyholder = true ∧ c.intentionalKill = true

/-- 第 43 条第 2 款 → 第 42 条第 1 款第（三）项字面全额遗产给付触发：
唯一受益人故意造成被保险人死亡而依法丧失受益权且无其他受益人，保险金作为被保险人遗产由保险人给付。 -/
def art42Item3MandatesEstateBenefit (c : LifeMurderIdentityCase) : Prop :=
  c.actorIsSoleBeneficiary = true ∧ c.intentionalKill = true

/-- 读法 A（第 43 条第 1 款免责前置优先，配合解释三第 16 条第 2 款退现价）：
只要行为人是投保人，保险人即免除保险金给付责任；仅在行为人不是投保人而是唯一受益人时转入第 42 条遗产全额给付。 -/
def murderMustPayFullBenefit_Art43First (c : LifeMurderIdentityCase) : Bool :=
  c.intentionalKill && c.actorIsSoleBeneficiary && !c.actorIsPolicyholder

/-- 读法 B（第 42 条第 1 款第（三）项保护无辜被保险人继承人优先）：
只要唯一受益人丧失受益权且无其他受益人，保险金即作为被保险人遗产由保险人给付（不因凶手同时为投保人而剥夺无辜继承人保障）。 -/
def murderMustPayFullBenefit_Art42First (c : LifeMurderIdentityCase) : Bool :=
  c.intentionalKill && c.actorIsSoleBeneficiary

/-- 6. 身份竞合直接冲突定理：当投保人与唯一受益人为同一人且故意杀害被保险人时，
第 42 条第 1 款第（三）项全额遗产给付义务与第 43 条第 1 款保险人免责同时成立。 -/
theorem insurance_art42_art43_identity_overlap_clash :
    ∃ c : LifeMurderIdentityCase,
      art42Item3MandatesEstateBenefit c ∧ art43Para1ExemptsBenefit c := by
  exact ⟨⟨true, true, true, false⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- 7. 正常无冲突对照：当投保人与唯一受益人分属不同主体（`actorIsPolicyholder = false`）时，
第 43 条第 1 款不触发，两派优先序读法均一致判定保险金作为被保险人遗产全额给付。 -/
theorem insurance_art42_art43_distinct_actor_control
    (c : LifeMurderIdentityCase)
    (hNotPol : c.actorIsPolicyholder = false) :
    ¬ art43Para1ExemptsBenefit c ∧
    murderMustPayFullBenefit_Art43First c = murderMustPayFullBenefit_Art42First c := by
  constructor
  · intro h; simp [art43Para1ExemptsBenefit, hNotPol] at h
  · simp [murderMustPayFullBenefit_Art43First, murderMustPayFullBenefit_Art42First, hNotPol]

/-- 严格分域的身份竞合候选与非竞合共识分支。 -/
def murderOverlapDomain (c : LifeMurderIdentityCase) : Prop :=
  c.actorIsPolicyholder = true ∧ c.actorIsSoleBeneficiary = true ∧ c.intentionalKill = true

def murderDistinctBeneficiaryAgreedCand : Candidate LifeMurderIdentityCase :=
  { id := "insurance-art42-1-3-distinct-beneficiary-consensus"
    provisionId := "cn_03_010:42(1)(3)+43(2)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国保险法（2015年修正）第42条第1款第3项、第43条第2款（非投保人唯一受益人加害无争议适用）"
               effectiveDate := some 20150424
               scopeNote := "仅适用于唯一受益人非投保人时的无争议遗产给付情形" }
    status := .activeAuthoritative
    applies := fun c => c.actorIsPolicyholder = false ∧ c.actorIsSoleBeneficiary = true ∧ c.intentionalKill = true
    holds := fun _ => True }

def murderArt43PriorityCand : Candidate LifeMurderIdentityCase :=
  { id := "insurance-art43-1-exemption-priority-on-overlap"
    provisionId := "cn_03_010:42(1)(3)+43(1)"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "第43条第1款免责前置优先读法（衔接法释〔2015〕21号第16条第2款退还现价顺位）"
               effectiveDate := some 20151201
               scopeNote := "仅适用于投保人与唯一受益人竞合故意加害的争议域" }
    status := .admissibleOpen
    applies := murderOverlapDomain
    holds := fun c => murderMustPayFullBenefit_Art43First c = true }

def murderArt42EstatePriorityCand : Candidate LifeMurderIdentityCase :=
  { id := "insurance-art42-1-3-estate-protection-priority-on-overlap"
    provisionId := "cn_03_010:42(1)(3)+43(1)"
    methods := [.literal, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "第42条第1款第3项遗产保护优先读法（避免因凶手兼任投保人剥夺无辜被保险人继承人全额保障）"
               effectiveDate := some 20150424
               scopeNote := "仅适用于投保人与唯一受益人竞合故意加害的争议域" }
    status := .admissibleOpen
    applies := murderOverlapDomain
    holds := fun c => murderMustPayFullBenefit_Art42First c = true }

/-- 8. 仅翻转 `actorIsPolicyholder` 字段的回归证明：
非投保人唯一受益人加害时（`false`），争议候选退出、共识分支给出唯一全额给付结论；
仅翻转 `actorIsPolicyholder := true` 形成身份竞合后，两派优先序读法立即分裂。 -/
theorem insurance_art42_art43_policyholder_toggle_regression :
    let cDistinct : LifeMurderIdentityCase := ⟨false, true, true, true⟩
    let cOverlap : LifeMurderIdentityCase := { cDistinct with actorIsPolicyholder := true }
    (¬ murderArt43PriorityCand.applies cDistinct ∧
      ¬ murderArt42EstatePriorityCand.applies cDistinct ∧
      ConclusionAt [murderDistinctBeneficiaryAgreedCand, murderArt43PriorityCand, murderArt42EstatePriorityCand]
        20261225 cDistinct True) ∧
    (¬ murderArt43PriorityCand.holds cOverlap ∧ murderArt42EstatePriorityCand.holds cOverlap) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h.1
  · intro h; exact Bool.noConfusion h.1
  · refine ⟨⟨murderDistinctBeneficiaryAgreedCand, by simp, ⟨rfl, by decide, ⟨rfl, rfl, rfl⟩⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => trivial⟩
    · exact False.elim (Bool.noConfusion hElig.2.2.1)
    · exact False.elim (Bool.noConfusion hElig.2.2.1)
  · simp [murderArt43PriorityCand, murderMustPayFullBenefit_Art43First]
  · simp [murderArt42EstatePriorityCand, murderMustPayFullBenefit_Art42First]

/-- 9. 身份竞合域上的两派优先序分歧定理。 -/
theorem insurance_art42_art43_interpretations_disagree :
    DisagreeOn murderOverlapDomain
      murderArt43PriorityCand.holds murderArt42EstatePriorityCand.holds := by
  refine ⟨⟨true, true, true, true⟩, ⟨rfl, rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
  · simp [murderArt42EstatePriorityCand, murderMustPayFullBenefit_Art42First]
  · simp [murderArt43PriorityCand, murderMustPayFullBenefit_Art43First]

/-- 10. 明文顺位补丁消解定理：在第 42 条第 1 款增补“除本法第四十三条第一款规定外”但书后，两款永不冲突。 -/
def art42Item3PatchedMandates (c : LifeMurderIdentityCase) : Prop :=
  art42Item3MandatesEstateBenefit c ∧ c.actorIsPolicyholder = false

theorem insurance_art42_art43_priority_patch_eliminates_clash (c : LifeMurderIdentityCase) :
    ¬ (art42Item3PatchedMandates c ∧ art43Para1ExemptsBenefit c) := by
  intro ⟨⟨_, hFalse⟩, ⟨hTrue, _⟩⟩
  rw [hFalse] at hTrue
  exact Bool.noConfusion hTrue

/-!
## 三、《企业破产法》第 100 条第 2–3 款 × 第 103 条第 1–2 款：
欺诈和解无效后“同等比例不予返还”的静态归零坍塌、平等受偿失衡与三派口径分离
-/

/-- 简化同额三债权人破产和解无效模型（所有金额以精确整数“分”计，三人各自拥有相等普通债权 `claimEachFen > 0`）：
- 甲、乙为已依法申报的和解债权人，在和解执行期间各已受偿 `declaredPaidFen`；
- 丙是否已申报由 `thirdDeclared` 控制；若 `thirdDeclared = false`，依第 100 条第 3 款在执行期间不得行使权利，
  故其执行期已受清偿 `thirdPaidFen` 必然为 0；
- 法院依第 103 条第 1 款裁定和解无效并宣告破产时，债务人尚余可供普通债权人分配的剩余破产财产 `remainingEstateFen`。 -/
structure CompositionInvalidCase where
  claimEachFen : Nat
  declaredPaidFen : Nat
  thirdDeclared : Bool
  thirdPaidFen : Nat
  remainingEstateFen : Nat
  deriving DecidableEq, Repr

/-- 合法输入约束（内嵌第 100 条第 3 款未申报债权人执行期禁权硬约束：`thirdDeclared = false → thirdPaidFen = 0`）。 -/
def CompositionInvalidCase.valid (c : CompositionInvalidCase) : Prop :=
  0 < c.claimEachFen ∧
  c.declaredPaidFen ≤ c.claimEachFen ∧
  c.thirdPaidFen ≤ c.claimEachFen ∧
  (c.thirdDeclared = false → c.thirdPaidFen = 0)

/-- 静态全员口径（裁定无效静态时点将第 103 条第 2 款“其他债权人”解释为全体和解债权人含未申报者丙）：
已申报债权人甲/乙可免予返还的上限为三人执行期已受清偿的最小值。 -/
def exemptStaticAllFen (c : CompositionInvalidCase) : Nat :=
  min c.declaredPaidFen c.thirdPaidFen

/-- 静态仅限已申报口径（仅以同为已申报的甲、乙互为参照）：甲、乙免予返还上限为 `declaredPaidFen`（返还 0）。 -/
def exemptStaticDeclaredOnlyFen (c : CompositionInvalidCase) : Nat :=
  c.declaredPaidFen

/-- 动态清算均分口径（将甲、乙已受清偿与剩余破产财产汇总为总池 `(2 * declaredPaidFen + thirdPaidFen + remainingEstateFen)`，
按三人相等债权平均分配后，允许甲、乙保留不超过最终清算均分额的部分）。 -/
def exemptDynamicPoolFen (c : CompositionInvalidCase) : Nat :=
  min c.declaredPaidFen ((2 * c.declaredPaidFen + c.thirdPaidFen + c.remainingEstateFen) / 3)

/-- 在“静态仅限已申报口径”下，甲、乙不返还已受清偿，剩余破产财产 `remainingEstateFen` 由三人继续分配或全部补给丙后的丙最高终获额
（即便剩余破产财产 100% 全部归丙，丙的最终受偿额也不超过 `thirdPaidFen + remainingEstateFen`）。 -/
def thirdMaxFinalUnderStaticDeclared (c : CompositionInvalidCase) : Nat :=
  c.thirdPaidFen + c.remainingEstateFen

/-- 11. 静态全员口径下的免责保护盾整体坍塌定理：
只要存在未申报和解债权人（`thirdDeclared = false`）并遵守第 100 条第 3 款执行期禁权，
在静态全员口径下，已申报债权人的免返还上限恒为 0（必须全额返还，第 103 条第 2 款“不予返还”保护盾被彻底抽空）。 -/
theorem bankruptcy_art100_art103_static_all_shield_collapses_zero
    (c : CompositionInvalidCase)
    (hValid : c.valid)
    (hUndeclared : c.thirdDeclared = false) :
    exemptStaticAllFen c = 0 := by
  have hZero : c.thirdPaidFen = 0 := hValid.2.2.2 hUndeclared
  simp [exemptStaticAllFen, hZero]

/-- 12. 静态仅限已申报口径破坏同顺位平等受偿定理：
当丙未申报且剩余破产财产严格小于已申报债权人已受清偿额（`remainingEstateFen < declaredPaidFen`）时，
即便将全部剩余破产财产独分给丙，遵守第 100 条第 3 款的丙最终受偿额仍严格低于已申报债权人保留的清偿额。 -/
theorem bankruptcy_art100_art103_static_declared_breaks_pari_passu
    (c : CompositionInvalidCase)
    (hValid : c.valid)
    (hUndeclared : c.thirdDeclared = false)
    (hShort : c.remainingEstateFen < c.declaredPaidFen) :
    thirdMaxFinalUnderStaticDeclared c < exemptStaticDeclaredOnlyFen c := by
  have hZero : c.thirdPaidFen = 0 := hValid.2.2.2 hUndeclared
  simp [thirdMaxFinalUnderStaticDeclared, exemptStaticDeclaredOnlyFen, hZero, hShort]

/-- 13. 正常无冲突对照：当全体债权人均已申报且已获同等比例清偿（`thirdPaidFen = declaredPaidFen`）时，
静态全员口径、静态仅已申报口径与动态清算均分口径给出的免返还额完全一致。 -/
theorem bankruptcy_art100_art103_all_declared_equal_control
    (c : CompositionInvalidCase)
    (hEq : c.thirdPaidFen = c.declaredPaidFen) :
    exemptStaticAllFen c = c.declaredPaidFen ∧
    exemptStaticDeclaredOnlyFen c = c.declaredPaidFen ∧
    exemptDynamicPoolFen c = c.declaredPaidFen := by
  refine ⟨?_, rfl, ?_⟩
  · simp [exemptStaticAllFen, hEq]
  · unfold exemptDynamicPoolFen
    rw [hEq]
    omega

/-- 典型反例见证：甲乙丙债权各 100 万元（`100_000_000` 分），甲乙已各受偿 30 万元（`30_000_000` 分），
丙未申报依第 100 条第 3 款受偿 0 元，和解无效后剩余破产财产 15 万元（`15_000_000` 分）：
- 静态全员口径免返还 = `0` 分（甲乙各须返还 30 万元）；
- 动态清算均分口径免返还 = `25_000_000` 分（总池 75 万元均分每人 25 万元，甲乙各返还 5 万元）；
- 静态仅已申报口径免返还 = `30_000_000` 分（甲乙各返还 0 元，丙最高仅得 15 万元）。 -/
def bankruptcyFraudWitness : CompositionInvalidCase :=
  { claimEachFen := 100_000_000
    declaredPaidFen := 30_000_000
    thirdDeclared := false
    thirdPaidFen := 0
    remainingEstateFen := 15_000_000 }

/-- 严格分域（存在未申报债权人且有已受偿及剩余财产不足补齐）的三派多解释候选（以“甲乙是否须返还部分或全部清偿”及具体返还阈值刻画）。 -/
def bankruptcyDisputedDomain (c : CompositionInvalidCase) : Prop :=
  c.valid ∧ c.thirdDeclared = false ∧ 0 < c.declaredPaidFen ∧ c.remainingEstateFen < c.declaredPaidFen

def bankStaticAllZeroCand : Candidate CompositionInvalidCase :=
  { id := "bankruptcy-art103-2-static-all-creditors-zero-shield"
    provisionId := "cn_03_020:100(3)+103(2)"
    methods := [.literal]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "静态全员口径：按裁定无效时点全体和解债权人（含未申报者）最低清偿比例（0%）计算免返还上限"
               effectiveDate := some 20070601
               scopeNote := "导致第103条第2款免返还保护盾整体归零" }
    status := .admissibleOpen
    applies := bankruptcyDisputedDomain
    holds := fun c => exemptStaticAllFen c = 0 }

def bankStaticDeclaredOnlyCand : Candidate CompositionInvalidCase :=
  { id := "bankruptcy-art103-2-static-declared-only-full-shield"
    provisionId := "cn_03_020:100(3)+103(2)"
    methods := [.systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "静态仅限已申报口径：仅以已申报和解债权人互为参照，免返还额等于已受清偿额"
               effectiveDate := some 20070601
               scopeNote := "剩余财产不足时破坏未申报普通债权人同顺位平等受偿" }
    status := .admissibleOpen
    applies := bankruptcyDisputedDomain
    holds := fun c => exemptStaticDeclaredOnlyFen c = 0 }

def bankDynamicLiquidationCand : Candidate CompositionInvalidCase :=
  { id := "bankruptcy-art103-2-dynamic-liquidation-equalization"
    provisionId := "cn_03_020:100(3)+103(2)"
    methods := [.purposive, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "动态清算均分口径：以转入清算后汇总返还款与剩余财产的最终同顺位分配比例为免返还上限"
               effectiveDate := some 20070601
               scopeNote := "平衡信赖保护与同顺位平等受偿，但需法定回算结算程序支撑" }
    status := .admissibleOpen
    applies := bankruptcyDisputedDomain
    holds := fun c => exemptDynamicPoolFen c = 0 }

/-- 14. 三派口径在具体算例上输出三组两两互不相等的精确免返还金额，且构成多解释分歧。 -/
theorem bankruptcy_art100_art103_three_readings_pairwise_disagree :
    bankruptcyFraudWitness.valid ∧
    exemptStaticAllFen bankruptcyFraudWitness = 0 ∧
    exemptDynamicPoolFen bankruptcyFraudWitness = 25_000_000 ∧
    exemptStaticDeclaredOnlyFen bankruptcyFraudWitness = 30_000_000 ∧
    DisagreeOn bankruptcyDisputedDomain
      bankStaticAllZeroCand.holds bankStaticDeclaredOnlyCand.holds ∧
    DisagreeOn bankruptcyDisputedDomain
      bankStaticAllZeroCand.holds bankDynamicLiquidationCand.holds := by
  have hDom : bankruptcyDisputedDomain bankruptcyFraudWitness := by
    refine ⟨?_, rfl, by decide, by decide⟩
    refine ⟨by decide, by decide, by decide, fun _ => rfl⟩
  refine ⟨hDom.1, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨bankruptcyFraudWitness, hDom, Or.inl ⟨by simp [bankStaticAllZeroCand, exemptStaticAllFen, bankruptcyFraudWitness],
      by simp [bankStaticDeclaredOnlyCand, exemptStaticDeclaredOnlyFen, bankruptcyFraudWitness]⟩⟩
  · refine ⟨bankruptcyFraudWitness, hDom, Or.inl ⟨by simp [bankStaticAllZeroCand, exemptStaticAllFen, bankruptcyFraudWitness],
      by simp [bankDynamicLiquidationCand, exemptDynamicPoolFen, bankruptcyFraudWitness]⟩⟩

/-- 15. 防单一返还口径夸大元定理（调用 `RobustPropertyOn`）：
在欺诈和解无效且存在未申报债权人的争议域内，既不能将“保护盾必然归零（全额返还）”宣称为跨解释稳健结论，
也不能将其否定宣称为跨解释稳健结论。 -/
theorem bankruptcy_art103_single_reading_not_robust :
    let cands := [bankStaticAllZeroCand, bankStaticDeclaredOnlyCand, bankDynamicLiquidationCand]
    (¬ RobustPropertyOn bankruptcyDisputedDomain cands
        (fun R => ∀ c, bankruptcyDisputedDomain c → R c)) ∧
    (¬ RobustPropertyOn bankruptcyDisputedDomain cands
        (fun R => ∀ c, bankruptcyDisputedDomain c → ¬ R c)) := by
  dsimp only
  have hDom : bankruptcyDisputedDomain bankruptcyFraudWitness := by
    refine ⟨⟨by decide, by decide, by decide, fun _ => rfl⟩, rfl, by decide, by decide⟩
  constructor
  · intro ⟨_, hAll⟩
    have hDecl := hAll bankStaticDeclaredOnlyCand (by simp) rfl (fun _ h => h)
    have hEq := hDecl bankruptcyFraudWitness hDom
    simp [bankStaticDeclaredOnlyCand, exemptStaticDeclaredOnlyFen, bankruptcyFraudWitness] at hEq
  · intro ⟨_, hAll⟩
    have hZero := hAll bankStaticAllZeroCand (by simp) rfl (fun _ h => h)
    exact hZero bankruptcyFraudWitness hDom (by simp [bankStaticAllZeroCand, exemptStaticAllFen, bankruptcyFraudWitness])

end CnLaw.Findings.InsuranceBankruptcyTensionDiscoveries
