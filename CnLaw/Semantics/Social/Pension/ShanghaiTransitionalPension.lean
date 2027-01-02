import CnLaw.Generated.Social.ShanghaiEnterprisePensionNotice
import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 上海企业职工过渡性养老金 · 沪人社规〔2026〕16号第三至第五部分

Apply to claims filed in the notice's effective window, with Shanghai confirmed
as the place of benefit receipt. Eligibility, the applicable wage, credited
service and the corresponding bookkeeping total are established inputs.
-/

namespace CnLaw.Semantics.ShanghaiTransitionalPension

open CnLaw.Interpretation
open CnLaw.Semantics.OrganizationAuthority (isValidYmd)

@[legal_auxiliary "沪人社规〔2026〕16号生效期与适用范围元数据，供核对版本窗口"]
def basis : AuthorityBasis :=
  ⟨.adminNormative, Generated.ShanghaiEnterprisePensionNotice.statute.titleZh,
    "沪人社规〔2026〕16号", some 20260816, some 20310816,
    "上海市为待遇领取地；企业职工过渡性养老金；第三至第五部分"⟩

@[legal_model, legal_non_action] inductive BenefitLocation where
  | shanghai
  | elsewhere
  deriving DecidableEq, BEq, Repr

attribute [legal_auxiliary "待遇领取地确认在上海的输入枚举取值"] BenefitLocation.shanghai
attribute [legal_auxiliary "待遇领取地不在上海的输入枚举取值"] BenefitLocation.elsewhere

@[legal_model] structure Claim where
  /-- Confirmed calendar date of the application procedures, not the first payment date. -/
  applicationDay : Option Nat := none
  benefitLocation : Option BenefitLocation := none
  /-- Enterprise employee basic pension participation and other Part I entitlement
  conditions, independently checked. Location is supplied separately. -/
  basicConditionsMet : Option Bool := none
  workedByEndOf1992 : Option Bool := none
  /-- The confirmed pre-1993 deemed contribution period in units of 1/10000 year. -/
  deemedYears10000 : Option Nat := none
  /-- Shanghai's applicable preceding-year full-coverage urban-unit average monthly wage. -/
  averageWageFen : Option Nat := none
  /-- The confirmed corresponding 1993–1997 bookkeeping total at application,
  as determined after any applicable make-up contributions. Not the account balance. -/
  bookedTotalFen : Option Nat := none

/-- All intermediate amounts are integer numerators in this common unit per fen.
It is a common multiple of 250 × 10000 (1.2% and the year scale) and 120. -/
@[legal_auxiliary "精确整数计价共同分母（每分对应 7,500,000 个核算单位），消除浮点误差"]
def unitsPerFen : Nat := 7_500_000

@[legal_model] structure MonthlyAmounts where
  deemedNum : Nat
  bookedNum : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "合并视同缴费与虚账实记两项精确分子"]
def MonthlyAmounts.totalNum (a : MonthlyAmounts) : Nat := a.deemedNum + a.bookedNum

/-- One ceiling on the exact combined amount. An exact jiao is unchanged. -/
@[legal_auxiliary "对合并后的精确金额统一执行见分进角上取整"]
def roundToJiaoFen (num : Nat) : Nat :=
  ((num + (10 * unitsPerFen - 1)) / (10 * unitsPerFen)) * 10

@[legal_auxiliary "对合并总额执行见分进角后的应付分值"]
def MonthlyAmounts.payableFen (a : MonthlyAmounts) : Nat := roundToJiaoFen a.totalNum

@[legal_auxiliary "以共同整数单位精确计算过渡性养老金两项分子"]
def calculate (years10000 wageFen bookedFen : Nat) : MonthlyAmounts :=
  ⟨9 * (wageFen * years10000), 62_500 * bookedFen⟩

@[legal_model, legal_non_action] inductive Result where
  | needsReview
  | outsideScope
  | assessed (amounts : MonthlyAmounts)
  deriving DecidableEq, Repr

attribute [legal_auxiliary "范围或金额事实缺失、日期非法或平均工资非正时的待核结果状态"] Result.needsReview
attribute [legal_auxiliary "不在有效期、非上海领取地或不满足基本/1992年前参保条件时的范围外状态"] Result.outsideScope
attribute [legal_auxiliary "完成精确金额计算后的核定结果状态"] Result.assessed

/-- Distinguish an established scope exclusion from incomplete facts.
Zero is a valid confirmed service or bookkeeping amount, but not a positive
citywide average wage. No other pension component is returned. -/
@[legal_auxiliary "区分范围外排除、待核缺失与确认后的过渡性养老金计发，供 LegalModel 包装引用"]
def assess (c : Claim) : Result :=
  match c.applicationDay, c.benefitLocation, c.basicConditionsMet, c.workedByEndOf1992 with
  | some day, some place, some eligible, some worked =>
    if !isValidYmd day then .needsReview
    else if !basis.activeOn day || !decide (place = .shanghai) || !eligible || !worked then .outsideScope
    else
      match c.deemedYears10000, c.averageWageFen, c.bookedTotalFen with
      | some years, some (wage + 1), some booked => .assessed (calculate years (wage + 1) booked)
      | _, _, _ => .needsReview
  | _, _, _, _ => .needsReview

/-- 沪人社规〔2026〕16号第三至第五部分：企业职工过渡性养老金计发与见分进角。 -/
@[legal_model] def transitionalPensionModel : LegalModel (Claim → Result) :=
  ⟨{ source := .inEdition Generated.EditionHistory.editionRef_shanghai_enterprise_pension_notice
        (ArticleId.body) "3"
        "过渡性养老金先按照本人1992年底以前视同缴费年限每满1年发给申领时上年度本市全口径城镇单位就业人员月平均工资的1.2%，再按照申领时本人1993年到1997年5年内个人账户储存额对应的“虚账实记”总额除以120，两者相加计发。"
     supporting :=
       [⟨.inEdition Generated.EditionHistory.editionRef_shanghai_enterprise_pension_notice
           (ArticleId.body) "4"
           "四、按照本通知规定计发的基础养老金、个人账户养老金以及过渡性养老金，分别见分进角。",
         .relatedProvision,
         "确认过渡性养老金合并后执行见分进角。"⟩,
        ⟨.inEdition Generated.EditionHistory.editionRef_shanghai_enterprise_pension_notice
           (ArticleId.body) "5"
           "五、本通知自2026年8月16日起实施，有效期至2031年8月15日。",
         .relatedProvision,
         "限定本通知的有效申领日期窗口（含首尾两日）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对1992年底前参加工作、待遇领取地在上海且满足基本条件并在有效期内申领的人员，按视同缴费年限×平均工资×1.2%与1993—1997年虚账实记总额÷120相加后统一见分进角；事实缺失或平均工资非正时保持待核。"
     scopeNote := "仅建模沪人社规〔2026〕16号第三至第五部分过渡性养老金计发；不扩展至其他省市或基础/个人账户养老金。"
     externalFacts := ["申领手续办理日、待遇领取地、基本条件满足与1992年底前参加工作确认、1992年底前视同缴费年限（万分之年）、上年度本市全口径城镇单位就业人员月平均工资（分）及1993—1997年虚账实记总额（分）。"] },
   assess⟩

@[legal_auxiliary "核对 EditionHistory 中的沪人社规〔2026〕16号版别窗口与 basis 一致"]
theorem edition_window_matches :
    Generated.EditionHistory.versions.any (fun v =>
      v.corpusId == Generated.ShanghaiEnterprisePensionNotice.statute.id &&
      some v.firstDay == basis.effectiveDate &&
      v.ending.map Prod.fst == basis.endDate &&
      v.ending.map Prod.snd == some .expired) = true := by decide +kernel

/-- Cross-multiplication establishes each exact statutory component in fen. -/
@[legal_auxiliary "纯算术交叉相乘定理：验证两项分子的精确分值比例"]
theorem components_exact (years wage booked : Nat) :
    (calculate years wage booked).deemedNum * (250 * 10000) =
      3 * (wage * years) * unitsPerFen ∧
    (calculate years wage booked).bookedNum * 120 = booked * unitsPerFen := by
  constructor
  · simp only [calculate, unitsPerFen, Nat.mul_comm _ (250 * 10000),
      Nat.mul_comm _ 7500000, ← Nat.mul_assoc]
  · simp only [calculate, unitsPerFen, Nat.mul_comm _ 120, Nat.mul_comm booked 7500000,
      ← Nat.mul_assoc]

/-- Payable fen are the least whole-jiao amount covering the exact pre-rounding amount. -/
@[legal_auxiliary "纯算术取整定理：见分进角结果为不小于精确额的最小整角"]
theorem rounding_least (num : Nat) :
    roundToJiaoFen num % 10 = 0 ∧
    num ≤ roundToJiaoFen num * unitsPerFen ∧
    ∀ jiao : Nat, num ≤ jiao * 10 * unitsPerFen → roundToJiaoFen num ≤ jiao * 10 := by
  simp only [roundToJiaoFen, unitsPerFen]
  constructor
  · omega
  constructor
  · omega
  · intro jiao h
    omega

@[legal_auxiliary "纯算术边界定理：整角金额取整后保持不变"]
theorem exact_jiao_unchanged (jiao : Nat) :
    roundToJiaoFen (jiao * 10 * unitsPerFen) = jiao * 10 := by
  simp only [roundToJiaoFen, unitsPerFen]
  omega

@[legal_auxiliary "纯算术边界定理：超过整角一分进至下一角"]
theorem one_fen_advances_next_jiao (jiao : Nat) :
    roundToJiaoFen ((10 * jiao + 1) * unitsPerFen) = 10 * (jiao + 1) := by
  simp only [roundToJiaoFen, unitsPerFen]
  omega

/-- Preserve a positive sub-fen remainder when the exact amount is just over a jiao. -/
@[legal_auxiliary "纯算术边界定理：存在正的亚分余数时仍进至下一角"]
theorem subfen_remainder_advances_next_jiao (jiao remainder : Nat)
    (hpos : 0 < remainder) (hsmall : remainder < unitsPerFen) :
    roundToJiaoFen (jiao * 10 * unitsPerFen + remainder) = 10 * (jiao + 1) := by
  simp only [roundToJiaoFen, unitsPerFen] at *
  omega

theorem missing_scope_requires_review (c : Claim)
    (h : c.applicationDay = none ∨ c.benefitLocation = none ∨
      c.basicConditionsMet = none ∨ c.workedByEndOf1992 = none) :
    assess c = .needsReview := by
  rcases h with h | h | h | h
  all_goals simp [assess, h] <;> split <;> rfl

theorem invalid_application_day_requires_review (c : Claim) (day : Nat)
    (hd : c.applicationDay = some day) (h : isValidYmd day = false) :
    assess c = .needsReview := by
  cases hl : c.benefitLocation <;> cases he : c.basicConditionsMet <;>
    cases hw : c.workedByEndOf1992 <;> simp [assess, hd, hl, he, hw, h]

theorem scope_excluded (c : Claim) (day : Nat) (place : BenefitLocation) (eligible worked : Bool)
    (hd : c.applicationDay = some day) (hl : c.benefitLocation = some place)
    (he : c.basicConditionsMet = some eligible) (hw : c.workedByEndOf1992 = some worked)
    (hv : isValidYmd day = true)
    (h : day < 20260816 ∨ 20310816 ≤ day ∨ place = .elsewhere ∨
      eligible = false ∨ worked = false) :
    assess c = .outsideScope := by
  rcases h with h | h | h | h | h
  · simp [assess, hd, hl, he, hw, hv, basis, AuthorityBasis.activeOn, Nat.not_le.mpr h]
  · simp [assess, hd, hl, he, hw, hv, basis, AuthorityBasis.activeOn, Nat.not_lt.mpr h]
  all_goals simp [assess, hd, hl, he, hw, hv, h]

theorem missing_amount_requires_review (c : Claim) (day : Nat)
    (hd : c.applicationDay = some day) (hv : isValidYmd day = true)
    (ha : basis.activeOn day = true) (hl : c.benefitLocation = some .shanghai)
    (he : c.basicConditionsMet = some true) (hw : c.workedByEndOf1992 = some true)
    (h : c.deemedYears10000 = none ∨ c.averageWageFen = none ∨
      c.averageWageFen = some 0 ∨ c.bookedTotalFen = none) :
    assess c = .needsReview := by
  rcases h with h | h | h | h
  all_goals
    cases hy : c.deemedYears10000 <;> cases hb : c.bookedTotalFen <;>
      simp_all [assess]

theorem confirmed_amount (day years wage booked : Nat)
    (hv : isValidYmd day = true) (ha : basis.activeOn day = true) :
    assess ⟨some day, some .shanghai, some true, some true, some years, some (wage + 1),
      some booked⟩ = .assessed (calculate years (wage + 1) booked) := by
  simp [assess, hv, ha]

theorem confirmed_zero_components (day wage : Nat)
    (hv : isValidYmd day = true) (ha : basis.activeOn day = true) :
    assess ⟨some day, some .shanghai, some true, some true, some 0, some (wage + 1),
      some 0⟩ = .assessed ⟨0, 0⟩ ∧ (MonthlyAmounts.mk 0 0).payableFen = 0 := by
  simp [confirmed_amount, hv, ha, calculate, MonthlyAmounts.payableFen,
    MonthlyAmounts.totalNum, roundToJiaoFen, unitsPerFen]

@[legal_auxiliary "固定边界核验用例输入"]
def exampleClaim : Claim where
  applicationDay := some 20260816
  benefitLocation := some .shanghai
  basicConditionsMet := some true
  workedByEndOf1992 := some true
  deemedYears10000 := some 50_000
  averageWageFen := some 1_200_000
  bookedTotalFen := some 2_400_600

theorem date_boundaries :
    assess { exampleClaim with applicationDay := some 20260815 } = .outsideScope ∧
    assess exampleClaim = .assessed (calculate 50_000 1_200_000 2_400_600) ∧
    assess { exampleClaim with applicationDay := some 20310815 } =
      .assessed (calculate 50_000 1_200_000 2_400_600) ∧
    assess { exampleClaim with applicationDay := some 20310816 } = .outsideScope := by decide

theorem example_amount :
    ∃ amounts, assess exampleClaim = .assessed amounts ∧
      amounts.deemedNum = 72_000 * unitsPerFen ∧ amounts.bookedNum = 20_005 * unitsPerFen ∧
      amounts.totalNum = 92_005 * unitsPerFen ∧ amounts.payableFen = 92_010 := by
  exact ⟨calculate 50_000 1_200_000 2_400_600, by decide⟩

end CnLaw.Semantics.ShanghaiTransitionalPension
