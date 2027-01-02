import CnLaw.Generated.Social.ShanghaiEnterprisePensionNotice
import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 上海特殊工种提前申领养老金的工作年限条件 · 沪人社规〔2026〕16号一（二）

The national delayed-retirement measures, Art. 8, preserve conditional early
retirement. The aggregation rule here comes from Shanghai's notice, path [1, 2].
Only the service test is assessed for enterprise employee pension claims.
-/

namespace CnLaw.Semantics.ShanghaiSpecialWorkDuration

open CnLaw.Interpretation
open CnLaw.Semantics.OrganizationAuthority (isValidYmd)

@[legal_auxiliary "沪人社规〔2026〕16号生效期与适用范围元数据，供核对版本窗口"]
def basis : AuthorityBasis :=
  ⟨.adminNormative, Generated.ShanghaiEnterprisePensionNotice.statute.titleZh,
    "沪人社规〔2026〕16号", some 20260816, some 20310816,
    "上海市为待遇领取地；企业职工特殊工种提前申领；第一部分第（二）项"⟩

/-- Confirmed, non-overlapping actual months, pooled within each statutory tier.
Use zero for an absent tier and none for any unresolved classification or duration.
The inputs exclude converted service credits and assume the aggregation option. -/
@[legal_model] structure Claim where
  applicationDay : Option Nat := none
  shanghaiBenefitLocation : Option Bool := none
  heightOrHeavy : Option Nat := none
  undergroundOrHeat : Option Nat := none
  otherHarmful : Option Nat := none

@[legal_model, legal_non_action] inductive Result where
  | needsReview
  | outsideScope
  | assessed (durationMet : Bool)
  deriving DecidableEq, Repr

attribute [legal_auxiliary "范围或任职事实缺失、日期非法时的待核结果状态"] Result.needsReview
attribute [legal_auxiliary "不在有效期或非上海待遇领取地时的范围外状态"] Result.outsideScope
attribute [legal_auxiliary "完成工作年限核验后的判定结果状态"] Result.assessed

/-- The longest applicable requirement in months. Even the shortest tier needs
eight years, so a confirmed empty history cannot qualify. -/
@[legal_auxiliary "根据已确认的各档特殊工种任职情况计算最长的累计月数门槛"]
def requiredMonths (high middle : Nat) : Nat :=
  if high > 0 then 120 else if middle > 0 then 108 else 96

@[legal_auxiliary "比较合计实际工作月数是否达到最长适用门槛"]
def meets (high middle low : Nat) : Bool :=
  decide (requiredMonths high middle ≤ high + middle + low)

@[legal_auxiliary "按有效期、待遇领取地与三档月数完整性执行特殊工种提前申领年限判定，供 LegalModel 包装引用"]
def assess (c : Claim) : Result :=
  match c.applicationDay, c.shanghaiBenefitLocation with
  | some day, some localClaim =>
    if !isValidYmd day then .needsReview
    else if !basis.activeOn day || !localClaim then .outsideScope
    else
      match c.heightOrHeavy, c.undergroundOrHeat, c.otherHarmful with
      | some a, some b, some d => .assessed (meets a b d)
      | _, _, _ => .needsReview
  | _, _ => .needsReview

/-- 沪人社规〔2026〕16号第一部分第（二）项：特殊工种提前申领养老金的工作年限条件。 -/
@[legal_model] def specialWorkDurationModel : LegalModel (Claim → Result) :=
  ⟨{ source := .inEdition Generated.EditionHistory.editionRef_shanghai_enterprise_pension_notice
        (ArticleId.body) "1"
        "（二）按特殊工种提前办理申领养老金手续的人员，还需同时满足在高空和特别繁重体力劳动工种岗位上工作累计满10年、在井下和高温工种岗位上工作累计满9年、在其他有害身体健康工种岗位上工作累计满8年。曾经从事过两个及以上特殊工种的人员，可将两个及以上特殊工种的实际工作年限相加，申领基本养老金条件按从事特殊工种要求工作年限长的规定确定。"
     supporting :=
       [⟨.inEdition Generated.EditionHistory.editionRef_shanghai_enterprise_pension_notice
           (ArticleId.body) "5"
           "五、本通知自2026年8月16日起实施，有效期至2031年8月15日。",
         .relatedProvision,
         "用于限定沪人社规〔2026〕16号的有效申领日期窗口（含首尾两日）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "待遇领取地确认为上海且申领手续办理日在有效期内时，按所涉各档特殊工种中要求最长者（120/108/96个月）核验累计实际工作月数；范围事实或任职月数缺失、日期非法时保持待核。"
     scopeNote := "仅建模沪人社规〔2026〕16号第一部分第（二）项企业职工特殊工种提前申领工作年限条件；不含折算工龄，假设当事人选择累计相加口径。"
     externalFacts := ["申领手续办理日、待遇领取地是否为上海，以及高空/特别繁重、井下/高温、其他有害身体健康三档经确认且不重叠的实际工作月数。"] },
   assess⟩

@[legal_auxiliary "核对正文节点路径 [1, 2] 与 EditionHistory 中的沪人社规〔2026〕16号版别窗口"]
theorem edition_and_path :
    [1, 2] ∈ Generated.ShanghaiEnterprisePensionNotice.sec_0.childPaths ∧
    Generated.EditionHistory.versions.any (fun v =>
      v.corpusId == Generated.ShanghaiEnterprisePensionNotice.statute.id &&
      some v.firstDay == basis.effectiveDate &&
      v.ending.map Prod.fst == basis.endDate &&
      v.ending.map Prod.snd == some .expired) = true := by decide +kernel

/-- Equivalently, the same combined total must cover every represented tier. -/
@[legal_auxiliary "纯算术等价定理：累计月数须满足每一已出现档位的年限门槛"]
theorem longest_standard (a b d : Nat) :
    meets a b d = true ↔
      0 < a + b + d ∧
      (0 < a → 120 ≤ a + b + d) ∧
      (0 < b → 108 ≤ a + b + d) ∧
      (0 < d → 96 ≤ a + b + d) := by
  simp [meets, requiredMonths]
  split
  · omega
  · split <;> omega

@[legal_auxiliary "纯算术临界定理：差最后一个月不达标，补齐一个月后达标"]
theorem last_month (a b d : Nat) (h : a + b + d + 1 = requiredMonths a b) :
    meets a b d = false ∧ meets a b (d + 1) = true := by
  simp [meets] <;> omega

theorem missing_scope (c : Claim)
    (h : c.applicationDay = none ∨ c.shanghaiBenefitLocation = none) :
    assess c = .needsReview := by
  rcases h with h | h <;> simp [assess, h] <;> split <;> rfl

theorem invalid_day (day : Nat) (loc : Bool) (a b d : Option Nat)
    (h : isValidYmd day = false) :
    assess ⟨some day, some loc, a, b, d⟩ = .needsReview := by
  simp [assess, h]

theorem excluded (day : Nat) (loc : Bool) (a b d : Option Nat)
    (valid : isValidYmd day = true) (h : basis.activeOn day = false ∨ loc = false) :
    assess ⟨some day, some loc, a, b, d⟩ = .outsideScope := by
  rcases h with h | h <;> simp [assess, valid, h]

theorem missing_service (day : Nat) (a b d : Option Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true)
    (h : a = none ∨ b = none ∨ d = none) :
    assess ⟨some day, some true, a, b, d⟩ = .needsReview := by
  rcases h with h | h | h <;> simp [assess, valid, active, h] <;> split <;> rfl

theorem confirmed (day a b d : Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true) :
    assess ⟨some day, some true, some a, some b, some d⟩ = .assessed (meets a b d) := by
  simp [assess, valid, active]

theorem no_service (day : Nat)
    (valid : isValidYmd day = true) (active : basis.activeOn day = true) :
    assess ⟨some day, some true, some 0, some 0, some 0⟩ = .assessed false :=
  confirmed day 0 0 0 valid active

theorem height_and_underground :
    assess ⟨some 20260816, some true, some 60, some 59, some 0⟩ = .assessed false ∧
    assess ⟨some 20260816, some true, some 60, some 60, some 0⟩ = .assessed true := by
  decide

@[legal_auxiliary "核对 basis.activeOn 在 2026-08-16 与 2031-08-15 起止边界处的取值"]
theorem date_boundaries :
    basis.activeOn 20260815 = false ∧ basis.activeOn 20260816 = true ∧
    basis.activeOn 20310815 = true ∧ basis.activeOn 20310816 = false := by decide

end CnLaw.Semantics.ShanghaiSpecialWorkDuration
