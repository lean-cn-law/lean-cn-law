import CnLaw.Semantics.Economic.ResourceTax.ReliefConditions

/-!
# 《资源税法》稠油、高凝油减征的证据边界（经济法第 26、37 项）

2019-08-26 通过，2020-09-01 施行，第六条第二款第三项、第八条、第十六条第五、六项。
https://12366.chinatax.gov.cn/bzds/099/099-5-1.html
原文“每秒五十毫帕”与地层动力粘度单位不同。待核时不拿压力变化率与动力粘度比大小；
采用既有模型的毫帕秒解释时才比较数值。两者均不推定税务机关的实际处理。
仅问本项是否具备减征资格，不处理其他优惠择一。适用本法、测量值已知，
沿用原模型的整数精度，不对未给出的凝固点或密度补零。
-/

namespace CnLaw.Findings.NationalAudit.ResourceTaxOil
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.ResourceTax.ReliefConditions

inductive Reading where
  | unresolved
  | dynamic
  deriving DecidableEq

structure Sample where
  viscosityMilliPaS : Nat
  densityMgCm3 : Nat
  pourPointTenthC : Int
  separate : FactStatus
  accurate : FactStatus

/-- 密度与高凝油是独立路径。仅当两路都未达标时才需要解释粘度单位。 -/
def grade (r : Reading) (x : Sample) : FactStatus :=
  if isHighPourPointOil.expected x.pourPointTenthC then .established
  else match r with
    | .unresolved => if 920 ≤ x.densityMgCm3 then .established else .undetermined
    | .dynamic =>
      if isHeavyOil.expected x.viscosityMilliPaS x.densityMgCm3 then .established else .negated

def eligibility (r : Reading) (x : Sample) : FactStatus :=
  (grade r x).and (records.expected x.separate x.accurate)

theorem eligible_iff (r : Reading) (x : Sample) :
    eligibility r x = .established ↔
      (400 < x.pourPointTenthC ∨ 920 ≤ x.densityMgCm3 ∨
        (r = .dynamic ∧ 50 ≤ x.viscosityMilliPaS)) ∧
      x.separate = .established ∧ x.accurate = .established := by
  unfold eligibility
  rw [FactStatus.and_eq_established_iff]
  change (_ ∧ x.separate.and x.accurate = .established) ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases r <;> simp [grade, isHighPourPointOil_iff, isHeavyOil_iff] <;>
    grind

theorem ineligible_iff (r : Reading) (x : Sample) :
    eligibility r x = .negated ↔
      (x.pourPointTenthC ≤ 400 ∧ x.densityMgCm3 < 920 ∧
        r = .dynamic ∧ x.viscosityMilliPaS < 50) ∨
      x.separate = .negated ∨ x.accurate = .negated := by
  unfold eligibility
  rw [FactStatus.and_eq_negated_iff]
  change (_ ∨ x.separate.and x.accurate = .negated) ↔ _
  rw [FactStatus.and_eq_negated_iff]
  cases r <;> simp [grade, isHighPourPointOil_iff, isHeavyOil_iff] <;>
    grind

/-- 已确认资格才向原第六条模型输出 40%。未确认时保留 eligibility 的三态。 -/
theorem tier_iff (r : Reading) (x : Sample) :
    statutoryReductionTierModel.expected .heavyOrHighPourOil (grade r x)
      (records.expected x.separate x.accurate) = some 40 ↔
    eligibility r x = .established := by
  change (match eligibility r x with
    | .established => some (40 : Nat)
    | _ => none) = some 40 ↔ _
  cases eligibility r x <;> decide

/-- 精确刻画可以由待核转为确认减征的输入。核算未明不能被当作已满足。 -/
theorem unresolved_to_eligible_iff (x : Sample) :
    (eligibility .unresolved x = .undetermined ∧ eligibility .dynamic x = .established) ↔
    x.pourPointTenthC ≤ 400 ∧ x.densityMgCm3 < 920 ∧ 50 ≤ x.viscosityMilliPaS ∧
      x.separate = .established ∧ x.accurate = .established := by
  rw [eligible_iff]
  have h := eligible_iff .unresolved x
  have n := ineligible_iff .unresolved x
  cases e : eligibility .unresolved x <;> grind

/-- 如果两项核算均未被否定，解释后确认油品不合格即可排除本项，
即使核算材料仍待补证。 -/
theorem unresolved_to_ineligible_iff (x : Sample) :
    (eligibility .unresolved x = .undetermined ∧ eligibility .dynamic x = .negated) ↔
    x.pourPointTenthC ≤ 400 ∧ x.densityMgCm3 < 920 ∧ x.viscosityMilliPaS < 50 ∧
      x.separate ≠ .negated ∧ x.accurate ≠ .negated := by
  rw [ineligible_iff]
  have h := eligible_iff .unresolved x
  have n := ineligible_iff .unresolved x
  cases e : eligibility .unresolved x <;> grind

/-- 比较“现有证据足以确认减征”，待核并不表示否决。 -/
def candidate (r : Reading) : Interpretation.Candidate Sample where
  id := match r with
    | .unresolved => "resource-tax-unit-pending"
    | .dynamic => "resource-tax-dynamic-viscosity"
  provisionId := "cn_05_056:16:1.5"
  methods := match r with
    | .unresolved => [.literal]
    | .dynamic => [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国资源税法"
             effectiveDate := some 20200901
             scopeNote := "第十六条第五项，连同第六项、第六条第二款第三项与第八条核对。" }
  status := .unverified
  applies := fun _ => True
  holds := fun x => eligibility r x = .established

theorem oil_confirmation_disagreement :
    Interpretation.DisagreeOn (fun x => x.densityMgCm3 = 900 ∧ x.viscosityMilliPaS = 60)
      (candidate .unresolved).holds (candidate .dynamic).holds := by
  exact ⟨⟨60, 900, 400, .established, .established⟩, by decide, Or.inr ⟨rfl, by intro h; cases h⟩⟩

/-- 同一测量报告只改变凝固点；另核密度等号、粘度等号和未达标分支。 -/
theorem sample_boundaries :
    eligibility .unresolved ⟨60, 900, 400, .established, .established⟩ = .undetermined ∧
    eligibility .unresolved ⟨60, 900, 401, .established, .established⟩ = .established ∧
    eligibility .unresolved ⟨49, 920, 400, .established, .established⟩ = .established ∧
    eligibility .dynamic ⟨50, 919, 400, .established, .established⟩ = .established ∧
    eligibility .dynamic ⟨49, 919, 400, .established, .established⟩ = .negated ∧
    eligibility .dynamic ⟨60, 900, 401, .established, .undetermined⟩ = .undetermined ∧
    eligibility .dynamic ⟨60, 900, 401, .negated, .undetermined⟩ = .negated := by
  decide

end CnLaw.Findings.NationalAudit.ResourceTaxOil
