import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国湿地保护法》泥炭沼泽湿地禁令与两款罚款
2021-12-24 通过，2022-06-01 施行，版别日取施行日。
第63条第（二）项 → 第35条第3款的三类行为 → 第57条第1、2款的普通罚款。
每次核对同一地点、同一事实组内各行为，不决定处罚合并、裁量、一般减免或实际处罚。
-/

namespace CnLaw.Semantics.WetlandProtection.Peat
open CnLaw CnLaw.Organization

@[legal_source] def art63 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", ⟨63, 0⟩, "1"⟩
  quotation := "（二）泥炭沼泽湿地，是指有泥炭发育的沼泽湿地。"

@[legal_model] def peatSite (marsh peatDevelopment : FactStatus) : FactStatus :=
  marsh.and peatDevelopment

@[legal_model] def siteRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art63
     methods := [.literal]
     conclusion := "沼泽湿地和泥炭发育两项均须成立。"
     scopeNote := "只解释本法中的泥炭沼泽湿地，不以已列入重要湿地名录为前提。"
     externalFacts := ["沼泽湿地性质及泥炭发育情况。"] }, peatSite⟩

theorem site_iff (m p : FactStatus) :
    siteRule.expected m p = .established ↔ m = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff m p

@[legal_source] def art35p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", ⟨35, 0⟩, "3"⟩
  quotation := "禁止在泥炭沼泽湿地开采泥炭或者擅自开采地下水；禁止将泥炭沼泽湿地蓄水向外排放，因防灾减灾需要的除外。"

/-- 三个分量均为违反相应禁令的状态。防灾减灾需要针对本次蓄水外排。 -/
@[legal_model] def breaches (marsh peatDevelopment mining unauthorizedGroundwater
    discharge disasterNeed : FactStatus) : FactStatus × FactStatus × FactStatus :=
  let site := peatSite marsh peatDevelopment
  (site.and mining, site.and unauthorizedGroundwater, (site.and discharge).and disasterNeed.not)

@[legal_model] def prohibitions : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art35p3
     methods := [.literal, .systematic]
     supporting := [⟨art63, .relatedProvision, "同版第63条第（二）项界定地点。"⟩]
     conclusion := "分号后重述禁止，末句除外限定向外排放蓄水，不扩展到分号前两项。"
     scopeNote := "限本款三类行为。地下水开采须另查是否擅自。"
     externalFacts := ["地点、开采泥炭、擅自开采地下水、蓄水外排及防灾减灾需要。"] }, breaches⟩

theorem breaches_iff (m p x g d e : FactStatus) :
    ((breaches m p x g d e).1 = .established ↔
      (m = .established ∧ p = .established) ∧ x = .established) ∧
    ((breaches m p x g d e).2.1 = .established ↔
      (m = .established ∧ p = .established) ∧ g = .established) ∧
    ((breaches m p x g d e).2.2 = .established ↔
      ((m = .established ∧ p = .established) ∧ d = .established) ∧ e = .negated) := by
  have h : e.not = .established ↔ e = .negated := by cases e <;> decide
  simp only [breaches, peatSite, FactStatus.and_eq_established_iff, h, iff_self, and_self]

/-- 即使三项行为并存，防灾减灾例外也只改变排水判断。 -/
theorem exception_scope (d : FactStatus) :
    breaches .established .established .established .established d .established =
      (.established, .established, .negated) := by
  cases d <;> decide

@[legal_source] def art57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", ⟨57, 0⟩, "1"⟩
  quotation := "违反本法规定开采泥炭的，由县级以上人民政府林业草原等有关主管部门按照职责分工责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并按照采挖泥炭体积，处每立方米二千元以上一万元以下罚款。"

/-- 返回罚款触发状态和拟罚金额是否符合本款。已核体积用正分数立方米表示。
分子或分母为零时无法据此核算，仍单独保留行为判断。 -/
@[legal_model] def extraction (marsh peatDevelopment mining : FactStatus)
    (volume : Option (Nat × Nat)) (fen : Nat) : FactStatus × FactStatus :=
  let trigger := (breaches marsh peatDevelopment mining .undetermined .undetermined .undetermined).1
  let fit : FactStatus := match volume with
    | none => .undetermined
    | some (n, d) =>
      if n = 0 ∨ d = 0 then .undetermined
      else .ofBool (decide (200000 * n ≤ fen * d ∧ fen * d ≤ 1000000 * n))
  (trigger, trigger.and fit)

@[legal_model] def extractionRule : LegalModel (FactStatus → FactStatus → FactStatus →
    Option (Nat × Nat) → Nat → FactStatus × FactStatus) :=
  ⟨{ source := art57p1
     methods := [.literal, .systematic]
     supporting := [⟨art35p3, .relatedProvision, "第35条第3款的开采泥炭路径。"⟩,
                    ⟨art63, .relatedProvision, "第63条第（二）项限定地点。"⟩]
     conclusion := "每立方米二千元至一万元，按体积成比例核对，含两端。"
     scopeNote := "限开采泥炭的普通罚款，不能套给擅自开采地下水。"
     assumptions := ["拟罚金额以整数分表示，不先将体积取整，不代定执法舍入规则。"]
     externalFacts := ["地类、开采行为和实测采挖泥炭体积。"] }, extraction⟩

theorem extraction_iff (m p x : FactStatus) (n d fen : Nat) :
    (extraction m p x (some (n, d)) fen).2 = .established ↔
      ((m = .established ∧ p = .established) ∧ x = .established) ∧
      0 < n ∧ 0 < d ∧ 200000 * n ≤ fen * d ∧ fen * d ≤ 1000000 * n := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp only [extraction, FactStatus.and_eq_established_iff, (breaches_iff ..).1]
  split <;> simp [h] <;> grind

/-- 不先取整体积，分子分母同乘正数不会改变金额是否符合。 -/
theorem scaled_volume_iff (n d fen k : Nat) (hk : 0 < k) :
    (extraction .established .established .established (some (n * k, d * k)) fen).2 =
        .established ↔
    (extraction .established .established .established (some (n, d)) fen).2 =
        .established := by
  have cancel (x y : Nat) : x * k ≤ y * k ↔ x ≤ y :=
    ⟨fun h => Nat.le_of_mul_le_mul_right h hk, Nat.mul_le_mul_right k⟩
  have positive (x : Nat) : 0 < x * k ↔ 0 < x := by
    cases x with
    | zero => simp
    | succ x => exact iff_of_true (Nat.mul_pos (Nat.succ_pos x) hk) (Nat.succ_pos x)
  rw [extraction_iff, extraction_iff, positive n, positive d]
  simp only [← Nat.mul_assoc, cancel]

/-- 已查明违法但缺乏可核体积时，不能推断金额符合或不符合。 -/
theorem volume_unresolved (fen : Nat) :
    ∀ v : Option (Nat × Nat), (v = none ∨ ∃ n d, v = some (n,d) ∧ (n = 0 ∨ d = 0)) →
      extraction .established .established .established v fen =
        (.established, .undetermined) := by
  rintro v (rfl | ⟨n,d,rfl,h⟩)
  · rfl
  · simp [extraction, h, breaches, peatSite, FactStatus.and]

/-- 三分之一立方米的精确下限为六万六千六百六十六又三分之二分。 -/
theorem third_cube :
    [66666, 66667, 333333, 333334].map (fun f =>
      (extraction .established .established .established (some (1,3)) f).2) =
        [.negated, .established, .established, .negated] := by decide

/-- 整数分且不舍入的计量模型：上限小于一分时不存在区间内的金额。
此为选定精度的算术边界，不断言执法中没有可用的计量办法。 -/
theorem sub_fen (n d fen : Nat) (hn : 0 < n) (hd : 1000000 * n < d) :
    (extraction .established .established .established (some (n,d)) fen).2 ≠ .established := by
  rw [ne_eq, extraction_iff]
  rintro ⟨_, _, _, hmin, hmax⟩
  cases fen with
  | zero =>
      simp at hmin
      omega
  | succ f =>
      rw [Nat.succ_mul] at hmax
      omega

@[legal_source] def art57p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_020", "2022-06-01", ⟨57, 0⟩, "2"⟩
  quotation := "违反本法规定，从泥炭沼泽湿地向外排水的，由县级以上人民政府林业草原主管部门责令停止违法行为，限期修复湿地或者采取其他补救措施，没收违法所得，并处一万元以上十万元以下罚款；情节严重的，并处十万元以上一百万元以下罚款。"

/-- 只核对经第35条第3款认定违法外排的拟罚款。严重性未查清时，
金额落在两档内才确定符合，两档外才确定不符。罚款触发状态不依赖金额。 -/
@[legal_model] def drainage (marsh peatDevelopment discharge disasterNeed serious : FactStatus)
    (fen : Nat) : FactStatus × FactStatus :=
  let trigger := (breaches marsh peatDevelopment .undetermined .undetermined discharge disasterNeed).2.2
  let ordinary := decide (1000000 ≤ fen ∧ fen ≤ 10000000)
  let aggravated := decide (10000000 ≤ fen ∧ fen ≤ 100000000)
  let fit : FactStatus := match serious with
    | .established => .ofBool aggravated
    | .negated => .ofBool ordinary
    | .undetermined => if ordinary = aggravated then .ofBool ordinary else .undetermined
  (trigger, trigger.and fit)

@[legal_model] def drainageRule : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → Nat → FactStatus × FactStatus) :=
  ⟨{ source := art57p2
     methods := [.literal, .systematic]
     supporting := [⟨art35p3, .relatedProvision, "第35条第3款禁令及防灾减灾例外。"⟩,
                    ⟨art63, .relatedProvision, "第63条第（二）项限定地点。"⟩]
     conclusion := "排水违法时先确认罚款触发，情节严重只改变金额档。"
     scopeNote := "限蓄水外排。两档均容纳同一金额不能代替严重性认定或具体裁量。"
     assumptions := ["整数分计，严重档替代普通档，不相加。"]
     externalFacts := ["地点、蓄水外排、防灾减灾需要及情节是否严重。"] }, drainage⟩

theorem drainage_iff (m p d e s : FactStatus) (fen : Nat) :
    (drainage m p d e s fen).1 = .established ↔
      ((m = .established ∧ p = .established) ∧ d = .established) ∧ e = .negated :=
  (breaches_iff m p .undetermined .undetermined d e).2.2

/-- 行为已经认定违法。拟罚金额是否成立还须单独查相应档次。 -/
theorem settled_bands_iff (fen : Nat) :
    ((drainage .established .established .established .negated .negated fen).2 = .established ↔
      1000000 ≤ fen ∧ fen ≤ 10000000) ∧
    ((drainage .established .established .established .negated .established fen).2 = .established ↔
      10000000 ≤ fen ∧ fen ≤ 100000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [drainage, FactStatus.and_eq_established_iff, (breaches_iff ..).2.2, h]

theorem both_bands_iff (fen : Nat) :
    (∀ s : FactStatus, (drainage .established .established .established .negated s fen).2 =
      .established) ↔ fen = 10000000 := by
  constructor
  · intro h
    have lo := (settled_bands_iff fen).1.mp (h .negated)
    have hi := (settled_bands_iff fen).2.mp (h .established)
    omega
  · rintro rfl s
    cases s <;> decide

/-- 严重性待核时，两种可能的已核结果一致才给出确定判断。 -/
theorem unresolved_agreement (fen : Nat) :
    let result := fun s => (drainage .established .established .established .negated s fen).2
    result .undetermined =
      if result .negated = result .established then result .negated else .undetermined := by
  by_cases a : 1000000 ≤ fen ∧ fen ≤ 10000000 <;>
    by_cases b : 10000000 ≤ fen ∧ fen ≤ 100000000 <;>
      simp only [drainage, a, b, decide_false] <;> rfl

theorem pending_severity :
    [999999, 1000000, 9999999, 10000000, 10000001, 100000000, 100000001].map
      (fun f => (drainage .established .established .established .negated .undetermined f).2) =
      [.negated, .undetermined, .undetermined, .established, .undetermined, .undetermined, .negated] := by
  decide

theorem pending_exception (s : FactStatus) :
    drainage .established .established .established .undetermined s 10000000 =
      (.undetermined, .undetermined) := by
  cases s <;> decide

end CnLaw.Semantics.WetlandProtection.Peat
