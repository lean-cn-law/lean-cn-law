import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.FixedFines.Administrative

/-!
# 电影院的年度排片与单场广告

《中华人民共和国电影产业促进法》（2016-11-07 通过，2017-03-01 施行）。
第14条第2款与第29条第1款联查一部合作片对全年时长比例的影响。
第32条第2款与第51条第2款联查一次放映中的广告和普通处罚。两条路径
分别求值，年度比例不足不作为广告责任的起点。适用版本与场所须事先核实。
-/

namespace CnLaw.Semantics.FilmIndustry.Screening
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", ⟨14, 0⟩, "2"⟩
  quotation := "合作摄制电影符合创作、出资、收益分配等方面比例要求的，该电影视同境内法人、其他组织摄制的电影。"

/-- 限已核明为合作摄制的影片。最后一项表示其余适用的比例要求均已满足，
如核实无需其他比例要求则成立，适用范围未查清则未定。 -/
@[legal_model] def deemed (creation funding revenue other : FactStatus) : FactStatus :=
  creation.and (funding.and (revenue.and other))

@[legal_model] def statusRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p2
     methods := [.literal]
     conclusion := "逐项核实适用的比例要求，均满足时本款视同条件成立。"
     scopeNote := "只查本款视同路径，不据其否定其他认定路径。"
     externalFacts := ["合作摄制的资格和批准、适用比例要求的内容及各项达标情况。"] },
   deemed⟩

theorem deemed_iff (c f r o : FactStatus) :
    deemed c f r o = .established ↔
      c = .established ∧ f = .established ∧ r = .established ∧ o = .established := by
  simp only [deemed, FactStatus.and_eq_established_iff]

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", ⟨29, 0⟩, "1"⟩
  quotation := "电影院应当合理安排由境内法人、其他组织所摄制电影的放映场次和时段，并且放映的时长不得低于年放映电影时长总和的三分之二。"

/-- 同一电影院同一年度，按同一精确单位统计。total 已含合作片的全部放映时长。
certain 是除该片外可计入的时长，其他片目均已分类，joint 不得重复计入。 -/
@[legal_model] structure Durations where
  total : Nat
  certain : Nat
  joint : Nat

/-- 合作片的唯一待判资格来自第14条第2款。先查已知时长是否足够，
再查即使计入合作片是否仍不足，只有介于两者时才取决于资格。 -/
@[legal_model] def quota (record : Option Durations) (credit : FactStatus) : FactStatus :=
  match record with
  | none => .undetermined
  | some d =>
    if d.total = 0 ∨ d.total < d.certain + d.joint then .undetermined
    else if 2 * d.total ≤ 3 * d.certain then .established
    else if 3 * (d.certain + d.joint) < 2 * d.total then .negated
    else credit

@[legal_model] def durationRule : LegalModel (Option Durations → FactStatus → FactStatus) :=
  ⟨{ source := art29p1
     methods := [.literal, .systematic]
     supporting := [⟨art14p2, .relatedProvision, "同版合作片在符合条件时计入分子。"⟩]
     conclusion := "时长以整数交叉相乘，恰好三分之二达标。合作片仅在跨越门槛时左右结论。"
     assumptions := ["单部合作片仅待核视同路径，其他影片分类已定。缺数据、全年零时长或分项超总量留待核实。"]
     scopeNote := "仅查影院年放映时长比例，按时长而非场次数量计算。"
     externalFacts := ["年放映电影时长及分项、合作片视同资格。"] },
   quota⟩

/-- 场次和时段各自是否合理独立取证。 -/
@[legal_model] def annual (record : Option Durations) (credit sessions slots : FactStatus) :
    FactStatus :=
  (quota record credit).and (sessions.and slots)

@[legal_model] def annualRule : LegalModel
    (Option Durations → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "时长比例达标、场次与时段均安排合理，才满足本款合并要求。"
     scopeNote := "不涉及第2款的放映质量。"
     externalFacts := ["同一电影院同一年度的时长资料、资格、场次和时段的合理性。"] },
   annual⟩

theorem invalid_record (d : Durations) (v : FactStatus)
    (bad : d.total = 0 ∨ d.total < d.certain + d.joint) :
    quota (some d) v = .undetermined ∧ quota none v = .undetermined := by
  simp [quota, bad]

/-- 即使资格未核实，只要分子下界已够，照样能认定比例达标。 -/
theorem quota_pass_iff (d : Durations) (v : FactStatus) :
    quota (some d) v = .established ↔
      0 < d.total ∧ d.certain + d.joint ≤ d.total ∧
        (2 * d.total ≤ 3 * d.certain ∨
          (v = .established ∧ 2 * d.total ≤ 3 * (d.certain + d.joint))) := by
  simp only [quota]
  cases v <;> (repeat' split) <;> simp <;> omega

theorem quota_fail_iff (d : Durations) (v : FactStatus) :
    quota (some d) v = .negated ↔
      0 < d.total ∧ d.certain + d.joint ≤ d.total ∧
        (3 * (d.certain + d.joint) < 2 * d.total ∨
          (v = .negated ∧ 3 * d.certain < 2 * d.total)) := by
  simp only [quota]
  cases v <;> (repeat' split) <;> simp <;> omega

/-- 已知其他比例满足，改变收益分配一项。只有两种计入方式跨越法定门槛时，
对照才会从不达标翻转为达标。此时收益比例待查也确实会使时长结论待查。 -/
theorem revenue_pivotal (d : Durations) :
    (∀ r : FactStatus,
      quota (some d) (deemed .established .established r .established) = r) ↔
      d.certain + d.joint ≤ d.total ∧ 3 * d.certain < 2 * d.total ∧
        2 * d.total ≤ 3 * (d.certain + d.joint) := by
  constructor
  · intro h
    have no := (quota_fail_iff d _).mp (h .negated)
    have yes := (quota_pass_iff d _).mp (h .established)
    omega
  · rintro ⟨sum, lo, hi⟩ r
    have valid : ¬ (d.total = 0 ∨ d.total < d.certain + d.joint) := by omega
    simp only [quota, ite_eq_right valid, ite_eq_right (Nat.not_le.mpr lo), ite_eq_right (Nat.not_lt.mpr hi)]
    cases r <;> rfl

theorem annual_iff (d : Option Durations) (v s t : FactStatus) :
    annual d v s t = .established ↔
      quota d v = .established ∧ s = .established ∧ t = .established := by
  simp only [annual, FactStatus.and_eq_established_iff]

example : quota (some ⟨301, 200, 1⟩) .undetermined = .undetermined ∧
    quota (some ⟨301, 200, 1⟩) .negated = .negated ∧
    quota (some ⟨301, 200, 1⟩) .established = .established ∧
    quota (some ⟨300, 200, 1⟩) .undetermined = .established ∧
    quota (some ⟨302, 200, 1⟩) .undetermined = .negated ∧
    annual (some ⟨300, 200, 1⟩) .established .established .negated = .negated := by
  decide

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", ⟨32, 0⟩, "2"⟩
  quotation := "电影院在向观众明示的电影开始放映时间之后至电影放映结束前，不得放映广告。"

/-- 已核实电影院身份。核对同一条广告在同一场次是否有放映落在禁播期间，
以明示开场时间为准，不能将正片实际开场较晚当作当然排除事由。 -/
@[legal_model] def adBreach (played afterAnnounced beforeEnd : FactStatus) : FactStatus :=
  played.and (afterAnnounced.and beforeEnd)

@[legal_model] def adRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "在明示开场之后且电影放映结束前放映广告即违反本款。"
     scopeNote := "取同一放映时点的两项时间判断，不评价宣传内容及第1款鼓励措施。"
     externalFacts := ["电影院身份、广告放映事实、相对于明示开始与放映结束的时点关系。"] },
   adBreach⟩

theorem ad_breach_iff (p a b : FactStatus) :
    adBreach p a b = .established ↔
      p = .established ∧ a = .established ∧ b = .established := by
  simp only [adBreach, FactStatus.and_eq_established_iff]

@[legal_source] def art51p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_062", "2017-03-01", ⟨51, 0⟩, "2"⟩
  quotation := "电影院在向观众明示的电影开始放映时间之后至电影放映结束前放映广告的，由县级人民政府电影主管部门给予警告，责令改正；情节严重的，处一万元以上五万元以下的罚款。"

/-- 有权的县级人民政府电影主管部门。依次输出警告并责令改正、罚款触发和
拟罚款额可否采纳。严重性待查与不严重区分，金额单位为分，0 表示省略。 -/
@[legal_model] def response (p a b serious : FactStatus) (fen : Nat) :
    FactStatus × FactStatus × FactStatus :=
  let warning := adBreach p a b
  let fine := warning.and serious
  (warning, fine, fine.and (.ofBool (accepts (.band false 10000 50000) fen)))

@[legal_model] def responseRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art51p2
     methods := [.literal, .systematic]
     supporting := [⟨art32p2, .relatedProvision, "对应影院的广告禁播期间。"⟩]
     conclusion := "警告和责令改正不要求情节严重，普通罚款另须情节严重及金额在闭区间内。"
     assumptions := ["按分计，零表示省略罚款。"]
     scopeNote := "只查本款通常后果，不处理管辖争议、处罚减免与竞合。"
     externalFacts := ["电影院、广告行为、时点、情节严重性和主管部门资格。"] },
   response⟩

theorem response_iff (p a b s : FactStatus) (n : Nat) :
    (response p a b s n).1 = adBreach p a b ∧
    ((response p a b s n).2.1 = .established ↔ adBreach p a b = .established ∧ s = .established) ∧
    ((response p a b s n).2.2 = .established ↔
      (adBreach p a b = .established ∧ s = .established) ∧ 1000000 ≤ n ∧ n ≤ 5000000) := by
  have h (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
  simp [response, FactStatus.and_eq_established_iff, h, accepts_band]

/-- 事实完全确定时，普通罚款方案与原有二值模型等价。 -/
theorem agrees_with_cinema_ads (p a b s : Bool) (n : Nat) :
    (response (.ofBool p) (.ofBool a) (.ofBool b) (.ofBool s) n).2.2 = .established ↔
      accepts (CinemaAds.route p a b s) n = true := by
  have h (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
  rw [(response_iff ..).2.2, ad_breach_iff, CinemaAds.admissible_iff]
  simp [h, and_assoc]

example :
    response .established .established .established .undetermined 1000000 =
      (.established, .undetermined, .undetermined) ∧
    response .established .established .established .negated 1000000 =
      (.established, .negated, .negated) ∧
    [0, 999999, 1000000, 5000000, 5000001].map
      (fun n => (response .established .established .established .established n).2.2) =
      [.negated, .negated, .established, .established, .negated] := by decide

end CnLaw.Semantics.FilmIndustry.Screening
