import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 城乡规划法 · 违法建设的处理分流与决定不履行
2019-04-23 第二次修正施行。第64、65、66条各自核验，第68条另查已经作出的决定。
https://www.mee.gov.cn/ywgz/fgbz/fl/201906/t20190605_705768.shtml

输入对应同一建设行为。各类许可证的适用范围须分别取证，不能由欠缺某一证照
推定应当取得该证照。金额以分计，零表示不并罚或省略罚款。只检查法定普通区间，
不预断减免、裁量基准、程序条件、行为竞合或实际执行结果。
-/
namespace CnLaw.Semantics.UrbanPlanning
open CnLaw CnLaw.Organization

@[legal_source] def art64 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨64, 0⟩, "1"⟩
  quotation := "未取得建设工程规划许可证或者未按照建设工程规划许可证的规定进行建设的，由县级以上地方人民政府城乡规划主管部门责令停止建设；尚可采取改正措施消除对规划实施的影响的，限期改正，处建设工程造价百分之五以上百分之十以下的罚款；无法采取改正措施消除影响的，限期拆除，不能拆除的，没收实物或者违法收入，可以并处建设工程造价百分之十以下的罚款。"

/-- 一项实际工程。可消除影响与能否拆除是两项事实。 -/
@[legal_model] structure Works where
  permitRequired : FactStatus
  noPermit : FactStatus
  deviated : FactStatus
  remediable : FactStatus
  removalImpossible : FactStatus

/-- 输出三、四的关系为先判断是否进入拆除处理，再查不能拆除的特别处理。 -/
@[legal_model] structure Response where
  stop : FactStatus
  correct : FactStatus
  removalTrack : FactStatus
  confiscate : FactStatus

@[legal_model] def worksResponse (w : Works) : Response :=
  let breach := w.permitRequired.and (w.noPermit.or w.deviated)
  let removal := breach.and w.remediable.not
  ⟨breach, breach.and w.remediable, removal, removal.and w.removalImpossible⟩

@[legal_model] def worksRule : LegalModel (Works → Response) :=
  ⟨{ source := art64
     methods := [.literal]
     conclusion := "无证或违反建设工程规划许可均触发停建。能否改正消除影响决定后续分流，无法改正且不能拆除时没收实物或者违法收入。"
     scopeNote := "查县级以上地方政府城乡规划主管部门的处置条件，进入拆除处理不表示已决定或能够实际拆除。"
     externalFacts := ["建设工程规划许可是否适用、有无许可或偏离许可、可否消除规划影响及拆除可行性。"] },
   worksResponse⟩

theorem stop_iff (w : Works) :
    (worksResponse w).stop = .established ↔
      w.permitRequired = .established ∧ (w.noPermit = .established ∨ w.deviated = .established) := by
  simp only [worksResponse, FactStatus.and_eq_established_iff]
  apply and_congr_right'
  cases w.noPermit <;> cases w.deviated <;> decide

theorem remedies_iff (w : Works) :
    ((worksResponse w).correct = .established ↔
      (worksResponse w).stop = .established ∧ w.remediable = .established) ∧
    ((worksResponse w).removalTrack = .established ↔
      (worksResponse w).stop = .established ∧ w.remediable = .negated) ∧
    ((worksResponse w).confiscate = .established ↔
      (worksResponse w).removalTrack = .established ∧ w.removalImpossible = .established) := by
  have h (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [worksResponse, FactStatus.and_eq_established_iff, h]

theorem distinct_tracks (w : Works) (h : (worksResponse w).correct = .established) :
    (worksResponse w).removalTrack = .negated ∧ (worksResponse w).confiscate = .negated := by
  have r := ((remedies_iff w).1.mp h).2
  simp only [worksResponse, r, FactStatus.not]
  cases w.permitRequired.and (w.noPermit.or w.deviated) <;> exact ⟨rfl, rfl⟩

/-- 已知无证时，即使可改正性仍待查，停建条件也不会随之丢失。 -/
theorem pending_remedy (x y : FactStatus) :
    let r := worksResponse ⟨.established, .established, x, .undetermined, y⟩
    r.stop = .established ∧ r.correct = .undetermined ∧ r.removalTrack = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 限期改正一档，检查普通罚款区间。零不满足必罚，未知或零造价留待核实。 -/
@[legal_model] def correctionBand (cost : Option Nat) (fen : Nat) : FactStatus :=
  if fen = 0 then .negated else
    match cost with
    | some (b + 1) => .ofBool (decide (b + 1 ≤ 20 * fen ∧ 10 * fen ≤ b + 1))
    | _ => .undetermined

@[legal_model] def correctionRule : LegalModel (Option Nat → Nat → FactStatus) :=
  ⟨{ source := art64
     methods := [.literal]
     conclusion := "限期改正普通罚款为建设工程造价的百分之五至百分之十，含两端。"
     assumptions := ["以整数分检验方案，不自行舍入。零造价须复核。"]
     scopeNote := "仅在改正条件成立时查此档。未计算无法改正分支的可并处罚款。"
     externalFacts := ["工程造价的认定和拟处罚金额。"] },
   correctionBand⟩

theorem correction_band_iff (cost : Option Nat) (n : Nat) :
    correctionBand cost n = .established ↔
      ∃ c, cost = some c ∧ 0 < n ∧ c ≤ 20 * n ∧ 10 * n ≤ c := by
  cases cost with
  | none => by_cases h : n = 0 <;> simp [correctionBand, h]
  | some c =>
    cases c with
    | zero =>
      by_cases hn : n = 0 <;> simp [correctionBand, hn] <;> omega
    | succ b =>
      have h (q : Bool) : FactStatus.ofBool q = .established ↔ q = true := by cases q <;> decide
      by_cases hn : n = 0 <;> simp [correctionBand, hn, h] <;> omega

/-- 舍入策略未给定时的精度边界。10 分以下没有正整数分落入闭区间。 -/
theorem whole_fen_exists (c : Nat) :
    (∃ n, correctionBand (some c) n = .established) ↔ 10 ≤ c := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨b, he, h, _, hmax⟩ := (correction_band_iff _ _).mp hn
    cases he
    omega
  · intro hc
    exact ⟨(c + 19) / 20, (correction_band_iff _ _).2 ⟨c, rfl, by omega, by omega, by omega⟩⟩

example :
    [0, 500, 501, 1000, 1001].map (correctionBand (some 10001)) =
      [.negated, .negated, .established, .established, .negated] ∧
    correctionBand none 501 = .undetermined ∧ correctionBand none 0 = .negated := by decide

theorem band_pending_iff (cost : Option Nat) (n : Nat) :
    correctionBand cost n = .undetermined ↔ 0 < n ∧ (cost = none ∨ cost = some 0) := by
  cases n with
  | zero => simp [correctionBand]
  | succ n =>
    cases cost with
    | none => simp [correctionBand]
    | some c =>
      cases c with
      | zero => simp [correctionBand]
      | succ b =>
        have h (x : Bool) : FactStatus.ofBool x ≠ .undetermined := by cases x <;> decide
        simp [correctionBand, h]

/-- 对同一行为同时核实处置条件和改正档金额。改正档不适用不等于本案不罚。 -/
@[legal_model] def correctionPlan (w : Works) (cost : Option Nat) (n : Nat) : FactStatus :=
  (worksResponse w).correct.and (correctionBand cost n)

@[legal_model] def planRule : LegalModel (Works → Option Nat → Nat → FactStatus) :=
  ⟨{ source := art64
     methods := [.literal]
     conclusion := "普通改正档须有相应的许可违法、可消除影响且金额合规。"
     scopeNote := "只筛查本档拟罚款方案，不替代个案裁量。"
     externalFacts := ["本案许可和建设情况、可否消除影响、工程造价及拟罚款。"] },
   correctionPlan⟩

theorem plan_iff (w : Works) (cost : Option Nat) (n : Nat) :
    correctionPlan w cost n = .established ↔
      ((w.permitRequired = .established ∧ (w.noPermit = .established ∨ w.deviated = .established)) ∧
        w.remediable = .established) ∧
      ∃ c, cost = some c ∧ 0 < n ∧ c ≤ 20 * n ∧ 10 * n ≤ c := by
  rw [correctionPlan, FactStatus.and_eq_established_iff, (remedies_iff w).1, stop_iff,
    correction_band_iff]

example :
    let w : Works := ⟨.established, .negated, .established, .established, .established⟩
    let u := {w with remediable := .negated}
    correctionPlan w (some 10000) 500 = .established ∧
    correctionPlan w (some 10000) 1000 = .established ∧
    correctionPlan u (some 10000) 500 = .negated ∧
    (worksResponse u).confiscate = .established ∧
    (worksResponse {u with removalImpossible := .undetermined}).confiscate = .undetermined := by decide

@[legal_source] def art65 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨65, 0⟩, "1"⟩
  quotation := "在乡、村庄规划区内未依法取得乡村建设规划许可证或者未按照乡村建设规划许可证的规定进行建设的，由乡、镇人民政府责令停止建设、限期改正；逾期不改正的，可以拆除。"

/-- 只接受乡村建设规划许可事实。最后一项指限期改正届满后仍未改正。
输出分别为乡、镇政府停建并限期改正的条件和可以拆除的条件。 -/
@[legal_model] def rural (inZone permitRequired noLawfulPermit deviated overdue : FactStatus) :
    FactStatus × FactStatus :=
  let order := (inZone.and permitRequired).and (noLawfulPermit.or deviated)
  (order, order.and overdue)

@[legal_model] def ruralRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := art65
     methods := [.literal]
     conclusion := "乡、村庄规划区内的乡村建设规划许可违法触发停建和限期改正，逾期不改方可拆除。"
     scopeNote := "不借用第64条的罚款档，不预断是否决定拆除。"
     externalFacts := ["规划区、该类许可适用情况、许可违法、改正期届满仍未改正。"] },
   rural⟩

theorem rural_iff (z p n d o : FactStatus) :
    ((rural z p n d o).1 = .established ↔
      (z = .established ∧ p = .established) ∧ (n = .established ∨ d = .established)) ∧
    ((rural z p n d o).2 = .established ↔
      (rural z p n d o).1 = .established ∧ o = .established) := by
  have h (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [rural, FactStatus.and_eq_established_iff, h]

theorem rural_deadline (o : FactStatus) :
    rural .established .established .negated .established o = (.established, o) := by
  cases o <;> rfl

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨66, 0⟩, "1"⟩
  quotation := "建设单位或者个人有下列行为之一的，由所在地城市、县人民政府城乡规划主管部门责令限期拆除，可以并处临时建设工程造价一倍以下的罚款："

@[legal_source] def art66i : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨66, 0⟩, "1"⟩
  quotation := "（一）未经批准进行临时建设的；"

@[legal_source] def art66ii : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨66, 0⟩, "1"⟩
  quotation := "（二）未按照批准内容进行临时建设的；"

@[legal_source] def art66iii : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨66, 0⟩, "1"⟩
  quotation := "（三）临时建筑物、构筑物超过批准期限不拆除的。"

/-- 三个行为分别核实。期限是批准的使用期限，区别于执法机关责令限期拆除的期限。
输出为限拆条件和本条下的并罚方案，金额为零表示不并罚。 -/
@[legal_model] def temporary (party unapproved departed retained : FactStatus)
    (temporaryCost : Option Nat) (fen : Nat) : FactStatus × FactStatus :=
  let order := party.and (unapproved.or (departed.or retained))
  let choice : FactStatus := if fen = 0 then .established else
    match temporaryCost with
    | some c => .ofBool (decide (fen ≤ c))
    | none => .undetermined
  (order, order.and choice)

@[legal_model] def temporaryRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Nat →
      FactStatus × FactStatus) :=
  ⟨{ source := art66
     methods := [.literal]
     supporting := [⟨art66i, .relatedProvision, "未经批准。"⟩,
       ⟨art66ii, .relatedProvision, "违反批准内容。"⟩,
       ⟨art66iii, .relatedProvision, "超过批准期限不拆。"⟩]
     conclusion := "任一项成立，所在地城市、县政府城乡规划主管部门应责令限期拆除。可不并罚或并处不超过临时建设工程造价的罚款。"
     scopeNote := "每次只查一个建设单位或个人的一次临时建设，不推断该主体是否另有工程规划许可义务。"
     assumptions := ["核实为零的临时建设工程造价只允许不并罚，未核实金额另用 none。"]
     externalFacts := ["主体资格及三种临时建设行为、独立核定的临时建设工程造价、拟并罚金额。"] },
   temporary⟩

theorem temporary_iff (p u d r : FactStatus) (cost : Option Nat) (n : Nat) :
    ((temporary p u d r cost n).1 = .established ↔
      p = .established ∧ (u = .established ∨ d = .established ∨ r = .established)) ∧
    ((temporary p u d r cost n).2 = .established ↔
      (temporary p u d r cost n).1 = .established ∧
      (n = 0 ∨ ∃ c, cost = some c ∧ n ≤ c)) := by
  have hor (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have hb (q : Bool) : FactStatus.ofBool q = .established ↔ q = true := by cases q <;> decide
  cases cost <;> by_cases hn : n = 0 <;>
    simp [temporary, hn, FactStatus.and_eq_established_iff, hor, hb]

theorem temporary_edges (c : Nat) :
    let decision := temporary .established .negated .negated .established
    (decision none 0).2 = .established ∧ (decision none (c + 1)).2 = .undetermined ∧
    (decision (some c) c).2 = .established ∧ (decision (some c) (c + 1)).2 = .negated := by
  dsimp only
  have h : ¬ c + 1 ≤ c := by omega
  by_cases hc : c = 0 <;> simp [temporary, FactStatus.and, FactStatus.or, FactStatus.ofBool, h, hc]

@[legal_source] def art68 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_050", "2019-04-23", ⟨68, 0⟩, "1"⟩
  quotation := "城乡规划主管部门作出责令停止建设或者限期拆除的决定后，当事人不停止建设或者逾期不拆除的，建设工程所在地县级以上地方人民政府可以责成有关部门采取查封施工现场、强制拆除等措施。"

/-- 输入是城乡规划主管部门实际作出的决定及针对该决定的后续事实。
不从应作出决定推定已作出。停建不履行与限拆逾期分别配对。 -/
@[legal_model] def mayDirect (stopOrder continued removalOrder overdue : FactStatus) : FactStatus :=
  (stopOrder.and continued).or (removalOrder.and overdue)

@[legal_model] def directionRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art68
     methods := [.literal, .systematic]
     conclusion := "规划主管部门作出决定后，对应义务未履行，工程所在地县级以上地方政府可责成有关部门采取措施。"
     assumptions := ["不停止建设对应停建决定，逾期不拆除对应限拆决定。"]
     scopeNote := "仅查本条授权条件，不确定具体措施、执行机关或程序是否合法。"
     externalFacts := ["两类决定的机关及作出事实，各决定后继续施工或逾期不拆事实。"] },
   mayDirect⟩

theorem direction_iff (s c r o : FactStatus) :
    mayDirect s c r o = .established ↔
      (s = .established ∧ c = .established) ∨ (r = .established ∧ o = .established) := by
  have hor (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [mayDirect, hor, FactStatus.and_eq_established_iff]

/-- 临时建筑虽已超过批准期限，单凭此事实不能跳过作出限拆决定及另查履行期限。 -/
theorem two_deadlines (cost : Option Nat) (n : Nat) (late : FactStatus) :
    (temporary .established .negated .negated .established cost n).1 = .established ∧
    mayDirect .negated .undetermined .negated late = .negated ∧
    mayDirect .negated .undetermined .established late = late := by
  cases late <;> exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.UrbanPlanning
