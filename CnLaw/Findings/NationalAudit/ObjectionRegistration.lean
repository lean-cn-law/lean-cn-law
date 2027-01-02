import CnLaw.Findings.NationalAudit.CivilCommercial
import CnLaw.Semantics.CivilCommercial.Property.RegistryProtectionBonaFide
import CnLaw.Kernel.Organization

/-!
民法典第 220 条第 2 款与不动产登记暂行条例实施细则第 83 条第 2 款。复核 7530a1da3564。
登记后，何时起诉、申请仲裁，何时向登记机构提交能证明该事的材料，分别核对。
比较期间届满后的单项要件，保留初筛的修订建议，适用顺序和个案效力另核。
-/

namespace CnLaw.Findings.NationalAudit.ObjectionRegistration

open CnLaw.Organization
open CnLaw.Findings.NationalAudit.CivilCommercial
open CnLaw.Semantics.RegistryProtectionBonaFide

/-- 绝对日序。登记日当天只算登记后发生的行为，末日按适用规则及业务截止时间核实。 -/
structure Window where
  registered : Nat
  last : Nat

inductive Event where
  | absent
  | unknown
  | dated (day : Nat)
  deriving DecidableEq, Repr

def timely (w : Window) : Event → FactStatus
  | .absent => .negated
  | .unknown => .undetermined
  | .dated d => FactStatus.ofBool (decide (w.registered ≤ d ∧ d ≤ w.last))

theorem timely_iff (w : Window) (e : Event) :
    timely w e = .established ↔ ∃ d, e = .dated d ∧ w.registered ≤ d ∧ d ≤ w.last := by
  cases e with
  | dated d =>
    by_cases h : w.registered ≤ d ∧ d ≤ w.last <;> simp [timely, h, FactStatus.ofBool]
  | _ => simp [timely]

/-- 无顺延、起诉日已知或确认未起诉时，届满后与原有登记模型对齐。 -/
theorem existing_court_test (r q : Nat) (hq : r + 15 < q) (s : Option Nat) :
    isObjectionValid ⟨some r, s⟩ q = true ↔
    timely ⟨r, r + 15⟩ (s.elim .absent Event.dated) = .established := by
  have hn : ¬ q < r := by omega
  have hl : ¬ q ≤ r + 15 := by omega
  cases s with
  | none => simp [isObjectionValid, hn, hl, Option.elim, timely]
  | some d =>
    by_cases h : r ≤ d ∧ d ≤ r + 15 <;>
      simp [isObjectionValid, hn, hl, Option.elim, timely, h, FactStatus.ofBool]

inductive Route where
  | court
  | arbitration
  deriving DecidableEq, Repr

/-- 可为受理通知书，也可为其他材料。一组材料能否证明同一争议的程序已经启动，须另核。 -/
structure Submission where
  route : Route
  presented : Event
  sufficient : FactStatus
  deriving Repr

structure Record where
  suit : Event
  application : Event
  submissions : List Submission
  exhaustive : Bool

/-- 第 220 条文字测试。仅考察是否按期提起诉讼。 -/
def literal (w : Window) (f : Record) : FactStatus := timely w f.suit

/-- 复现原先加入仲裁申请的修订建议。 -/
def proposed (w : Window) (f : Record) : FactStatus :=
  (literal w f).or (timely w f.application)

theorem old_screen (s a : Bool) :
    civilCodeArt220MaintainedLiteral s = s ∧
    (civilCodeArt220MaintainedPatched s a = true ↔ s = true ∨ a = true) ∧
    (civilCodeArt220MaintainedLiteral s ≠ civilCodeArt220MaintainedPatched s a ↔
      s = false ∧ a = true) := by
  cases s <;> cases a <;> decide

theorem proposed_iff (w : Window) (f : Record) :
    proposed w f = .established ↔
      civilCodeArt220MaintainedPatched (decide (literal w f = .established))
        (decide (timely w f.application = .established)) = true := by
  rw [(old_screen _ _).2.1]
  simp [proposed, FactStatus.or_eq_established_iff]

/-- 断言足以证明某程序已经启动的材料，与已核实的启动日或未启动记录不能相矛盾。 -/
def consistent (f : Record) (m : Submission) : Bool :=
  if m.sufficient != .established then true else
    match (match m.route with | .court => f.suit | .arbitration => f.application), m.presented with
    | .absent, .dated _ => false
    | .dated a, .dated p => decide (a ≤ p)
    | _, _ => true

def qualifies (w : Window) (m : Submission) : FactStatus :=
  (timely w m.presented).and m.sufficient

/-- 资料没有穷尽时，不能仅凭现有清单排除未见过的材料。 -/
def evidence (w : Window) (f : Record) : FactStatus :=
  (FactStatus.any (f.submissions.map (qualifies w))).or
    (if f.exhaustive then .negated else .undetermined)

theorem evidence_iff (w : Window) (f : Record) :
    evidence w f = .established ↔
      ∃ m ∈ f.submissions, m.sufficient = .established ∧
        ∃ d, m.presented = .dated d ∧ w.registered ≤ d ∧ d ≤ w.last := by
  cases hx : f.exhaustive <;>
    simp [evidence, hx, FactStatus.or_eq_established_iff, FactStatus.any_eq_established_iff,
      qualifies, FactStatus.and_eq_established_iff, timely_iff, and_comm, and_left_comm, and_assoc]

theorem no_evidence_iff (w : Window) (f : Record) :
    evidence w f = .negated ↔ f.exhaustive = true ∧
      ∀ m ∈ f.submissions, timely w m.presented = .negated ∨ m.sufficient = .negated := by
  cases hx : f.exhaustive <;>
    simp [evidence, hx, FactStatus.or_eq_negated_iff, FactStatus.any_eq_negated_iff,
      qualifies, FactStatus.and_eq_negated_iff]

theorem pending_evidence_iff (w : Window) (f : Record) :
    evidence w f = .undetermined ↔
      (∀ m ∈ f.submissions, qualifies w m ≠ .established) ∧
        (f.exhaustive = false ∨ ∃ m ∈ f.submissions, qualifies w m = .undetermined) := by
  cases hx : f.exhaustive <;>
    simp [evidence, hx, FactStatus.or_eq_undetermined_iff, FactStatus.any_eq_undetermined_iff,
      FactStatus.any_eq_established_iff] <;> grind

/-- 三栏依次为按期起诉、初筛修订建议、细则的按期交件。日序矛盾时先退回核实。 -/
def compareTests (w : Window) (f : Record) : Option (FactStatus × FactStatus × FactStatus) :=
  if w.registered ≤ w.last ∧ f.submissions.all (consistent f) then
    some (literal w f, proposed w f, evidence w f)
  else none

theorem recheck_iff (w : Window) (f : Record) :
    compareTests w f = none ↔ w.last < w.registered ∨
      ∃ m ∈ f.submissions, consistent f m = false := by
  simp [compareTests, List.all_eq_true]
  grind

/-- 已申请或起诉与按期交件不等价。完整材料清单逐组排除，才可确认后者不成立。 -/
theorem filing_without_materials_iff (w : Window) (f : Record) :
    (∃ x, compareTests w f = some (x, .established, .negated)) ↔
      w.registered ≤ w.last ∧ f.submissions.all (consistent f) = true ∧
      (timely w f.suit = .established ∨ timely w f.application = .established) ∧
      f.exhaustive = true ∧
      ∀ m ∈ f.submissions, timely w m.presented = .negated ∨ m.sufficient = .negated := by
  unfold compareTests
  split <;> simp_all [proposed, literal, FactStatus.or_eq_established_iff, no_evidence_iff] <;> grind

/-- 仲裁法（2025 年修订）第 35 条。仅在申请符合条件、无顺延且只用受理通知的算例中，
到件后等待零至五天，送达和向登记机构交件另计。 -/
def coversAllWaits (received lag : Nat) : Prop :=
  ∀ wait : Nat, wait ≤ 5 → received + wait + lag ≤ 15

theorem notice_margin_iff (received lag : Nat) :
    coversAllWaits received lag ↔ received + lag ≤ 10 := by
  constructor
  · intro h
    have := h 5 (by decide)
    omega
  · intro h wait hw
    omega

/-- 哪些到件日能同时出现按期和超期两种结果。 -/
theorem wait_matters_iff (received lag : Nat) :
    ((∃ wait : Nat, wait ≤ 5 ∧ received + wait + lag ≤ 15) ∧ ¬ coversAllWaits received lag) ↔
      10 < received + lag ∧ received + lag ≤ 15 := by
  rw [notice_margin_iff]
  constructor
  · rintro ⟨⟨wait, _, ht⟩, hn⟩
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨⟨0, by decide, by omega⟩, by omega⟩

def notice (received wait lag : Nat) : Record :=
  ⟨.absent, .dated received, [⟨.arbitration, .dated (received + wait + lag), .established⟩], true⟩

theorem notice_test_iff (received wait lag : Nat) :
    compareTests ⟨0, 15⟩ (notice received wait lag) = some (.negated, .established, .established) ↔
      received + wait + lag ≤ 15 := by
  by_cases h : received + wait + lag ≤ 15
  · have h1 : received ≤ 15 := by omega
    simp [compareTests, notice, consistent, literal, proposed, evidence, qualifies, timely,
      h1, h, FactStatus.ofBool, FactStatus.any, FactStatus.and, FactStatus.or]
    omega
  · simp [compareTests, notice, consistent, literal, proposed, evidence, qualifies, timely,
      h, FactStatus.ofBool, FactStatus.any, FactStatus.and, FactStatus.or]

theorem guaranteed_result_iff (received lag : Nat) :
    (∀ wait : Nat, wait ≤ 5 → compareTests ⟨0, 15⟩ (notice received wait lag) =
        some (.negated, .established, .established)) ↔ received + lag ≤ 10 := by
  simp only [notice_test_iff]
  exact notice_margin_iff received lag

/-- 有效仲裁协议影响初筛中的法院受理字段，起诉行为仍需单独输入和定性。 -/
theorem acceptance_is_separate :
    courtCanAcceptDispute true = false ∧
    literal ⟨0, 15⟩ ⟨.unknown, .dated 11, [], false⟩ = .undetermined ∧
    literal ⟨0, 15⟩ ⟨.absent, .dated 11, [], false⟩ = .negated := by
  decide +kernel

theorem day_eleven :
    compareTests ⟨0, 15⟩ (notice 11 4 0) = some (.negated, .established, .established) ∧
    compareTests ⟨0, 15⟩ (notice 11 5 0) = some (.negated, .established, .negated) ∧
    compareTests ⟨0, 15⟩ (notice 10 5 1) = some (.negated, .established, .negated) := by
  decide +kernel

theorem either_direction :
    compareTests ⟨0, 15⟩ ⟨.dated 10, .absent, [], true⟩ = some (.established, .established, .negated) ∧
    compareTests ⟨0, 15⟩ (notice 11 4 0) = some (.negated, .established, .established) := by
  decide +kernel

theorem incomplete_or_alternative :
    let f := notice 11 5 0
    let early : Submission := ⟨.arbitration, .dated 14, .established⟩
    compareTests ⟨0, 15⟩ {f with exhaustive := false} = some (.negated, .established, .undetermined) ∧
    compareTests ⟨0, 15⟩ {f with submissions := early :: f.submissions} =
      some (.negated, .established, .established) ∧
    compareTests ⟨0, 15⟩ {f with submissions := [{early with sufficient := .undetermined}]} =
      some (.negated, .established, .undetermined) ∧
    compareTests ⟨0, 15⟩ {f with submissions := [{early with presented := .dated 10}]} = none := by
  decide +kernel

/-- 先于登记日提起的诉讼，是否足以维持登记另核。按时交件不推出本期内才起诉。 -/
theorem prior_filing :
    let item : Submission := ⟨.court, .dated 102, .established⟩
    compareTests ⟨100, 115⟩ ⟨.dated 99, .absent, [item], true⟩ =
      some (.negated, .negated, .established) ∧
    compareTests ⟨100, 99⟩ ⟨.dated 99, .absent, [item], true⟩ = none := by
  decide +kernel

end CnLaw.Findings.NationalAudit.ObjectionRegistration
