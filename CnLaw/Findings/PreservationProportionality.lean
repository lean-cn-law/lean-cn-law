import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence
import CnLaw.Semantics.Procedural.CivilProcedurePart1.SummarySmallClaimsAndAppeal

/-!
# 诉中保全如何选择，选择后如何说明

以有期限的历史决策记录为例，分开检验可用性、两项最小要求、利益权衡和裁定形式。
这是待复核的跨规范解释。排序、估值区间、加强说理项目均为检验假设。
详见 docs/mapping/cross-department/preservation-proportionality.md。
-/

namespace CnLaw.Findings.PreservationProportionality

open CnLaw.Organization CnLaw.Semantics
open CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence
open CnLaw.Semantics.Procedural.CivilProcedurePart2.SummarySmallClaimsAndAppeal

/-- 标识由卷宗核实。对象含历史时点和版本，接收范围指准许接触者的上限。 -/
structure Target where
  record : Nat
  issue : Nat
  audience : Nat
  deriving DecidableEq, Repr

inductive Item where
  | input | rule | outcome | unrelatedProfile
  deriving DecidableEq, Repr

/-- 固定争点为核对当时的输入、规则与决定，三项缺一不可。
时限是记录预计被覆盖前可用的时间，并非法定申请期限。 -/
structure Request where
  facts : Art84Facts
  target : Target
  window : Nat
  alternativesChecked : Bool

/-- 影响值越小负担越轻。完成时间未查明用 none，权限和保障均须有外部依据。 -/
structure Plan where
  target : Target
  items : List Item
  minutes : Option Nat
  authority : FactStatus
  safeguards : FactStatus
  holder : Nat
  personal : Nat
  deriving DecidableEq, Repr

def timely (r : Request) (p : Plan) : FactStatus :=
  match p.minutes with
  | none => .undetermined
  | some m => .ofBool (decide (m ≤ r.window))

/-- 适当性。这里各合格措施均能按期固定同一完整记录，不按所得材料数量奖励过度收集。 -/
def suitable (r : Request) (p : Plan) :=
  (timely r p).and (.ofBool (decide (p.target = r.target ∧ Item.input ∈ p.items ∧
    Item.rule ∈ p.items ∧ Item.outcome ∈ p.items)))

/-- 本例限定无关画像不属所需字段。权限、处理范围和保护条件不可用更高收益抵销。 -/
def eligible (r : Request) (p : Plan) :=
  FactStatus.all [(art84Model.expected r.facts).inLitigationPreservationEligible,
    p.authority, p.safeguards, .ofBool (decide (Item.unrelatedProfile ∉ p.items)), suitable r p]

theorem suitable_iff (r : Request) (p : Plan) :
    suitable r p = .established ↔
      (∃ m, p.minutes = some m ∧ m ≤ r.window) ∧ p.target = r.target ∧
        Item.input ∈ p.items ∧ Item.rule ∈ p.items ∧ Item.outcome ∈ p.items := by
  cases hm : p.minutes <;>
    simp [suitable, timely, hm, FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]

theorem eligible_iff (r : Request) (p : Plan) :
    eligible r p = .established ↔
      ((r.facts.evidenceMayBeLost = .established ∨ r.facts.evidenceHardToObtainLater = .established) ∧
       r.facts.inLitigationStage = .established ∧
       r.facts.partyAppliedOrCourtExOfficio = .established) ∧
      p.authority = .established ∧ p.safeguards = .established ∧
      Item.unrelatedProfile ∉ p.items ∧ suitable r p = .established := by
  simp [eligible, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, (art84_evidence_preservation_iff r.facts).1]

inductive Test where
  | holder | personal | both | dominance
  deriving DecidableEq, Repr

/-- 前三项逐项查找更轻方案。最后一项只排除至少一维更轻且另一维不更重的替代项。 -/
def better (t : Test) (y x : Plan) : Bool :=
  match t with
  | .holder => decide (y.holder < x.holder)
  | .personal => decide (y.personal < x.personal)
  | .both => decide (y.holder < x.holder ∨ y.personal < x.personal)
  | .dominance => decide (y.holder ≤ x.holder ∧ y.personal ≤ x.personal ∧
      (y.holder < x.holder ∨ y.personal < x.personal))

/-- 没有查全的备选清单不能证明最小。已查到一个确定的反例就可否定。 -/
def screen (t : Test) (r : Request) (x : Plan) (ys : List Plan) : FactStatus :=
  let initial := if r.alternativesChecked then FactStatus.established else .undetermined
  (eligible r x).and (initial.and
    (FactStatus.any (ys.map fun y => (eligible r y).and (.ofBool (better t y x)))).not)

theorem screen_iff (t : Test) (r : Request) (x : Plan) (ys : List Plan) :
    screen t r x ys = .established ↔
      eligible r x = .established ∧ r.alternativesChecked = true ∧
      ∀ y ∈ ys, eligible r y ≠ .negated → better t y x = false := by
  cases hc : r.alternativesChecked <;>
    simp [screen, hc, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.any_eq_negated_iff, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff] <;> grind

theorem screen_failure_iff (t : Test) (r : Request) (x : Plan) (ys : List Plan) :
    screen t r x ys = .negated ↔
      eligible r x = .negated ∨
      ∃ y ∈ ys, eligible r y = .established ∧ better t y x = true := by
  cases hc : r.alternativesChecked <;>
    simp [screen, hc, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.any_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.ofBool_eq_established_iff]

theorem both_iff (r : Request) (x : Plan) (ys : List Plan) :
    screen .both r x ys = .established ↔
      screen .holder r x ys = .established ∧ screen .personal r x ys = .established := by
  simp only [screen_iff, better, decide_eq_false_iff_not, not_or]
  grind

theorem necessity_of_both (r : Request) (x : Plan) (ys : List Plan)
    (ok : screen .both r x ys = .established) :
    screen .dominance r x ys = .established := by
  obtain ⟨a, b, c⟩ := (screen_iff ..).mp ok
  refine (screen_iff ..).mpr ⟨a, b, ?_⟩
  intro y hy ey
  have h := c y hy ey
  simp [better] at h ⊢
  omega

/-- 同等有效的更轻方案若须读取无关画像，不能据此否决候选措施。 -/
theorem excess_ignored (t : Test) (r : Request) (x y : Plan) (ys : List Plan)
    (extra : Item.unrelatedProfile ∈ y.items) :
    screen t r x (y :: ys) = screen t r x ys := by
  have h : eligible r y = .negated := by
    simp [eligible, FactStatus.all, FactStatus.and_eq_negated_iff, extra, FactStatus.ofBool]
  simp [screen, h, FactStatus.any, FactStatus.negated_and, FactStatus.negated_or]

/-- 即使选项不限于两个，已通过无支配检验而共同最低失败，清单中必有合格的反向排序。 -/
theorem tradeoff_witness (r : Request) (x : Plan) (ys : List Plan)
    (ok : screen .dominance r x ys = .established)
    (fail : screen .both r x ys = .negated) :
    ∃ y ∈ ys, eligible r y = .established ∧
      ((y.holder < x.holder ∧ x.personal < y.personal) ∨
       (x.holder < y.holder ∧ y.personal < x.personal)) := by
  obtain ⟨ex, _, no⟩ := (screen_iff ..).mp ok
  rcases (screen_failure_iff ..).mp fail with bad | ⟨y, hy, ey, less⟩
  · simp [ex] at bad
  have nd := no y hy (by simp [ey])
  refine ⟨y, hy, ey, ?_⟩
  simp [better] at less nd
  omega

/-! ## 狭义比例的敏感性检验

只在假设可公度、两项影响为基数且可相加时使用。权重是正整数，证明收益是相对不保全
的增量，给出非空区间。法律没有给定这些数值。不同估值下结论不一致时不得假装唯一。 -/

structure Band where
  low : Nat
  high : Nat
  ordered : low ≤ high
  deriving Repr

structure Valuation where
  gain : Band
  holderWeight : Band
  personalWeight : Band
  holderPositive : 0 < holderWeight.low
  personalPositive : 0 < personalWeight.low
  deriving Repr

def burden (x : Plan) (h i : Nat) := h * x.holder + i * x.personal

def within (v : Valuation) (g h i : Nat) : Prop :=
  (v.gain.low ≤ g ∧ g ≤ v.gain.high) ∧
  (v.holderWeight.low ≤ h ∧ h ≤ v.holderWeight.high) ∧
  (v.personalWeight.low ≤ i ∧ i ≤ v.personalWeight.high)

/-- margin = 0 容许相等，margin = 1 在整数算例中要求严格超过。 -/
def balance (v : Valuation) (x : Plan) (margin : Nat) : FactStatus :=
  if burden x v.holderWeight.high v.personalWeight.high + margin ≤ v.gain.low then .established
  else if v.gain.high < burden x v.holderWeight.low v.personalWeight.low + margin then .negated
  else .undetermined

theorem burden_mono (x : Plan) {a b c d : Nat} (h : a ≤ b) (i : c ≤ d) :
    burden x a c ≤ burden x b d :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ i)

theorem balance_iff (v : Valuation) (x : Plan) (m : Nat) :
    balance v x m = .established ↔
      ∀ g h i, within v g h i → burden x h i + m ≤ g := by
  constructor
  · intro ok g h i bounds
    have hm := burden_mono x bounds.2.1.2 bounds.2.2.2
    have hg := bounds.1.1
    unfold balance at ok
    split at ok
    · omega
    · split at ok <;> contradiction
  · intro all
    have corner := all v.gain.low v.holderWeight.high v.personalWeight.high
      ⟨⟨Nat.le_refl _, v.gain.ordered⟩, ⟨v.holderWeight.ordered, Nat.le_refl _⟩,
       ⟨v.personalWeight.ordered, Nat.le_refl _⟩⟩
    simp [balance, corner]

theorem balance_failure_iff (v : Valuation) (x : Plan) (m : Nat) :
    balance v x m = .negated ↔
      ∀ g h i, within v g h i → g < burden x h i + m := by
  constructor
  · intro no g h i bounds
    have hm := burden_mono x bounds.2.1.1 bounds.2.2.1
    have hg := bounds.1.2
    unfold balance at no
    split at no
    · contradiction
    · split at no
      · omega
      · contradiction
  · intro all
    have corner := all v.gain.high v.holderWeight.low v.personalWeight.low
      ⟨⟨v.gain.ordered, Nat.le_refl _⟩, ⟨Nat.le_refl _, v.holderWeight.ordered⟩,
       ⟨Nat.le_refl _, v.personalWeight.ordered⟩⟩
    have hm := burden_mono x v.holderWeight.ordered v.personalWeight.ordered
    have hg := v.gain.ordered
    unfold balance
    split
    · omega
    · simp

theorem balance_pending_iff (v : Valuation) (x : Plan) (m : Nat) :
    balance v x m = .undetermined ↔
      (∃ g h i, within v g h i ∧ burden x h i + m ≤ g) ∧
      (∃ g h i, within v g h i ∧ g < burden x h i + m) := by
  have hu : ∀ a : FactStatus, a = .undetermined ↔ a ≠ .negated ∧ a ≠ .established := by
    intro a
    cases a <;> decide
  simp only [hu, Ne, balance_failure_iff, balance_iff, Classical.not_forall, exists_prop,
    Nat.not_lt, Nat.not_le]

/-- 分开报告。只通过无支配和收益检验，不能消除两项明文限制。 -/
def proportional (r : Request) (x : Plan) (ys : List Plan) (v : Valuation) (m : Nat) :=
  (screen .dominance r x ys).and (balance v x m)

def concurrent (r : Request) (x : Plan) (ys : List Plan) (v : Valuation) (m : Nat) :=
  (screen .both r x ys).and (balance v x m)

theorem concurrent_implies_proportional (r : Request) (x : Plan) (ys : List Plan)
    (v : Valuation) (m : Nat) (ok : concurrent r x ys v m = .established) :
    proportional r x ys v m = .established := by
  obtain ⟨a, b⟩ := (FactStatus.and_eq_established_iff ..).mp ok
  exact (FactStatus.and_eq_established_iff ..).mpr ⟨necessity_of_both r x ys a, b⟩

theorem no_offset (r : Request) (x : Plan) (ys : List Plan) (v : Valuation) (m : Nat)
    (fail : eligible r x = .negated ∨
      ∃ y ∈ ys, eligible r y = .established ∧ better .dominance y x = true) :
    proportional r x ys v m = .negated := by
  have h := (screen_failure_iff .dominance r x ys).mpr fail
  simp [proportional, h, FactStatus.negated_and]

/-! ## 裁定形式、理由内容与证据取舍

只讨论已经作成的保全裁定。理由条目标识经阅卷确认的实质内容，不能通过匹配标题代替。
record = none 表示文本待核，some [] 表示已查明未说明任何理由。 -/

inductive Ground where
  | risk | fit | scopeLimit | weighing | other
  | answer (alternative : Plan)
  deriving DecidableEq, Repr

inductive Ruling where
  | written (result signed sealed : FactStatus) (record : Option (List Ground))
  | oral (recorded : FactStatus)
  deriving Repr

def reasonsPresent : Option (List Ground) → FactStatus
  | none => .undetermined
  | some points => .ofBool (!points.isEmpty)

def rulingFacts : Ruling → Art157Facts
  | .written result signed sealed record =>
    ⟨.preservationAndAdvanceExecution, .negated, result.and (reasonsPresent record),
      signed, sealed, .undetermined⟩
  | .oral recorded =>
    ⟨.preservationAndAdvanceExecution, .established, .undetermined,
      .undetermined, .undetermined, recorded⟩

/-- 总体合规结果相同仍可能是不同缺漏。保留每一项的来源和未查明状态。 -/
theorem ruling_fields (a b c : FactStatus) (gs : Option (List Ground)) :
    let w := rulingFacts (.written a b c gs)
    let o := rulingFacts (.oral a)
    w.statesResultAndReasons = a.and (reasonsPresent gs) ∧
    w.signedByJudgeAndClerk = b ∧ w.affixedCourtSeal = c ∧
    w.recordedInMinutes = .undetermined ∧ o.recordedInMinutes = a ∧
    o.statesResultAndReasons = .undetermined ∧ o.signedByJudgeAndClerk = .undetermined ∧
    o.affixedCourtSeal = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def form (d : Ruling) := (art157RulingRules.expected (rulingFacts d)).formCompliant

theorem written_form (a b c : FactStatus) (gs : Option (List Ground)) :
    form (.written a b c gs) = FactStatus.all [a, reasonsPresent gs, b, c] := by
  unfold form
  rw [(art157_full_tristate_spec _).2.2.2.2.2.2]
  simp only [art157RulingRules, LegalModel.literal, rulingFacts]
  generalize reasonsPresent gs = k
  cases a <;> cases b <;> cases c <;> cases k <;> rfl

theorem written_reason_required (a b c : FactStatus) :
    form (.written a b c (some [])) = .negated := by
  rw [written_form]
  simp [FactStatus.all, FactStatus.and_eq_negated_iff, reasonsPresent, FactStatus.ofBool]

theorem oral_record (v : FactStatus) : form (.oral v) = v := by
  cases v <;> rfl

theorem appeal_separate (d : Ruling) :
    (art157RulingRules.expected (rulingFacts d)).appealableUnderArt157 = .negated := by
  apply (art157_full_tristate_spec _).2.1.mpr
  cases d <;> simp [rulingFacts]

/-- 证据规定第97条。只检查该条下是否欠缺采否理由，不适用于保全方式的选择。 -/
def admissionCheck (disputed explained : FactStatus) := disputed.not.or explained

theorem admission_iff (d e : FactStatus) :
    admissionCheck d e = .negated ↔ d = .established ∧ e = .negated := by
  cases d <;> cases e <;> decide

/-- 加强说理建议的具体检验：对同一目标、未确定排除且至少一项更轻的备选逐一回应。
不把该建议当成第157条原文，也不要求书面材料使用固定标题。 -/
def responseNeeded (r : Request) (x y : Plan) : Bool :=
  better .both y x && decide (eligible r y ≠ .negated)

def addressed (r : Request) (x : Plan) (ys : List Plan) (gs : List Ground) : Bool :=
  [Ground.risk, .fit, .scopeLimit, .weighing].all (gs.contains ·) &&
  ys.all (fun y => !responseNeeded r x y || gs.contains (.answer y))

def enhanced (r : Request) (x : Plan) (ys : List Plan)
    (gs : Option (List Ground)) : FactStatus :=
  let present := form (.written .established .established .established gs)
  match gs with
  | none => .undetermined
  | some reasons => present.and (.ofBool (addressed r x ys reasons))

theorem addressed_iff (r : Request) (x : Plan) (ys : List Plan) (gs : List Ground) :
    addressed r x ys gs = true ↔
      .risk ∈ gs ∧ .fit ∈ gs ∧ .scopeLimit ∈ gs ∧ .weighing ∈ gs ∧
      ∀ y ∈ ys, responseNeeded r x y = true → .answer y ∈ gs := by
  simp [addressed, List.all_eq_true, Bool.or_eq_true]
  grind

theorem enhanced_implies_form (r : Request) (x : Plan) (ys : List Plan)
    (gs : Option (List Ground)) (h : enhanced r x ys gs = .established) :
    form (.written .established .established .established gs) = .established := by
  cases gs with
  | none => contradiction
  | some gs => exact ((FactStatus.and_eq_established_iff ..).mp h).1

/-- 两项明文最小要求不能兼得时，仅按无支配标准通过的选择必有具体回应对象。 -/
theorem tradeoff_requires_answer (r : Request) (x : Plan) (ys : List Plan) (gs : List Ground)
    (ok : screen .dominance r x ys = .established)
    (fail : screen .both r x ys = .negated)
    (h : enhanced r x ys (some gs) = .established) :
    ∃ y ∈ ys, eligible r y = .established ∧ .answer y ∈ gs ∧
      ((y.holder < x.holder ∧ x.personal < y.personal) ∨
       (x.holder < y.holder ∧ y.personal < x.personal)) := by
  obtain ⟨y, hy, ey, splitCost⟩ := tradeoff_witness r x ys ok fail
  have fields := ((FactStatus.and_eq_established_iff ..).mp h).2
  have details := (addressed_iff ..).mp ((FactStatus.ofBool_eq_established_iff _).mp fields)
  refine ⟨y, hy, ey, details.2.2.2.2 y hy ?_, splitCost⟩
  simp [responseNeeded, better, ey]
  omega

/-- 对清单的全称结论。候选自身通过无支配检验却不是共同最低时，其他项也无一能
同时达到两个最低值。结论不涉及清单外新设计的措施。 -/
theorem no_common_minimum (r : Request) (x : Plan) (ys : List Plan)
    (ok : screen .dominance r x ys = .established)
    (fail : screen .both r x ys = .negated) :
    ∀ z ∈ x :: ys, screen .both r z (x :: ys) ≠ .established := by
  obtain ⟨y, hy, ey, opposed⟩ := tradeoff_witness r x ys ok fail
  obtain ⟨ex, _, nd⟩ := (screen_iff ..).mp ok
  intro z hz win
  obtain ⟨ez, _, lo⟩ := (screen_iff ..).mp win
  have lx := lo x (by simp) (by simp [ex])
  have ly := lo y (by simp [hy]) (by simp [ey])
  simp [better] at lx ly
  rcases List.mem_cons.mp hz with eq | mem
  · subst z
    omega
  · have notBetter := nd z mem (by simp [ez])
    simp [better] at notBetter
    omega

/-! ## 假想的历史决策核查。完整记录将在十二分钟后被覆盖。 -/

def review : Request where
  facts := ⟨.established, .undetermined, .established, .established, .undetermined,
    .undetermined, .undetermined, .undetermined, .undetermined⟩
  target := ⟨1, 1, 1⟩
  window := 12
  alternativesChecked := true

/-- 本例只证成灭失风险和诉中路径，不据此断定将来取证难度或诉前路径。 -/
theorem separate_paths :
    review.facts.evidenceHardToObtainLater = .undetermined ∧
    (art84Model.expected review.facts).inLitigationPreservationEligible = .established ∧
    (art84Model.expected review.facts).preActionPreservationEligible = .undetermined ∧
    review.facts.courtAtEvidenceLocation = .undetermined ∧
    review.facts.courtAtRespondentDomicile = .undetermined ∧
    review.facts.courtHasCaseJurisdiction = .undetermined := by decide

def capture (h i : Nat) : Plan where
  target := review.target
  items := [.input, .rule, .outcome]
  minutes := some 12
  authority := .established
  safeguards := .established
  holder := h
  personal := i

/-- 在线快照停机短但接触人员较多，隔离提取负担相反。 -/
def snapshot := capture 1 3
def isolated := capture 3 1

def focusHolder : Valuation := ⟨⟨5, 5, by decide⟩, ⟨2, 2, by decide⟩,
  ⟨1, 1, by decide⟩, by decide, by decide⟩

def focusPerson : Valuation := ⟨⟨5, 5, by decide⟩, ⟨1, 1, by decide⟩,
  ⟨2, 2, by decide⟩, by decide, by decide⟩

theorem suitability_tests :
    suitable review { snapshot with minutes := some 11 } = .established ∧
    suitable review snapshot = .established ∧
    suitable { review with window := 11 } snapshot = .negated ∧
    suitable review { snapshot with minutes := some 13 } = .negated ∧
    suitable review { snapshot with minutes := none } = .undetermined ∧
    suitable review { snapshot with items := [.input, .outcome] } = .negated ∧
    suitable review { snapshot with items := [.rule, .outcome] } = .negated ∧
    suitable review { snapshot with items := [.input, .rule] } = .negated ∧
    suitable review { snapshot with target := ⟨2, 1, 1⟩ } = .negated := by decide

theorem legal_limits (s : FactStatus) :
    let excessive := { snapshot with items := Item.unrelatedProfile :: snapshot.items }
    suitable review excessive = .established ∧
    eligible review excessive = .negated ∧
    eligible review { snapshot with authority := s } = s ∧
    eligible review { snapshot with safeguards := s } = s ∧
    eligible { review with facts := { review.facts with
      evidenceMayBeLost := .negated
      evidenceHardToObtainLater := s } } snapshot = s := by
  cases s <;> decide

theorem necessity_tests (s : FactStatus) :
    let lighter := capture 1 1
    screen .dominance review snapshot [{ lighter with authority := s }] = s.not ∧
    screen .dominance review snapshot [{ lighter with minutes := some 13 }] = .established ∧
    screen .dominance review snapshot [{ lighter with items := [.outcome] }] = .established ∧
    screen .dominance review snapshot [{ lighter with target := ⟨1, 2, 1⟩ }] = .established ∧
    screen .dominance review snapshot [{ lighter with target := ⟨1, 1, 2⟩ }] = .established ∧
    screen .dominance review snapshot [snapshot] = .established ∧
    screen .dominance review isolated [lighter] = .negated := by
  cases s <;> decide

theorem incomplete_search :
    let openList := { review with alternativesChecked := false }
    screen .dominance openList snapshot [] = .undetermined ∧
    screen .dominance openList snapshot [capture 1 1] = .negated ∧
    screen .both review snapshot [{ isolated with minutes := none }] = .undetermined ∧
    screen .dominance review snapshot [{ isolated with minutes := none }] = .established := by decide

theorem rival_minima :
    screen .holder review snapshot [isolated] = .established ∧
    screen .personal review snapshot [isolated] = .negated ∧
    screen .holder review isolated [snapshot] = .negated ∧
    screen .personal review isolated [snapshot] = .established ∧
    screen .dominance review snapshot [isolated] = .established ∧
    screen .dominance review isolated [snapshot] = .established ∧
    screen .both review snapshot [isolated] = .negated ∧
    screen .both review isolated [snapshot] = .negated := by decide

theorem redesign_restores_both :
    screen .both review (capture 1 1) [snapshot, isolated] = .established ∧
    screen .dominance review snapshot [isolated, capture 1 1] = .negated ∧
    screen .dominance review isolated [snapshot, capture 1 1] = .negated := by decide

theorem weight_reversal :
    proportional review snapshot [isolated] focusHolder 0 = .established ∧
    proportional review isolated [snapshot] focusHolder 0 = .negated ∧
    proportional review snapshot [isolated] focusPerson 0 = .negated ∧
    proportional review isolated [snapshot] focusPerson 0 = .established ∧
    concurrent review snapshot [isolated] focusHolder 0 = .negated := by decide

theorem narrow_tests :
    balance focusHolder snapshot 0 = .established ∧
    balance focusHolder snapshot 1 = .negated ∧
    balance focusPerson isolated 1 = .negated ∧
    balance { focusHolder with gain := ⟨4, 5, by decide⟩ } snapshot 0 = .undetermined ∧
    balance { focusHolder with gain := ⟨3, 4, by decide⟩ } snapshot 0 = .negated ∧
    balance { focusHolder with gain := ⟨6, 7, by decide⟩ } snapshot 1 = .established := by decide

/-- 对同一措施，累计满足说与有限权衡说在给定估值下给出不同答案。 -/
theorem selection_readings :
    Interpretation.DisagreeOn
      (fun p => eligible review p = .established ∧ eligible review isolated = .established)
      (fun p => concurrent review p [isolated] focusHolder 0 = .established)
      (fun p => proportional review p [isolated] focusHolder 0 = .established) := by
  exact ⟨snapshot, by decide, Or.inr (by decide)⟩

theorem response_tests :
    responseNeeded review snapshot isolated = true ∧
    responseNeeded review snapshot { isolated with minutes := none } = true ∧
    responseNeeded review snapshot { isolated with minutes := some 13 } = false ∧
    responseNeeded review snapshot { isolated with target := ⟨1, 1, 2⟩ } = false ∧
    responseNeeded review snapshot snapshot = false ∧
    responseNeeded review isolated snapshot = true := by decide

def coreReasons := [Ground.risk, .fit, .scopeLimit, .weighing]
def reasoned := Ground.answer isolated :: coreReasons

theorem reasons_cannot_authorize :
    let blocked := { snapshot with authority := .negated }
    enhanced review blocked [isolated] (some reasoned) = .established ∧
    balance focusHolder blocked 0 = .established ∧
    proportional review blocked [isolated] focusHolder 0 = .negated := by decide

theorem reasons_tests :
    form (.written .established .established .established none) = .undetermined ∧
    form (.written .established .established .established (some [.risk])) = .established ∧
    enhanced review snapshot [isolated] none = .undetermined ∧
    enhanced review snapshot [isolated] (some coreReasons) = .negated ∧
    enhanced review snapshot [isolated] (some (.answer snapshot :: coreReasons)) = .negated ∧
    enhanced review snapshot [isolated] (some reasoned) = .established ∧
    enhanced review snapshot [isolated, capture 1 1] (some reasoned) = .negated := by decide

/-- 保全裁定的理由、取舍证据的理由和选择本身不能互相替代。 -/
theorem independent_reasons :
    concurrent review (capture 1 1) [snapshot, isolated] focusHolder 0 = .established ∧
    admissionCheck .negated .negated = .established ∧
    form (.written .established .established .established (some [])) = .negated ∧
    form (.written .established .established .established (some reasoned)) = .established ∧
    admissionCheck .established .negated = .negated ∧
    enhanced review snapshot [isolated] (some reasoned) = .established ∧
    proportional review snapshot [isolated] focusPerson 0 = .negated := by decide

/-- 仅按形式要件与额外要求逐项回应反向排序的解释不同。 -/
theorem reasoning_readings :
    Interpretation.DisagreeOn
      (fun gs : List Ground => .risk ∈ gs ∧ .fit ∈ gs)
      (fun gs => form (.written .established .established .established (some gs)) = .established)
      (fun gs => enhanced review snapshot [isolated] (some gs) = .established) := by
  exact ⟨coreReasons, by decide, Or.inl (by decide)⟩

end CnLaw.Findings.PreservationProportionality
