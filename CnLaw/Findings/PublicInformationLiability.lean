import CnLaw.Semantics.Economic.PersonalInformation.AutomatedDecision
import CnLaw.Semantics.Economic.PersonalInformation.PiplIncident
import CnLaw.Semantics.Economic.PersonalInformation.Deletion
import CnLaw.Semantics.CivilCommercial.Tort.OnlineInfringeNoticeLoop
import CnLaw.Generated.CivilCommercial.CivilCodeTort
import CnLaw.Generated.CivilCommercial.CivilCodePersonality
import CnLaw.Semantics.Economic.PersonalInformation.PenaltyLiability
import CnLawNational.S.Economic.S064
import CnLaw.Semantics.Economic.PersonalInformation.ImpactAssessment
import CnLaw.Semantics.Economic.PersonalInformation.HandlingChain
import CnLaw.Semantics.Procedural.CivilProcedure.GeneralEvidenceRefusal
import CnLaw.Semantics.Procedural.CivilProcedure.AppraisalApplication
import CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence
import CnLaw.Semantics.Procedural.CivilProcedurePart1.PreservationCoercionAndFees

/-!
# 公开个人信息的再利用与损害赔偿

限自 2021 年 11 月 1 日起两法共同适用的处理，同一自然人、处理者、行为、
时点、损害及请求。主要检验《民法典》第 1036 条第 2 项与《个人信息保护法》
第 69 条第 1 款在赔偿问题上的交集。另核第 1 项。其他独立处理事由已排除。
每条只给出一个方向的约束。免责候选和赔偿触发都需要外部认定，
把两者各自当作终局指令是待检验的假设。
-/

namespace CnLaw.Findings.PublicInformationLiability

open CnLaw.Organization
open CnLaw.Semantics.Economic.PersonalInformation.PenaltyLiability

open CnLaw.Generated.CivilCodePersonality CnLawNational.S.Economic.S064 in
theorem provisionPaths :
    sec_1035.hasPath [1, 4] = true ∧ sec_1036.hasPath [1, 1] = true ∧
    sec_1036.hasPath [1, 2] = true ∧ sec_1036.hasPath [1, 3] = true ∧
    s_13.hasPath [1, 1] = true ∧ s_13.hasPath [1, 6] = true ∧ s_13.live "2" ∧
    s_14.live "1" ∧ s_27.live "1" ∧ s_69.live "1" := by decide

/-- 未披露的事实留为未定。两项合理性、两项重大性分别评价。 -/
structure Facts where
  published : FactStatus       -- 自行公开或其他已合法公开
  civilReasonable : FactStatus -- 民法典初步合理评价
  withinScope : FactStatus     -- 个保法公开信息的合理范围
  refused : FactStatus         -- 明确拒绝
  impact : FactStatus          -- 对个人权益有重大影响
  majorInjury : FactStatus     -- 侵害重大利益
  consent : FactStatus         -- 针对本处理的有效同意
  infringement : FactStatus    -- 独立判断的权益侵害
  damage : FactStatus
  causation : FactStatus
  noFaultShown : FactStatus    -- 否定表示经审理未能证明无过错
  deriving DecidableEq, Repr

def exemption (f : Facts) : FactStatus :=
  ((f.published.and f.civilReasonable).and f.refused.not).and f.majorInjury.not

/-- 第 27 条后句的同意缺口。前句的合理范围或拒绝不关闭此项检查。 -/
def missingConsent (f : Facts) : FactStatus :=
  (f.published.and f.impact).and f.consent.not

/-- 第 13 条第 1 款第 6 项与第 27 条合读，仅检验能否依公开路径免同意。 -/
def publicBasis (f : Facts) : FactStatus :=
  ((f.published.and f.withinScope).and f.refused.not).and f.impact.not

/-- 把“造成损害”拆为损害和因果。复用上游模型的举证方向与未定输出。 -/
def damages (f : Facts) : FactStatus :=
  article69Paragraph1.expected f.infringement (f.damage.and f.causation) f.noFaultShown.not

theorem damages_iff (f : Facts) :
    damages f = .established ↔
    f.infringement = .established ∧ f.damage = .established ∧
    f.causation = .established ∧ f.noFaultShown = .negated := by
  simp only [damages, article69Paragraph1_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

/-- 即使其余三项已确定，摘要未载举证结果与处理者已经证明无过错，
在上游模型中均不触发第 69 条，也都不据此宣告免责。 -/
theorem proofBoundary (f : Facts) (hi : f.infringement = .established)
    (hd : f.damage = .established) (hc : f.causation = .established)
    (hn : f.noFaultShown ≠ .negated) : damages f = .undetermined := by
  unfold damages
  rw [hi, hd, hc]
  cases h : f.noFaultShown
  · rfl
  · exact False.elim (hn h)
  · rfl

/-- 对第 1036 条第 2 项的初评依次加入不同条件。均为解释试验。
basis 只核处理基础，aligned 另要求公开使用本身在个保法合理范围内。 -/
inductive Reading where
  | separate | impactOnly | basis | aligned
  deriving DecidableEq, Repr

def extra (r : Reading) (f : Facts) : FactStatus :=
  match r with
  | .separate => .established
  | .impactOnly => (missingConsent f).not
  | .basis => f.consent.or (publicBasis f)
  | .aligned => f.withinScope.and (f.consent.or (publicBasis f))

def candidate (r : Reading) (f : Facts) := (exemption f).and (extra r f)

def opposed (r : Reading) (f : Facts) : Prop :=
  candidate r f = .established ∧ damages f = .established

/-- 同一答案是否能满足两条单向指令？索引包含处理环节、时点与请求。
对不同索引允许分别回答，即使它们涉及同一人和同一批信息。 -/
def compatible {K : Type} (x y : K) (immune liable : FactStatus) : Prop :=
  ∃ pay : K → Bool, (immune = .established → pay x = false) ∧
    (liable = .established → pay y = true)

theorem noCommonAnswer {K : Type} [DecidableEq K] (x y : K) (e d : FactStatus) :
    ¬ compatible x y e d ↔ x = y ∧ e = .established ∧ d = .established := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply Decidable.byContradiction
      intro hne
      exact h ⟨fun k => decide (k = y), by simp [hne], by simp⟩
    · apply Decidable.byContradiction
      intro hn
      exact h ⟨fun _ => true, fun e => (hn e).elim, fun _ => rfl⟩
    · apply Decidable.byContradiction
      intro hn
      exact h ⟨fun _ => false, fun _ => rfl, fun e => (hn e).elim⟩
  · rintro ⟨rfl, he, hd⟩ ⟨pay, a, b⟩
    exact Bool.false_ne_true ((a he).symm.trans (b hd))

theorem incompatible_iff {K : Type} [DecidableEq K] (x y : K) (r : Reading) (f : Facts) :
    ¬ compatible x y (candidate r f) (damages f) ↔ x = y ∧ opposed r f := by
  exact noCommonAnswer x y _ _

theorem opposed_iff (r : Reading) (f : Facts) :
    opposed r f ↔ opposed .separate f ∧ extra r f = .established := by
  simp only [opposed, candidate, FactStatus.and_eq_established_iff, extra,
    true_and, and_assoc, and_comm]

/-- 若另行接受“同一行为适用该免责即排除相应侵害”，则无相反指令。
下文保留不接受该前提的全部反例。 -/
theorem exclusionSuffices (r : Reading) (f : Facts)
    (h : candidate r f = .established → f.infringement = .negated) :
    ¬ opposed r f := by
  rintro ⟨he, hd⟩
  have hi := (damages_iff f).mp hd |>.1
  rw [h he] at hi
  contradiction

/-- 固定其余八项，仅留下合理范围、重大影响与有效同意三个自由度。 -/
def family (p i c : FactStatus) : Facts :=
  ⟨.established, .established, p, .negated, i, .negated, c,
    .established, .established, .established, .negated⟩

theorem completeFamily (f : Facts) :
    opposed .separate f ↔ f = family f.withinScope f.impact f.consent := by
  cases f
  simp only [opposed, damages_iff, candidate, extra, exemption, family,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    Facts.mk.injEq, and_true, true_and, and_assoc]

/-- 下列缩减对三态输入也成立，未认定不等于否定。 -/
theorem familyCriteria (p i c : FactStatus) :
    (opposed .impactOnly (family p i c) ↔ i = .negated ∨ c = .established) ∧
    (opposed .basis (family p i c) ↔ c = .established ∨ p = .established ∧ i = .negated) ∧
    (opposed .aligned (family p i c) ↔
      p = .established ∧ (c = .established ∨ i = .negated)) := by
  rw [opposed_iff .impactOnly, opposed_iff .basis, opposed_iff .aligned]
  simp only [completeFamily, extra, publicBasis, missingConsent,
    family, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]
  grind

/-- 从原始 11 位二值试验保留编号。八个固定位置贡献 899。 -/
def row (p i c : Bool) :=
  family (FactStatus.ofBool p) (FactStatus.ofBool i) (FactStatus.ofBool c)

def numbered : List (Nat × Facts) :=
  [false, true].flatMap fun c => [false, true].flatMap fun i =>
    [false, true].map fun p =>
      (899 + 4 * p.toNat + 16 * i.toNat + 64 * c.toNat, row p i c)

def remaining (r : Reading) : List Nat :=
  (numbered.filter fun e =>
    candidate r e.2 == .established && damages e.2 == .established).map Prod.fst

theorem eightRows :
    remaining .separate = [899,903,915,919,963,967,979,983] ∧
    remaining .impactOnly = [899,903,963,967,979,983] ∧
    remaining .basis = [903,963,967,979,983] ∧
    remaining .aligned = [903,967,983] := by decide

/-- 只把后句缺口放在公开路径内部会漏掉 R915。明确拒绝也不关闭后句。 -/
theorem outsideScope (f : Facts) (hp : f.published = .established)
    (hi : f.impact = .established) (hc : f.consent = .negated) :
    missingConsent f = .established ∧ publicBasis f = .negated ∧
    missingConsent { f with refused := .established } = .established ∧
    missingConsent { f with withinScope := .negated } = .established := by
  simp [missingConsent, publicBasis, hp, hi, hc, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem refusal (f : Facts) (r : Reading) (hr : f.refused = .established) :
    candidate r f = .negated ∧ publicBasis f = .negated := by
  simp [candidate, exemption, publicBasis, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, hr]

/-- R919 和 R903 只差“重大影响”，后者在两种解释下都保留。 -/
theorem interpretiveDifference : Interpretation.DisagreeOn
    (fun f => f.published = .established ∧ f.withinScope = .established)
    (opposed .separate) (opposed .impactOnly) := by
  refine ⟨row true true false, ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · exact (completeFamily _).mpr rfl
  · rw [row, (familyCriteria _ _ _).1]
    decide

/-- R903 相反指令仍在。只变更侵害事实，另外三项赔偿要件不随之改变。 -/
theorem survivor :
    opposed .aligned (row true false false) ∧
    ¬ opposed .aligned { row true false false with infringement := .negated } := by
  constructor
  · rw [row, (familyCriteria _ _ _).2.2]
    decide
  · exact exclusionSuffices _ _ (fun _ => rfl)

/-- 拒绝前不侵权与拒绝后不适用第 2 项不能跨时点拼接。 -/
theorem distinctStages (r : Reading) (before after : Facts)
    (h₁ : before.infringement = .negated) (h₂ : after.refused = .established) :
    ¬ opposed r before ∧ ¬ opposed r after := by
  constructor
  · exact exclusionSuffices r before (fun _ => h₁)
  · intro h
    have he := h.1
    rw [(refusal after r h₂).1] at he
    contradiction

/-- 第 1036 条任一其他项若已就同一请求独立成立，排除第 2 项并不消除对立。
第 1 项须在同意范围内且合理，第 3 项须另查保护目的与合理性。 -/
def anyExemption (r : Reading) (f : Facts) (first third : FactStatus) :=
  (first.or (candidate r f)).or third

theorem otherGrounds (r : Reading) (f : Facts) (a b : FactStatus) :
    (anyExemption r f a b = .established ∧ damages f = .established) ↔
    opposed r f ∨ ((a = .established ∨ b = .established) ∧ damages f = .established) := by
  simp only [anyExemption, FactStatus.or_eq_established_iff, opposed]
  grind

/-- 把案件摘要作为部分信息。仅核对已披露的坐标，不补出其余事实。
每项是一条取值约束，未披露的维度不列入。 -/
def matchesRows (observed : List (Facts → FactStatus × FactStatus)) : List Nat :=
  (numbered.filter fun e => observed.all fun test =>
    let (actual, expected) := test e.2
    actual == expected).map Prod.fst

/-- 广州互联网法院小李案只取公开执业资料的四个坐标。
R915 与这四点相容，免责合理性与重大利益等仍未证明。 -/
theorem liProjection :
    matchesRows [fun f => (f.published, .established),
      fun f => (f.withinScope, .negated), fun f => (f.impact, .established),
      fun f => (f.consent, .negated)] = [915] ∧
    ¬ opposed .separate { row false true false with civilReasonable := .undetermined } := by
  constructor
  · decide
  · rw [completeFamily]
    decide

/-- 麦某波案只取超范围、未经授权两项，不把“明显影响”改写为法定重大影响。
杨某案分开看拒绝前后的排除事实。 -/
theorem caseFilters :
    matchesRows [fun f => (f.withinScope, .negated),
      fun f => (f.consent, .negated)] = [899,915] ∧
    matchesRows [fun f => (f.infringement, .negated)] = [] ∧
    matchesRows [fun f => (f.refused, .established)] = [] := by decide

/-- 同一公开信息用途的边界对照。即使缺少重大影响下的同意，
也不能据此补齐侵害、损害、因果或无过错举证结果。 -/
theorem independentEvidence (f : Facts) (h : missingConsent f = .established)
    (r : Reading) :
    missingConsent { f with damage := .undetermined } = .established ∧
    ¬ opposed r { f with damage := .undetermined } ∧
    ¬ opposed r { f with causation := .undetermined } ∧
    ¬ opposed r { f with infringement := .undetermined } ∧
    ¬ opposed r { f with noFaultShown := .undetermined } := by
  exact ⟨h, by simp [opposed, damages_iff], by simp [opposed, damages_iff],
    by simp [opposed, damages_iff], by simp [opposed, damages_iff]⟩

/-! ## 同一组认定能否保留？

以下逐一假设对齐后的第 2 项候选已被采纳，只检验它对同一项指摘的效力。
不从案件摘要补出采纳事实。违法性阻却在此作用于规范意义的侵害，
不设第 69 条以外的独立要件。 -/

open CnLaw.Generated.CivilCodeTort CnLawNational.S.Economic.S064 in
theorem tortPaths : sec_1165.live "2" ∧ sec_1178.live "1" ∧ s_8.live "1" := by decide

/-- 无过错解释拆为实体判断和举证效果。sufficient 表示采纳免责事实
本身足以完成无过错证明。独立抗辩暂不决定优先次序。 -/
inductive Role where
  | justification
  | noFault (sufficient : Bool)
  | defence
  deriving DecidableEq, Repr

/-- 采纳候选后对既有认定的额外要求，不改写原记录。
faultFree 为假设世界中确实无过错，与审理后的举证结果分开。 -/
def requires (r : Role) (f : Facts) (faultFree : Bool) : FactStatus :=
  match r with
  | .justification => f.infringement.not
  | .noFault sufficient =>
    if sufficient then (FactStatus.ofBool faultFree).and f.noFaultShown
    else FactStatus.ofBool faultFree
  | .defence => .established

def survives (r : Role) (f : Facts) (faultFree : Bool) : Prop :=
  opposed .aligned f ∧ requires r f faultFree = .established

/-- 保持原来的侵害与举证认定。两种强约束各自排除全部对立。
只作实体判断时，确实无过错与未证成无过错可以并存。 -/
theorem survives_iff (r : Role) (f : Facts) (free : Bool) :
    survives r f free ↔ opposed .aligned f ∧
      (r = .defence ∨ (r = .noFault false ∧ free = true)) := by
  unfold survives
  apply and_congr_right
  intro h
  obtain ⟨hi, _, _, hn⟩ := (damages_iff f).mp h.2
  cases r with
  | justification => simp [requires, hi, FactStatus.not]
  | noFault s => cases s <;> cases free <;> simp [requires, hn, FactStatus.ofBool, FactStatus.and]
  | defence => simp [requires]

/-- 只有分别改变相应认定才能与强解释相容。无过错举证成功后，
原第 69 条模型保持未定，不能据此反推第 1036 条适用。 -/
theorem reassess (f : Facts) (h : opposed .aligned f) :
    let j := { f with infringement := .negated }
    let p := { f with noFaultShown := .established }
    (candidate .aligned j = .established ∧ requires .justification j false = .established ∧
      damages j = .negated) ∧
    (candidate .aligned p = .established ∧ requires (.noFault true) p true = .established ∧
      damages p = .undetermined) := by
  obtain ⟨hi, hd, hc, hn⟩ := (damages_iff f).mp h.2
  refine ⟨⟨h.1, rfl, ?_⟩, h.1, rfl, proofBoundary _ hi hd hc (by intro hneg; cases hneg)⟩
  dsimp [damages]
  rw [hd, hc, hn]
  rfl

/-- 只阻却“欠缺处理基础”这一项指摘时，另有侵害（如违反质量义务
并构成权益侵害）能否独立支撑原结论？两项须穷尽本请求的侵害评价。 -/
theorem limitedJustification (f : Facts) (basisWrong otherWrong : FactStatus)
    (hs : f.infringement = basisWrong.or otherWrong) (hb : basisWrong = .negated) :
    opposed .aligned f ↔ candidate .aligned f = .established ∧
      otherWrong = .established ∧ f.damage = .established ∧
      f.causation = .established ∧ f.noFaultShown = .negated := by
  simp [opposed, damages_iff, hs, hb, FactStatus.or_eq_established_iff]

/-- 另作优先假设。只计算抗辩过滤后仍有效的给付指令，
不把原第 69 条未触发解释为终局不赔。 -/
def afterDefence (e d : FactStatus) : FactStatus := e.not.and d

theorem priorityBoundary (e d : FactStatus) :
    (afterDefence e d = .established ↔ e = .negated ∧ d = .established) ∧
    (afterDefence e d = .negated ↔ e = .established ∨ d = .negated) ∧
    (d = .established → afterDefence e d = e.not) := by
  cases e <;> cases d <;> decide

/-- 抗辩优先使同一请求可满足。若两项起初均触发，
保留免责指令后唯一可选的是不赔。 -/
theorem defenceResult {K : Type} (k : K) (e d : FactStatus) :
    compatible k k e (afterDefence e d) ∧
    (e = .established → d = .established → ∀ pay : K → Bool,
      ((e = .established → pay k = false) ∧
       (afterDefence e d = .established → pay k = true)) ↔ pay k = false) := by
  have ht := (priorityBoundary e d).1
  constructor
  · refine ⟨fun _ => decide (e = .negated), ?_, ?_⟩
    · intro he
      simp [he]
    · intro hd
      simp [(ht.mp hd).1]
  · intro he _ pay
    simp [he, afterDefence, FactStatus.not, FactStatus.negated_and]

/-- 逐行核对同一给付请求。先检验原指令不相容，再检验四种约束，
最后另加抗辩优先。对三行以外的输入也适用。 -/
def roleTest (f : Facts) : Prop :=
  ¬ compatible () () (candidate .aligned f) (damages f) ∧
  (∀ free, ¬ survives .justification f free) ∧
  (∀ free, survives (.noFault false) f free ↔ free = true) ∧
  (∀ free, ¬ survives (.noFault true) f free) ∧
  (∀ free, survives .defence f free) ∧
  afterDefence (candidate .aligned f) (damages f) = .negated

theorem roleTest_iff (f : Facts) : roleTest f ↔ opposed .aligned f := by
  constructor
  · intro h
    exact ((incompatible_iff () () .aligned f).mp h.1).2
  · intro h
    refine ⟨(incompatible_iff _ _ _ _).mpr ⟨rfl, h⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [survives_iff, h, h.1, afterDefence, FactStatus.not, FactStatus.and]

/-- R903 只能依公开路径。把重大影响改为有，即落入 R919。 -/
theorem test903 :
    roleTest (row true false false) ∧ publicBasis (row true false false) = .established ∧
    ¬ roleTest (row true true false) := by
  simp only [roleTest_iff, row, (familyCriteria _ _ _).2.2]
  decide

/-- R967 两个基础并存。拿掉有效同意，仍是 R903。 -/
theorem test967 :
    roleTest (row true false true) ∧ publicBasis (row true false true) = .established ∧
    roleTest { row true false true with consent := .negated } := by
  exact ⟨(roleTest_iff _).mpr ⟨rfl, rfl⟩, rfl, test903.1⟩

/-- R983 不能单凭公开免同意。未取得同意和同意待核的效果不同。 -/
theorem test983 :
    let f := row true true true
    roleTest f ∧ publicBasis f = .negated ∧
    candidate .aligned { f with consent := .negated } = .negated ∧
    candidate .aligned { f with consent := .undetermined } = .undetermined ∧
    afterDefence (candidate .aligned { f with consent := .undetermined })
      (damages f) = .undetermined := by
  exact ⟨(roleTest_iff _).mpr ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem roleDifference : Interpretation.DisagreeOn
    (fun f => candidate .aligned f = .established)
    (fun f => survives (.noFault false) f true)
    (fun f => survives (.noFault true) f true) := by
  exact ⟨row true false false, rfl, Or.inl
    ⟨(test903.1.2.2.1 true).mpr rfl, test903.1.2.2.2.1 true⟩⟩

/-! ## 已公开的原始记录与加工后的信息质量

限于不准确或不完整这一类指摘。原 f 的公开性、初评合理性针对来源和使用，
侵害、损害、因果及举证结果则必须都针对所争输出的质量。原行不提供下列
五项新事实。尤其不能由两条记录均公开推出二者属于同一人这一关联也已公开。 -/

open CnLaw.Generated.CivilCodePersonality CnLawNational.S.Economic.S064 in
theorem correctionPaths :
    sec_1037.live "1" ∧ s_8.live "1" ∧ s_46.live "1" ∧ s_46.live "2" := by decide

structure Quality where
  inaccurate : FactStatus
  incomplete : FactStatus
  breach : FactStatus        -- 独立评价第 8 条义务违反，不从错误自动推断
  outputPublic : FactStatus  -- 所争内容或归属关系本身已合法公开
  itemOne : FactStatus       -- 本人同意范围内实施且初评合理，另核有效同意
  deriving DecidableEq, Repr

def defect (q : Quality) := q.inaccurate.or q.incomplete

/-- 第 46 条第 1 款的请求权路径。发现缺陷与已提出请求分开，
第 2 款的核实及及时更正、补充义务另审。 -/
def correctionRight (q : Quality) (discovered : FactStatus) :=
  (defect q).and discovered

/-- 只筛本专题的第 8 条质量致损路径。复用第 69 条的原有四项认定。 -/
def qualityClaim (f : Facts) (q : Quality) :=
  ((defect q).and q.breach).and (damages f)

theorem qualityClaim_iff (f : Facts) (q : Quality) :
    qualityClaim f q = .established ↔
      (q.inaccurate = .established ∨ q.incomplete = .established) ∧
      q.breach = .established ∧ f.infringement = .established ∧
      f.damage = .established ∧ f.causation = .established ∧ f.noFaultShown = .negated := by
  simp only [qualityClaim, defect, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, damages_iff, and_assoc]

/-- 请求更正不以赔偿要件齐备为条件。 -/
theorem correctionBoundary (f : Facts) (q : Quality) (h : defect q = .established) :
    correctionRight q .established = .established ∧
    qualityClaim { f with damage := .negated } q = .negated ∧
    qualityClaim { f with infringement := .negated } q = .negated := by
  simp [correctionRight, qualityClaim, h, damages, article69Paragraph1_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.and_established]

/-- 逐项撤去质量义务违反、因果或举证失败的认定。 -/
theorem qualityUncertainty (f : Facts) (q : Quality)
    (h : qualityClaim f q = .established) :
    qualityClaim f { q with breach := .undetermined } = .undetermined ∧
    qualityClaim { f with causation := .undetermined } q = .undetermined ∧
    qualityClaim { f with noFaultShown := .established } q = .undetermined ∧
    qualityClaim { f with noFaultShown := .undetermined } q = .undetermined := by
  rw [qualityClaim, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff] at h
  obtain ⟨⟨hd, hb⟩, h69⟩ := h
  have hq : defect { q with breach := .undetermined } = .established := hd
  obtain ⟨hi, hx, hc, hn⟩ := (damages_iff f).mp h69
  simp only [qualityClaim, hq, hd, hb, h69]
  simp [damages, hi, hx, hc, hn, article69Paragraph1, FactStatus.and, FactStatus.not]

/-- 争议输出的两个初步依据。试验性要求第 2 项所涉信息同一，
只考察本人同意和第 2 项，第 3 项另审。
初评未吸收本次质量评价。 -/
def outputGround (f : Facts) (q : Quality) :=
  ((candidate .aligned f).and q.outputPublic).or (f.consent.and q.itemOne)

/-- 限于使用权限、把质量纳入合理性、将初评扩至质量三种解释。
第一种下免责不及质量请求，第二种假设同一输出的质量违法排除合理性。
第三种故意保留相反指令供检验。 -/
inductive Reach where
  | useOnly | integrated | blanket
  deriving DecidableEq, Repr

def qualityShield (r : Reach) (f : Facts) (q : Quality) : FactStatus :=
  match r with
  | .useOnly => .negated
  | .integrated => (outputGround f q).and q.breach.not
  | .blanket => outputGround f q

/-- 若给抗辩优先效力，观察本项给付指令。未定不作抗辩失败处理。 -/
def qualityPayment (r : Reach) (f : Facts) (q : Quality) :=
  afterDefence (qualityShield r f q) (qualityClaim f q)

/-- 先不假设优先。异项指摘可以分别作答。同一质量请求上，只有扩张
读法、至少一个初步依据、质量致损路径三者同时成立才无共同答案。 -/
theorem qualityConflict (r : Reach) (f : Facts) (q : Quality) :
    compatible false true (outputGround f q) (qualityClaim f q) ∧
    (¬ compatible true true (qualityShield r f q) (qualityClaim f q) ↔
      r = .blanket ∧
      ((candidate .aligned f = .established ∧ q.outputPublic = .established) ∨
       (f.consent = .established ∧ q.itemOne = .established)) ∧
      qualityClaim f q = .established) := by
  refine ⟨⟨id, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rw [noCommonAnswer]
  cases r <;> simp [qualityShield, outputGround, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, qualityClaim_iff]
  grind

theorem qualityPriority (f : Facts) (q : Quality) (h : qualityClaim f q = .established) :
    qualityPayment .useOnly f q = .established ∧
    qualityPayment .integrated f q = .established ∧
    qualityPayment .blanket f q = (outputGround f q).not := by
  have hb := ((qualityClaim_iff _ _).mp h).2.1
  simp [qualityPayment, qualityShield, afterDefence, h, hb, FactStatus.not,
    FactStatus.and_negated, FactStatus.and_established]

/-- 对照更宽的解释，不要求加工后的归属本身已公开。
若把原来源免责直接移用到质量请求，再赋予优先效力，结果相反。
这一步是附加假设，不能由来源公开推出。 -/
theorem sourceTransfer (f : Facts) (q : Quality) (he : candidate .aligned f = .established)
    (hc : qualityClaim f q = .established) (hp : q.outputPublic = .negated)
    (hi : f.consent.and q.itemOne = .negated) :
    qualityPayment .blanket f q = .established ∧
    ¬ compatible true true (candidate .aligned f) (qualityClaim f q) ∧
    afterDefence (candidate .aligned f) (qualityClaim f q) = .negated := by
  rw [(qualityPriority _ _ hc).2.2, noCommonAnswer, outputGround, he, hc, hp, hi]
  decide

/-- R903 未获同意。两条公开记录新生成的错联本身若未公开，
即使扩张免责也挡不住本项给付。 -/
theorem quality903 (q : Quality) :
    let f := row true false false
    outputGround f q = q.outputPublic ∧
    (defect q = .established → q.breach = .established → q.outputPublic = .negated →
      qualityPayment .blanket f q = .established) := by
  have hg : outputGround (row true false false) q = q.outputPublic := by
    change (FactStatus.established.and _).or (FactStatus.negated.and _) = _
    rw [FactStatus.established_and, FactStatus.negated_and, FactStatus.or_negated]
  refine ⟨hg, ?_⟩
  intro hd hb hp
  have h : qualityClaim (row true false false) q = .established := by
    rw [qualityClaim, hd, hb]
    rfl
  rw [(qualityPriority _ _ h).2.2, hg, hp]
  rfl

/-- R967 和 R983 都不能由同意直接推出第 1 项。
在认定所争内容未公开时，扩张读法仍须另查第 1 项。 -/
theorem quality967 (q : Quality) (hp : q.outputPublic = .negated)
    (h : qualityClaim (row true false true) q = .established) :
    qualityPayment .blanket (row true false true) q = q.itemOne.not ∧
    qualityPayment .integrated (row true false true) q = .established := by
  refine ⟨?_, (qualityPriority _ _ h).2.1⟩
  rw [(qualityPriority _ _ h).2.2, outputGround, hp, FactStatus.and_negated,
    FactStatus.negated_or]
  exact congrArg FactStatus.not (FactStatus.established_and _)

/-- R983 的重大影响使同意不可省略。仅把同意改为待核时，
质量致损证据不变。若归属本身也已公开，扩张抗辩的效果仍会改变。 -/
theorem quality983 (q : Quality) (hp : q.outputPublic = .established)
    (h : qualityClaim (row true true true) q = .established) :
    let f := row true true true
    let u := { f with consent := .undetermined }
    qualityPayment .blanket f q = .negated ∧
    qualityClaim u q = .established ∧ qualityPayment .blanket u q = .undetermined ∧
    qualityPayment .integrated u q = .established := by
  dsimp only
  have hu : qualityClaim { row true true true with consent := .undetermined } q =
      .established := h
  refine ⟨?_, hu, ?_, (qualityPriority _ _ hu).2.1⟩
  · rw [(qualityPriority _ _ h).2.2, outputGround, hp]
    rfl
  · rw [(qualityPriority _ _ hu).2.2, outputGround, hp]
    cases hi : q.itemOne <;> rfl

/-- 对任一原行，不补充质量事实时待核。另给一组遗漏更新的假设，
显示同一行确有可区分的解释结果。 -/
theorem qualityWitnesses (f : Facts) (h : opposed .aligned f) :
    let unknown : Quality := ⟨.undetermined, .undetermined, .undetermined,
      .undetermined, .undetermined⟩
    let omission : Quality := ⟨.negated, .established, .established,
      .established, .negated⟩
    qualityClaim f unknown = .undetermined ∧ qualityClaim f omission = .established ∧
    qualityPayment .useOnly f omission = .established ∧
    qualityPayment .integrated f omission = .established ∧
    qualityPayment .blanket f omission = .negated := by
  dsimp only
  simp only [qualityPayment, qualityShield, afterDefence, qualityClaim, outputGround, h.1, h.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem qualityDifference : Interpretation.DisagreeOn
    (fun q => qualityClaim (row true false false) q = .established)
    (fun q => qualityPayment .integrated (row true false false) q = .established)
    (fun q => qualityPayment .blanket (row true false false) q = .established) := by
  exact ⟨⟨.established, .negated, .established, .established, .negated⟩, rfl,
    Or.inl ⟨rfl, by decide⟩⟩

/-! ## 第 8 条的两种标准与第 69 条的无过错证明

只比较同一争议输出已出现不准确或不完整时的义务与证明。
以下措施是可反驳的解释试验，不是统一的法定清单。初次输出与
收到有根据的更正请求后的迟延是两项指摘，各用自己的损害和证据。 -/

open CnLaw.Generated.CivilCodeTort CnLawNational.S.Economic.S064 in
theorem carePaths :
    sec_1165.live "2" ∧ sec_1166.live "1" ∧ s_8.live "1" ∧
    s_46.live "2" ∧ s_69.live "1" := by decide

structure Checks where
  basic : FactStatus     -- 已按用途核对来源、身份及信息时点
  warning : FactStatus   -- 有同名、来源冲突等具体警讯
  limit : FactStatus     -- 当时可知且与本次错误相关的技术限制
  further : FactStatus   -- 已作足以应对该风险的补充核验
  contained : FactStatus -- 经评估无合理可行的进一步核验，且已适当限制输出
  deriving DecidableEq, Repr

/-- 普通核验之外，具体警讯或已知技术限制要求额外回应。
技术局限本身不能代替核验，也不能代替限制高风险输出。 -/
def initialCare (c : Checks) :=
  c.basic.and (((c.warning.or c.limit).not.or c.further).or (c.limit.and c.contained))

theorem initialCare_iff (c : Checks) :
    initialCare c = .established ↔ c.basic = .established ∧
      ((c.warning = .negated ∧ c.limit = .negated) ∨ c.further = .established ∨
        c.limit = .established ∧ c.contained = .established) := by
  simp only [initialCare, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff, or_assoc]

/-- 即使局限已核实，仍须基本核验及相应风险处置。 -/
theorem technicalLimit (c : Checks) (hl : c.limit = .established) :
    initialCare c = .established ↔ c.basic = .established ∧
      (c.further = .established ∨ c.contained = .established) := by
  simp [initialCare_iff, hl]

/-- 同一套基本核验在普通场景与出现警讯时效果不同。 -/
theorem checksByRisk (c : Checks) (hb : c.basic = .established)
    (hl : c.limit = .negated) (hf : c.further = .negated) :
    initialCare c = c.warning.not := by
  simp [initialCare, hb, hl, hf, FactStatus.or_negated,
    FactStatus.negated_and, FactStatus.established_and]

inductive Standard where
  | result | diligence
  deriving DecidableEq, Repr

/-- 固定质量瑕疵事实，重新评价首次输出的义务。两种标准均不改写举证结果。 -/
def assessedBreach (s : Standard) (q : Quality) (c : Checks) : FactStatus :=
  match s with
  | .result => defect q
  | .diligence => (defect q).and (initialCare c).not

def assessedClaim (s : Standard) (f : Facts) (q : Quality) (c : Checks) :=
  qualityClaim f { q with breach := assessedBreach s q c }

/-- 结果标准仍须全部赔偿要件。注意标准的这条路径还要求已否定尽责。
尽责未定不能当作已认定失职。 -/
theorem assessedClaim_iff (f : Facts) (q : Quality) (c : Checks) :
    (assessedClaim .result f q c = .established ↔
      defect q = .established ∧ damages f = .established) ∧
    (assessedClaim .diligence f q c = .established ↔
      assessedClaim .result f q c = .established ∧ initialCare c = .negated) := by
  have hd (b) : defect { q with breach := b } = defect q := rfl
  simp only [assessedClaim, qualityClaim, hd, assessedBreach,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

/-- 第 46 条第 2 款对照。限已收到有根据的请求且存在可纠正的缺陷，
只审查核实、及时更正或补充这项指摘。 -/
structure Response where
  verified : FactStatus
  correctedInTime : FactStatus
  deriving DecidableEq, Repr

def responseCare (r : Response) := r.verified.and r.correctedInTime

/-- 主张已尽责与证成已尽责分开。record 概括对应期间的可采证据
能否覆盖实际采取的措施及本项其余争点。这里只给一条证明无过错的充分路径。 -/
def support (care record : FactStatus) := care.and record

/-- 若法院采纳该充分性假设，哪些原举证认定可以保留？
不能满足这条路径不推出举证失败。 -/
def fitsProof (care record : FactStatus) (f : Facts) : Prop :=
  support care record = .established → f.noFaultShown = .established

theorem proofEffect (care record : FactStatus) (f : Facts) (h : damages f = .established) :
    fitsProof care record f ↔ support care record ≠ .established := by
  have hn := ((damages_iff f).mp h).2.2.2
  simp [fitsProof, hn]

/-- 采纳充分证明后，侵害、损害、因果即使都成立，上游模型也只给未定。
结果义务仍可能违反。注意义务路径则因尽责而被否定。 -/
theorem acceptedChecks (f : Facts) (q : Quality) (c : Checks) (record : FactStatus)
    (hd : defect q = .established) (hi : f.infringement = .established)
    (hx : f.damage = .established) (hc : f.causation = .established)
    (hs : support (initialCare c) record = .established)
    (ha : fitsProof (initialCare c) record f) :
    f.noFaultShown = .established ∧ assessedBreach .result q c = .established ∧
    assessedClaim .result f q c = .undetermined ∧
    assessedBreach .diligence q c = .negated ∧
    assessedClaim .diligence f q c = .negated := by
  have hcare := ((FactStatus.and_eq_established_iff _ _).mp hs).1
  have hn := ha hs
  have h69 := proofBoundary f hi hx hc (by simp [hn])
  have hq (b) : defect { q with breach := b } = defect q := rfl
  simp only [assessedClaim, qualityClaim, hq, assessedBreach, hd, h69, hcare, hn]
  exact ⟨trivial, trivial, rfl, rfl, rfl⟩

/-- 只改事后处置，不能改变首次输出时的尽责证明。另行只争迟延时仍要核实。
before 和 later 的举证及损害认定必须分别取得。 -/
def byStage (c : Checks) (r : Response) (before later : FactStatus) :=
  (support (initialCare c) before, support (responseCare r) later)

theorem timelyCorrection (c : Checks) (r r' : Response) (a b : FactStatus) :
    (byStage c r a b).1 = (byStage c r' a b).1 ∧
    ((byStage c r a b).2 = .established ↔
      r.verified = .established ∧ r.correctedInTime = .established ∧ b = .established) := by
  simp only [byStage, support, responseCare, FactStatus.and_eq_established_iff,
    and_assoc, true_and]

/-- 已证明及时核实和更正，若仅争收到请求后的迟延，采纳该路径即
排除相应的第 69 条触发，不处理其他期间、其他义务或赔偿数额。 -/
theorem responseEffect (r : Response) (record : FactStatus) (later : Facts)
    (h : support (responseCare r) record = .established)
    (ha : fitsProof (responseCare r) record later) :
    ¬ damages later = .established := by
  intro hd
  exact ((proofEffect _ _ _ hd).mp ha) h

/-- 三个原行都可出现“采取措施但证据待核”。保留原举证失败认定，
对同一质量瑕疵，结果标准与行为标准可分歧。 -/
theorem careWitness (f : Facts) (h : opposed .aligned f) :
    let q : Quality := ⟨.established, .negated, .undetermined, .negated, .negated⟩
    let c : Checks := ⟨.established, .established, .negated, .established, .negated⟩
    fitsProof (initialCare c) .undetermined f ∧
    ¬ fitsProof (initialCare c) .established f ∧
    assessedClaim .result f q c = .established ∧
    assessedClaim .diligence f q c = .negated := by
  dsimp only
  rw [proofEffect _ _ _ h.2, proofEffect _ _ _ h.2]
  simp only [assessedClaim, qualityClaim, h.2]
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- 局限、基本核验、事后及时更正可以同时存在。若有未处置的具体
风险，采纳本试验的证明规则仍允许首次输出触发赔偿。
同一组事实能支持就后续迟延证明无过错。 -/
theorem unresolvedRisk (f : Facts) (h : damages f = .established) :
    let c : Checks := ⟨.established, .established, .established, .negated, .negated⟩
    let r : Response := ⟨.established, .established⟩
    byStage c r .established .established = (.negated, .established) ∧
    fitsProof (initialCare c) .established f ∧
    ¬ fitsProof (responseCare r) .established f := by
  dsimp only
  rw [proofEffect _ _ _ h, proofEffect _ _ _ h]
  decide

/-- 当尽责事实成立但无过错证明失败时，两种义务标准在首次输出处分歧。 -/
theorem standardDifference (q : Quality) (c : Checks)
    (hd : defect q = .established) (hc : initialCare c = .established) :
    Interpretation.DisagreeOn (fun f => opposed .aligned f)
      (fun f => assessedClaim .result f q c = .established)
      (fun f => assessedClaim .diligence f q c = .established) := by
  have h := (roleTest_iff _).mp test903.1
  refine ⟨_, h, Or.inl ⟨(assessedClaim_iff _ _ _).1.mpr ⟨hd, h.2⟩, ?_⟩⟩
  intro a
  have hn := ((assessedClaim_iff _ _ _).2.mp a).2
  rw [hc] at hn
  contradiction

/-- 未证成这条充分路径时，原举证结论无论成功、失败或待核都相容。
只要证成且采纳，则仅成功相容。这里不替法院认定证据。 -/
theorem proofOptions (care record : FactStatus) (f : Facts) :
    fitsProof care record { f with noFaultShown := .established } ∧
    ((∀ outcome, fitsProof care record { f with noFaultShown := outcome }) ↔
      support care record ≠ .established) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro h hs
    have he : FactStatus.negated = .established := h .negated hs
    contradiction
  · exact fun hn _ hs => (hn hs).elim

/-- 记录没有交代尽责事实，与法院已认定未尽责不同。
即使保留第 69 条的原认定，注意标准下也须区分这两种输入。 -/
theorem careUnknown (q : Quality) (c : Checks) (f : Facts)
    (hd : defect q = .established) (hf : damages f = .established)
    (hc : initialCare c = .undetermined) :
    assessedClaim .result f q c = .established ∧
    assessedClaim .diligence f q c = .undetermined := by
  have hq (b) : defect { q with breach := b } = defect q := rfl
  simp only [assessedClaim, qualityClaim, hq, assessedBreach, hd, hf, hc]
  exact ⟨rfl, rfl⟩

/-! ## 谁承担核验事实真伪不明的后果？

仅限同一错联。已确定处理主体，除本次核验外无其他过错争点。
错联、侵害、损害、因果各自取证。两种解释都让处理者证明无过错。
仅在第二种解释下，另要求个人证明同一核验遗漏作为客观质量违反。
本节检验这种额外要求的效果，不从算法控制推定任何一项成立。 -/

inductive Allocation where
  | faultOnly | separate
  deriving DecidableEq, Repr

/-- 法院查明已尽责、查明遗漏、审理终结仍真伪不明、公开材料未载。 -/
inductive CareFinding where
  | diligent | omitted | unresolved | unreported
  deriving DecidableEq, Repr

def lackOfFault : CareFinding → FactStatus
  | .diligent => .established
  | .omitted | .unresolved => .negated
  | .unreported => .undetermined

/-- 否定表示未完成证明，不能据此反推实体上已尽责。 -/
def provenOmission : CareFinding → FactStatus
  | .omitted => .established
  | .diligent | .unresolved => .negated
  | .unreported => .undetermined

/-- 依本次审理结论重算原行的举证结果。err 表示已证明该输出错漏。
只检查本项给付能否触发，不把未尽核验直接填入侵害或质量违反。 -/
def proofTrigger (a : Allocation) (f : Facts) (err : FactStatus) (d : CareFinding) :=
  let base := err.and (damages { f with noFaultShown := lackOfFault d })
  match a with
  | .faultOnly => base
  | .separate => base.and (provenOmission d)

def personalProof (f : Facts) (err : FactStatus) : Prop :=
  err = .established ∧ f.infringement = .established ∧
  f.damage = .established ∧ f.causation = .established

theorem proofTrigger_iff (f : Facts) (err : FactStatus) (d : CareFinding) :
    (proofTrigger .faultOnly f err d = .established ↔
      personalProof f err ∧ (d = .omitted ∨ d = .unresolved)) ∧
    (proofTrigger .separate f err d = .established ↔
      personalProof f err ∧ d = .omitted) := by
  cases d <;> simp [proofTrigger, personalProof, damages_iff, lackOfFault,
    provenOmission, FactStatus.and_eq_established_iff]

/-- 只有审结后核验仍不明且其他要件均获证明，额外要求才会改变触发。 -/
theorem burdenPivot (f : Facts) (err : FactStatus) (d : CareFinding) :
    (proofTrigger .faultOnly f err d = .established ∧
      proofTrigger .separate f err d ≠ .established) ↔
      personalProof f err ∧ d = .unresolved := by
  rw [(proofTrigger_iff f err d).1, ne_eq, (proofTrigger_iff f err d).2]
  grind

theorem unreportedCare (f : Facts) (err : FactStatus) (hp : personalProof f err) :
    proofTrigger .faultOnly f err .unreported = .undetermined ∧
    proofTrigger .separate f err .unreported = .undetermined ∧
    proofTrigger .faultOnly f err .diligent = .undetermined := by
  obtain ⟨he, hi, hd, hc⟩ := hp
  simp only [proofTrigger, he, damages, hi, hd, hc]
  exact ⟨rfl, rfl, rfl⟩

/-- 衔接前一节的实体标准。若已查明遗漏或已尽责，分别用先前的
注意标准计算。这里只比较给付触发，未认定遗漏不等于查明已尽责。 -/
theorem settledCare (q : Quality) (c : Checks) (f : Facts) (a : Allocation) :
    (initialCare c = .negated →
      (proofTrigger a f (defect q) .omitted = .established ↔
        assessedClaim .diligence { f with noFaultShown := .negated } q c = .established)) ∧
    (initialCare c = .established →
      proofTrigger a f (defect q) .diligent ≠ .established ∧
      assessedClaim .diligence { f with noFaultShown := .established } q c ≠ .established) := by
  cases a <;> constructor <;> intro h <;>
    simp [(proofTrigger_iff _ _ _).1, (proofTrigger_iff _ _ _).2, personalProof,
      (assessedClaim_iff _ _ _).1, (assessedClaim_iff _ _ _).2, damages_iff, h]

/-- 同一份电子记录。控制包括一人独占全部相关记录的特例。
refused 不含单纯未出示。采纳不利内容与该内容足以证明目标分开。 -/
structure RecordEvidence where
  control : FactStatus
  refused : FactStatus
  justified : FactStatus
  claimed : FactStatus
  adopted : FactStatus
  sufficient : FactStatus
  deriving DecidableEq, Repr

inductive Issue where
  | wrongLink | missedCheck
  deriving DecidableEq, Repr

def individualBears : Allocation → Issue → FactStatus
  | .faultOnly, .missedCheck => .negated
  | _, _ => .established

open CnLaw.Semantics.CivilProcedure

/-- 只问个人依证据规定第 95 条主张特定不利内容的权限。
第 48 条特定程序和其他调查途径另审。 -/
def mayInfer (a : Allocation) (i : Issue) (e : RecordEvidence) :=
  GeneralEvidenceRefusal.generalInference.expected
    ⟨e.control, e.refused, e.justified, individualBears a i, e.claimed⟩

def fromRecord (a : Allocation) (i : Issue) (e : RecordEvidence) :=
  ((mayInfer a i e).and e.adopted).and e.sufficient

theorem recordProof_iff (a : Allocation) (i : Issue) (e : RecordEvidence) :
    fromRecord a i e = .established ↔
      e.control = .established ∧ e.refused = .established ∧ e.justified = .negated ∧
      individualBears a i = .established ∧ e.claimed = .established ∧
      e.adopted = .established ∧ e.sufficient = .established := by
  simp only [fromRecord, mayInfer, GeneralEvidenceRefusal.generalInference,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

/-- 同样的拒交，对个人所负的错联事实及处理者所负的无过错，权限不同。 -/
theorem issueBoundary (e : RecordEvidence) :
    mayInfer .faultOnly .wrongLink e = mayInfer .separate .wrongLink e ∧
    mayInfer .separate .missedCheck e = mayInfer .separate .wrongLink e ∧
    mayInfer .faultOnly .missedCheck e = .negated := by
  refine ⟨rfl, rfl, ?_⟩
  simp [mayInfer, GeneralEvidenceRefusal.generalInference, individualBears,
    FactStatus.and_negated, FactStatus.negated_and]

theorem controlAlone (a : Allocation) (i : Issue) (e : RecordEvidence)
    (h : e.control = .established) :
    mayInfer a i { e with refused := .negated } = .negated ∧
    mayInfer a i { e with justified := .established } = .negated ∧
    fromRecord a i { e with adopted := .negated } = .negated ∧
    fromRecord a i { e with sufficient := .negated } = .negated := by
  simp [fromRecord, mayInfer, GeneralEvidenceRefusal.generalInference, h,
    FactStatus.and_negated, FactStatus.negated_and, FactStatus.not]

/-- 仅靠日志证明错联。内容获采纳且证明力足够也不代替侵害、损害或因果。 -/
theorem linkFromRecord (e : RecordEvidence) (f : Facts) (d : CareFinding) :
    proofTrigger .faultOnly f (fromRecord .faultOnly .wrongLink e) d = .established ↔
      (mayInfer .faultOnly .wrongLink e = .established ∧
        e.adopted = .established ∧ e.sufficient = .established) ∧
      f.infringement = .established ∧ f.damage = .established ∧
      f.causation = .established ∧ (d = .omitted ∨ d = .unresolved) := by
  rw [(proofTrigger_iff _ _ _).1]
  simp only [personalProof, fromRecord, FactStatus.and_eq_established_iff, and_assoc]

/-- 在另需证明遗漏的读法下，假设原无其他核验资料，只有这一条证明路径。
若据此查明遗漏，重估核验争点。路径被否定时假设审结仍不明。资料待核不作此推断。 -/
def checkAfterReview (e : RecordEvidence) : CareFinding :=
  match fromRecord .separate .missedCheck e with
  | .established => .omitted
  | .negated => .unresolved
  | .undetermined => .unreported

theorem pendingReview (e : RecordEvidence) (f : Facts) (err : FactStatus)
    (hp : personalProof f err) (hu : fromRecord .separate .missedCheck e = .undetermined) :
    checkAfterReview e = .unreported ∧
    proofTrigger .separate f err (checkAfterReview e) = .undetermined := by
  have he : checkAfterReview e = .unreported := by simp [checkAfterReview, hu]
  rw [he]
  exact ⟨rfl, (unreportedCare _ _ hp).2.1⟩

theorem omissionFromRecord (e : RecordEvidence) (f : Facts) (err : FactStatus) :
    proofTrigger .separate f err (checkAfterReview e) = .established ↔
      personalProof f err ∧ fromRecord .separate .missedCheck e = .established := by
  rw [(proofTrigger_iff _ _ _).2]
  cases h : fromRecord .separate .missedCheck e <;> simp [checkAfterReview, h]

/-- 有特定提交要求时，第 48 条第 1 款的内容、第 2 款的事实分别检验。
同一记录已控制、持有，无正当理由拒交，但无妨碍目的或毁灭等行为。 -/
theorem distinctInferences :
    let e : RecordEvidence := ⟨.established, .established, .negated,
      .established, .negated, .established⟩
    let d : DocumentProduction.Conduct := ⟨e.control, e.refused, e.justified, e.claimed,
      .established, .negated, .negated, .negated, .established⟩
    mayInfer .faultOnly .wrongLink e = .established ∧
    fromRecord .faultOnly .wrongLink e = .negated ∧
    DocumentProduction.inference.expected d = (.established, .negated) := by decide

/-- 每个原行均重审举证，额外补入错联已证明。独占记录时对照三种行为。
同一不利内容假设足以证明未核验；不由此推及其他争点。 -/
def recordTest (f : Facts) : Prop :=
  let e : RecordEvidence := ⟨.established, .established, .negated,
    .established, .established, .established⟩
  proofTrigger .faultOnly f .established .unresolved = .established ∧
  proofTrigger .separate f .established (checkAfterReview { e with refused := .negated }) = .negated ∧
  proofTrigger .separate f .established (checkAfterReview { e with adopted := .negated }) = .negated ∧
  proofTrigger .separate f .established (checkAfterReview e) = .established ∧
  proofTrigger .faultOnly { f with causation := .undetermined }
    .established .unresolved = .undetermined

theorem threeRecordTests :
    recordTest (row true false false) ∧ recordTest (row true false true) ∧
    recordTest (row true true true) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem allocationDifference : Interpretation.DisagreeOn
    (fun f => opposed .aligned f)
    (fun f => proofTrigger .faultOnly f .established .unresolved = .established)
    (fun f => proofTrigger .separate f .established .unresolved = .established) := by
  exact ⟨_, (roleTest_iff _).mp test903.1, Or.inl ⟨threeRecordTests.1.1, by decide⟩⟩

/-! ## 一份核验日志从未形成、保存中断或被拒交

限同一次处理、同一份可特定的电子数据。分开核对处理情况记录的缺项、
拒交时的控制、妨碍行为时的控制与持有。资料未载不代替法院认定。 -/

open CnLaw.Semantics.PersonalInformation

/-- made none 表示确认曾生成，保存经过不明。unknown 连是否生成也未查清。 -/
inductive LogLife where
  | never
  | made (history : ImpactAssessment.History)
  | unknown
  deriving DecidableEq, Repr

def formed : LogLife → FactStatus
  | .never => .negated
  | .made _ => .established
  | .unknown => .undetermined

/-- essential 表示这部分内容是本次处理必需的记录且无等效载体。
只定位该缺项。未形成时不另计已生成后保存中断。 -/
def logGaps (a : ImpactAssessment.Activity) (essential : FactStatus) (l : LogLife) :=
  let duty := (ImpactAssessment.required.expected a).and essential
  let interrupted := match l with
    | .never => FactStatus.negated
    | .made h => (ImpactAssessment.kept.expected h).not
    | .unknown => .undetermined
  (duty.and (formed l).not, duty.and interrupted)

theorem creationGap (a : ImpactAssessment.Activity) (s : FactStatus) (l : LogLife) :
    ((logGaps a s l).1 = .established ↔
      ImpactAssessment.required.expected a = .established ∧ s = .established ∧ l = .never) ∧
    ((logGaps a s l).1 = .negated ↔
      ImpactAssessment.required.expected a = .negated ∨ s = .negated ∨
        ∃ h, l = .made h) := by
  cases l <;> simp [logGaps, formed, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not]

theorem storageGap (a : ImpactAssessment.Activity) (s : FactStatus) (l : LogLife) :
    ((logGaps a s l).2 = .established ↔
      ImpactAssessment.required.expected a = .established ∧ s = .established ∧
      ∃ y, y < 3 ∧ l = .made (some (y, false))) ∧
    ((logGaps a s l).2 = .negated ↔
      ImpactAssessment.required.expected a = .negated ∨ s = .negated ∨ l = .never ∨
      ∃ y b, 3 ≤ y ∧ l = .made (some (y, b))) := by
  have aux (y : Nat) (b : Bool) := ImpactAssessment.anniversary y b
  rcases l with _ | (_ | ⟨y,b⟩) | _ <;>
    simp [logGaps, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
      (aux _ _).1, (aux _ _).2.1, (ImpactAssessment.retention_term).2.2, and_assoc, or_assoc]
  cases b <;> simp

/-- 固定已委托处理，其他事由不作为触发前提。 -/
def outsourced : ImpactAssessment.Activity :=
  ⟨.negated, .negated, .established, .negated, .negated, .negated, .undetermined⟩

theorem ongoingLog (y : Nat) (h : y < 3) :
    logGaps outsourced .established (.made (some (y, true))) = (.negated, .undetermined) ∧
    logGaps outsourced .established (.made none) = (.negated, .undetermined) ∧
    logGaps outsourced .established .unknown = (.undetermined, .undetermined) := by
  have hu := (ImpactAssessment.anniversary y true).2.2.mpr ⟨h, rfl⟩
  simp only [logGaps, hu]
  exact ⟨rfl,rfl,rfl⟩

/-- 第 95 条。只查具体拒交当时，不以后来还能否找到文件回填。 -/
def refusalPower (l : LogLife) (a : Allocation) (i : Issue) (e : RecordEvidence) :=
  (formed l).and (mayInfer a i e)

/-- 第 48 条第 2 款。限书证规则适用的情形。d 取妨碍行为发生时的事实，
与拒交时点分开。这里只用第二分量，不借用第 1 款的拒交条件。 -/
def destructionPower (l : LogLife) (d : DocumentProduction.Conduct) :=
  (formed l).and (DocumentProduction.inference.expected d).2

theorem refusalConditions (l : LogLife) (a : Allocation) (i : Issue) (e : RecordEvidence) :
    (refusalPower l a i e = .established ↔
      formed l = .established ∧ e.control = .established ∧ e.refused = .established ∧
      e.justified = .negated ∧ individualBears a i = .established ∧ e.claimed = .established) ∧
    (refusalPower l a i e = .negated ↔
      formed l = .negated ∨ e.control = .negated ∨ e.refused = .negated ∨
      e.justified = .established ∨ individualBears a i = .negated ∨ e.claimed = .negated) := by
  simp only [refusalPower, mayInfer, GeneralEvidenceRefusal.generalInference,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_self]

theorem destructionConditions (l : LogLife) (d : DocumentProduction.Conduct) :
    (destructionPower l d = .established ↔
      formed l = .established ∧ d.controls = .established ∧ d.holds = .established ∧
      d.obstructionPurpose = .established ∧
      (d.destroyed = .established ∨ d.otherActMakingUnusable = .established) ∧
      d.factClaim = .established) ∧
    (destructionPower l d = .negated ↔
      formed l = .negated ∨ d.controls = .negated ∨ d.holds = .negated ∨
      d.obstructionPurpose = .negated ∨
      (d.destroyed = .negated ∧ d.otherActMakingUnusable = .negated) ∨
      d.factClaim = .negated) := by
  simp only [destructionPower, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (DocumentProduction.inference_iff d).2.2.1, (DocumentProduction.inference_iff d).2.2.2, and_self]

/-- 未生成与未找到有别。即便负有记录义务，也不能拒交或毁掉从未存在的该份日志。 -/
theorem noLog (e : RecordEvidence) (d : DocumentProduction.Conduct) (a : Allocation) (i : Issue) :
    logGaps outsourced .established .never = (.established, .negated) ∧
    refusalPower .never a i e = .negated ∧ destructionPower .never d = .negated ∧
    refusalPower .unknown a i e ≠ .established ∧ destructionPower .unknown d ≠ .established := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [(refusalConditions _ _ _ _).1, (destructionConditions _ _).1, formed]

/-- 意外灭失在先，提出要求时已无控制。这里已查明无妨碍目的。 -/
theorem accidentalLoss (e : RecordEvidence) (d : DocumentProduction.Conduct)
    (y : Nat) (h : y < 3) (hc : e.control = .negated) (hp : d.obstructionPurpose = .negated) :
    let l := LogLife.made (some (y, false))
    (logGaps outsourced .established l).2 = .established ∧
    refusalPower l .faultOnly .wrongLink e = .negated ∧ destructionPower l d = .negated := by
  exact ⟨(storageGap _ _ _).1.mpr ⟨rfl,rfl,y,h,rfl⟩,
    (refusalConditions _ _ _ _).2.mpr (by simp [hc]),
    (destructionConditions _ _).2.mpr (by simp [hp])⟩

/-- 仅检验第 95 条内容路径和第 48 条第 2 款事实路径，目标均为具体错联。
前者仍需内容足以证明错联，后者另问法院是否已认定这一事实。 -/
def logLink (l : LogLife) (e : RecordEvidence) (d : DocumentProduction.Conduct)
    (factAdopted : FactStatus) :=
  (((refusalPower l .faultOnly .wrongLink e).and e.adopted).and e.sufficient).or
    ((destructionPower l d).and factAdopted)

theorem logLinkBoundary (l : LogLife) (e : RecordEvidence) (d : DocumentProduction.Conduct)
    (v : FactStatus) :
    (logLink l e d v = .established ↔
      (refusalPower l .faultOnly .wrongLink e = .established ∧
        e.adopted = .established ∧ e.sufficient = .established) ∨
      (destructionPower l d = .established ∧ v = .established)) ∧
    (logLink l e d v = .negated ↔
      (refusalPower l .faultOnly .wrongLink e = .negated ∨
        e.adopted = .negated ∨ e.sufficient = .negated) ∧
      (destructionPower l d = .negated ∨ v = .negated)) := by
  simp only [logLink, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc, or_assoc, and_self]

/-- 假设各证明路径均单独评价，任一路足以认定同一错联。允许其他证据，
无过错抗辩仍按全案审理结果输入。 -/
def logClaim (f : Facts) (other : FactStatus) (care : CareFinding)
    (l : LogLife) (e : RecordEvidence) (d : DocumentProduction.Conduct) (v : FactStatus) :=
  proofTrigger .faultOnly f (other.or (logLink l e d v)) care

theorem logClaim_iff (f : Facts) (other : FactStatus) (care : CareFinding)
    (l : LogLife) (e : RecordEvidence) (d : DocumentProduction.Conduct) (v : FactStatus) :
    logClaim f other care l e d v = .established ↔
      (other = .established ∨ logLink l e d v = .established) ∧
      f.infringement = .established ∧ f.damage = .established ∧ f.causation = .established ∧
      (care = .omitted ∨ care = .unresolved) := by
  simp only [logClaim, (proofTrigger_iff _ _ _).1, personalProof, FactStatus.or_eq_established_iff,
    and_assoc]

theorem logClaimNegative (f : Facts) (other : FactStatus) (care : CareFinding)
    (l : LogLife) (e : RecordEvidence) (d : DocumentProduction.Conduct) (v : FactStatus) :
    logClaim f other care l e d v = .negated ↔
      (other = .negated ∧ logLink l e d v = .negated) ∨
      f.infringement = .negated ∨ f.damage = .negated ∨ f.causation = .negated := by
  simp only [logClaim, proofTrigger, damages, article69Paragraph1_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem noLogClaim (f : Facts) (other : FactStatus) (care : CareFinding)
    (e : RecordEvidence) (d : DocumentProduction.Conduct) (v : FactStatus) :
    logClaim f other care .never e d v = proofTrigger .faultOnly f other care := by
  simp [logClaim, logLink, refusalPower, destructionPower, formed, FactStatus.negated_and,
    FactStatus.or_negated]

/-- 保存过早中断且没有妨碍。其他证据已证明错联等事实。
能否通过替代证据证明尽责，仍会改变这一次错联的赔偿触发。 -/
theorem lossAndFault (f : Facts) (hp : personalProof f .established)
    (e : RecordEvidence) (d : DocumentProduction.Conduct) (y : Nat) (h : y < 3)
    (hc : e.control = .negated) (hn : d.obstructionPurpose = .negated) :
    let l := LogLife.made (some (y, false))
    (logGaps outsourced .established l).2 = .established ∧
    logLink l e d .negated = .negated ∧
    logClaim f .established .unresolved l e d .negated = .established ∧
    logClaim f .established .diligent l e d .negated ≠ .established := by
  obtain ⟨gap, noRefusal, _⟩ := accidentalLoss e d y h hc hn
  refine ⟨gap, (logLinkBoundary _ _ _ _).2.mpr ⟨Or.inl noRefusal, Or.inr rfl⟩, ?_, ?_⟩
  · exact (logClaim_iff _ _ _ _ _ _ _).mpr ⟨Or.inl rfl, hp.2.1, hp.2.2.1, hp.2.2.2, Or.inr rfl⟩
  · simp [logClaim_iff]

/-- 先拒交后销毁可以并存，满三周年或该日志非必需也不豁免。 -/
theorem twoDates (y : Nat) (h : 3 ≤ y) :
    let l := LogLife.made (some (y, false))
    let e : RecordEvidence := ⟨.established,.established,.negated,.established,.negated,.negated⟩
    let d : DocumentProduction.Conduct := ⟨.established,.negated,.negated,.negated,
      .established,.established,.established,.negated,.established⟩
    logGaps outsourced .established l = (.negated, .negated) ∧
    logGaps outsourced .negated l = (.negated, .negated) ∧
    refusalPower l .faultOnly .wrongLink e = .established ∧
    destructionPower l d = .established ∧ logLink l e d .negated = .negated ∧
    logLink l { e with control := .negated } d .established = .established := by
  have hk := (ImpactAssessment.anniversary y false).1.mpr h
  simp only [logGaps, hk]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 同一错联分别由其他证据、恶意毁损后的事实认定、拒交后的内容认定证明。 -/
def logTest (f : Facts) : Prop :=
  let e : RecordEvidence := ⟨.established,.established,.negated,.established,.established,.established⟩
  let d : DocumentProduction.Conduct := ⟨.established,.negated,.negated,.negated,
    .established,.established,.negated,.established,.established⟩
  let lost := LogLife.made (some (1, false))
  let saved := LogLife.made (some (3, true))
  let absent := { e with control := .negated, refused := .negated, adopted := .negated }
  let benign := { d with obstructionPurpose := .negated, otherActMakingUnusable := .negated }
  let noneHeld := { benign with controls := .negated, holds := .negated }
  logClaim f .established .unresolved .never absent noneHeld .negated = .established ∧
  logClaim f .negated .unresolved .never absent noneHeld .negated = .negated ∧
  logClaim f .negated .unresolved lost absent benign .negated = .negated ∧
  logClaim f .negated .unresolved lost absent d .established = .established ∧
  logClaim f .negated .unresolved saved e benign .negated = .established ∧
  logClaim f .negated .diligent saved e benign .negated ≠ .established ∧
  logClaim { f with damage := .negated } .negated .unresolved saved e benign .negated = .negated

theorem threeLogTests :
    logTest (row true false false) ∧ logTest (row true false true) ∧
    logTest (row true true true) := by
  constructor
  · exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl⟩
  constructor <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl⟩

/-! ## 日志由受托人保存，何时可认定委托方控制？

固定委托方是当事人，也是本次处理的个人信息处理者。仅问拒交时的特定日志。
对合同权利是否足够作两种假设。法定监督、协助与保存义务另审。
未查清的调取途径保留未定。权限、拒交、正当理由、采纳和证明力分开。 -/

inductive ControlReading where
  | effective | entitlement
  deriving DecidableEq, Repr

structure Access where
  survives : FactStatus  -- 当时仍有该记录，含可恢复的备份
  demand : FactStatus    -- 对该记录有已到期、可行使的合同调取权
  workable : FactStatus  -- 依约要求能在有关期间实际取得
  inspect : FactStatus   -- 可访问这条记录，非笼统的系统登录
  present : FactStatus   -- 经该访问可使法院核验，含在线展示
  recover : FactStatus   -- 能实际还原该条记录
  obtain : FactStatus    -- 委托方能安排恢复并取得可出示的结果
  other : FactStatus     -- 其他足以支配该记录的途径，未排查则待核
  deriving DecidableEq, Repr

/-- 三种途径都按通常可运用的手段评价，不假设应当越权。已取得的副本另查。
不要求独占、下载原件或自行操作服务器。 -/
def nonContract (p : Access) :=
  (p.inspect.and p.present).or ((p.recover.and p.obtain).or p.other)

def controlAt (r : ControlReading) (l : LogLife) (p : Access) :=
  let byContract := match r with
    | .effective => p.demand.and p.workable
    | .entitlement => p.demand
  ((formed l).and p.survives).and (byContract.or (nonContract p))

theorem otherRoutes (p : Access) :
    (nonContract p = .established ↔
      (p.inspect = .established ∧ p.present = .established) ∨
      (p.recover = .established ∧ p.obtain = .established) ∨ p.other = .established) ∧
    (nonContract p = .negated ↔
      (p.inspect = .negated ∨ p.present = .negated) ∧
      (p.recover = .negated ∨ p.obtain = .negated) ∧ p.other = .negated) := by
  simp [nonContract, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem controlBounds (r : ControlReading) (l : LogLife) (p : Access) :
    (controlAt r l p = .established ↔
      formed l = .established ∧ p.survives = .established ∧
      ((p.demand = .established ∧ (r = .entitlement ∨ p.workable = .established)) ∨
        nonContract p = .established)) ∧
    (controlAt r l p = .negated ↔
      formed l = .negated ∨ p.survives = .negated ∨
      ((p.demand = .negated ∨ (r = .effective ∧ p.workable = .negated)) ∧
        nonContract p = .negated)) := by
  cases r <;> simp [controlAt, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- “未能肯定”包括待核。合同可执行性不明与已证不能调取分开。 -/
theorem contractPivot (l : LogLife) (p : Access) :
    (controlAt .entitlement l p = .established ∧
      controlAt .effective l p ≠ .established) ↔
    formed l = .established ∧ p.survives = .established ∧ p.demand = .established ∧
      p.workable ≠ .established ∧ nonContract p ≠ .established := by
  simp only [(controlBounds _ _ _).1, ne_eq]
  grind

theorem effectiveImpliesRightReading (l : LogLife) (p : Access)
    (h : controlAt .effective l p = .established) :
    controlAt .entitlement l p = .established := by
  simp only [(controlBounds _ _ _).1] at *
  grind

/-- 任一条已证实的访问或恢复途径足够，其余途径待核不影响这一项。 -/
theorem usableAccess (r : ControlReading) (h : ImpactAssessment.History) (p : Access)
    (hs : p.survives = .established)
    (ht : (p.inspect = .established ∧ p.present = .established) ∨
      (p.recover = .established ∧ p.obtain = .established)) :
    controlAt r (.made h) p = .established := by
  apply (controlBounds _ _ _).1.mpr
  refine ⟨rfl, hs, Or.inr ((otherRoutes p).1.mpr ?_)⟩
  exact ht.imp_right Or.inl

/-- 已查明存在一份第三方存档，其他途径均排除。 -/
def storedOnly : Access :=
  ⟨.established,.negated,.negated,.negated,.negated,.negated,.negated,.negated⟩

theorem separateAccessTests (h : ImpactAssessment.History) :
    let c := controlAt .effective (.made h)
    let p := { storedOnly with demand := .established }
    let t := { storedOnly with inspect := .established }
    let b := { storedOnly with recover := .established }
    c p = .negated ∧ c { p with workable := .undetermined } = .undetermined ∧
    c { p with workable := .established } = .established ∧
    c t = .negated ∧ c { t with present := .established } = .established ∧
    c b = .negated ∧ c { b with obtain := .established } = .established ∧
    c { storedOnly with other := .undetermined } = .undetermined := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open CnLaw.Semantics.HandlingChain

/-- 委托合规审查与控制均能通过的精确边界。即使有协助义务，也要另找调取途径。
限委托事实已核、保存期已届满的上游检查。 -/
theorem entrustedControl (m : Mandate) (a : Assessment) (p : Access) (l : LogLife) :
    (examine (.entrust m) a = .met ∧ controlAt .effective l p = .established) ↔
      mandateOK m = true ∧ assessed a = true ∧ formed l = .established ∧
      p.survives = .established ∧
      ((p.demand = .established ∧ p.workable = .established) ∨
        nonContract p = .established) := by
  simp [entrusted_iff, (controlBounds _ _ _).1, and_assoc]

/-- 已查清的委托关系、已届满的三年窗口。返还或删除受托副本后，
委托方可以另存合规记录。该份受托副本的控制另看请求时点。 -/
theorem mandateAndAccess (r : ControlReading) (p : Access) (h : ImpactAssessment.History) :
    let m : Mandate := ⟨true,true,true,true,true,false,false,.terminated,false,true,false⟩
    let a : Assessment := ⟨true,true,true,true,true,3,3⟩
    examine (.entrust m) a = .met ∧
    controlAt r (.made h) { p with survives := .negated } = .negated ∧
    examine (.entrust { m with retained := true, deleted := false }) a = .gap ∧
    examine (.entrust { m with supervised := false }) a = .gap ∧
    examine (.entrust { m with assisted := false }) a = .gap ∧
    examine (.entrust m) { a with recordYears := 2 } = .gap ∧
    controlAt r (.made h) { storedOnly with inspect := .established, present := .established } = .established := by
  refine ⟨rfl, (controlBounds _ _ _).2.mpr (Or.inr (Or.inl rfl)), rfl,rfl,rfl,rfl, ?_⟩
  exact usableAccess _ _ _ rfl (Or.inl ⟨rfl,rfl⟩)

structure Response95 where
  refused : FactStatus   -- 当事人本人的行为，不自动归入受托人的拒绝
  justified : FactStatus
  claimed : FactStatus
  adopted : FactStatus
  sufficient : FactStatus
  deriving DecidableEq, Repr

def asEvidence (r : ControlReading) (l : LogLife) (p : Access) (e : Response95) : RecordEvidence :=
  ⟨controlAt r l p, e.refused, e.justified, e.claimed, e.adopted, e.sufficient⟩

/-- 仅比较第 95 条证明错联的路径。另有证据足证错联时，无需本路径。 -/
def accessClaim (r : ControlReading) (l : LogLife) (p : Access) (e : Response95)
    (f : Facts) (otherLink : FactStatus) (care : CareFinding) :=
  let link := fromRecord .faultOnly .wrongLink (asEvidence r l p e)
  proofTrigger .faultOnly f (otherLink.or link) care

def acceptedContent (e : Response95) : Prop :=
  e.refused = .established ∧ e.justified = .negated ∧ e.claimed = .established ∧
  e.adopted = .established ∧ e.sufficient = .established

theorem accessEvidence (r : ControlReading) (l : LogLife) (p : Access) (e : Response95) :
    (fromRecord .faultOnly .wrongLink (asEvidence r l p e) = .established ↔
      controlAt r l p = .established ∧ acceptedContent e) ∧
    (fromRecord .faultOnly .wrongLink (asEvidence r l p e) = .negated ↔
      controlAt r l p = .negated ∨ e.refused = .negated ∨ e.justified = .established ∨
      e.claimed = .negated ∨ e.adopted = .negated ∨ e.sufficient = .negated) := by
  simp [fromRecord, mayInfer, GeneralEvidenceRefusal.generalInference, asEvidence,
    individualBears, acceptedContent, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

theorem accessClaimBounds (r : ControlReading) (l : LogLife) (p : Access) (e : Response95)
    (f : Facts) (x : FactStatus) (d : CareFinding) :
    (accessClaim r l p e f x d = .established ↔
      (x = .established ∨ (controlAt r l p = .established ∧ acceptedContent e)) ∧
      f.infringement = .established ∧ f.damage = .established ∧ f.causation = .established ∧
      (d = .omitted ∨ d = .unresolved)) ∧
    (accessClaim r l p e f x d = .negated ↔
      (x = .negated ∧ fromRecord .faultOnly .wrongLink (asEvidence r l p e) = .negated) ∨
      f.infringement = .negated ∨ f.damage = .negated ∨ f.causation = .negated) := by
  constructor
  · simp only [accessClaim, (proofTrigger_iff _ _ _).1, personalProof,
      FactStatus.or_eq_established_iff, (accessEvidence _ _ _ _).1, and_assoc]
  · simp only [accessClaim, proofTrigger, damages, article69Paragraph1_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

/-- 控制解释的差异何时传到赔偿？固定对拒交及证明力的评价作条件比较。 -/
theorem accessPivot (l : LogLife) (p : Access) (e : Response95)
    (f : Facts) (x : FactStatus) (d : CareFinding) :
    (accessClaim .entitlement l p e f x d = .established ∧
     accessClaim .effective l p e f x d ≠ .established) ↔
      (controlAt .entitlement l p = .established ∧ controlAt .effective l p ≠ .established) ∧
      x ≠ .established ∧ acceptedContent e ∧ f.infringement = .established ∧
      f.damage = .established ∧ f.causation = .established ∧
      (d = .omitted ∨ d = .unresolved) := by
  simp only [(accessClaimBounds _ _ _ _ _ _ _).1, ne_eq]
  grind

def accessTest (f : Facts) : Prop :=
  let l := LogLife.made none
  let p := { storedOnly with demand := .established, workable := .undetermined }
  let t := { storedOnly with inspect := .established, present := .established }
  let b := { storedOnly with recover := .established, obtain := .established }
  let e : Response95 := ⟨.established,.negated,.established,.established,.established⟩
  accessClaim .entitlement l p e f .negated .unresolved = .established ∧
  accessClaim .effective l p e f .negated .unresolved = .undetermined ∧
  accessClaim .effective l t e f .negated .unresolved = .established ∧
  accessClaim .effective l b e f .negated .unresolved = .established ∧
  accessClaim .effective l b { e with refused := .negated } f .negated .unresolved = .negated ∧
  accessClaim .effective l t { e with justified := .established } f .negated .unresolved = .negated ∧
  accessClaim .effective l storedOnly { e with refused := .negated }
    f .established .unresolved = .established

/-- 无论如何评价其他途径，只要另证错联，控制分歧不再改变这一项给付。 -/
theorem independentLink (r : ControlReading) (l : LogLife) (p : Access) (e : Response95)
    (f : Facts) (d : CareFinding) :
    accessClaim r l p e f .established d = proofTrigger .faultOnly f .established d := by
  simp only [accessClaim, FactStatus.established_or]

theorem threeAccessTests :
    accessTest (row true false false) ∧ accessTest (row true false true) ∧
    accessTest (row true true true) := by
  constructor
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  constructor <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## 合同调取应努力到何种程度？

仅讨论当事人未交出同一份日志的场合。受托方回绝不计为委托方拒交。
比较已有独立拒交依据、以及法院还可从可归责的不作为认定拒交两种假设。
费用按个案审查。取证时的配合与处理时的核验分开。 -/

inductive Attempt where
  | never
  | declined (pursued : FactStatus) -- 已有具体请求遭拒，是否采取所指的后续措施
  deriving DecidableEq, Repr

structure Steps where
  attempt : Attempt
  ordinary : FactStatus    -- 未请求时，提出这项请求属合理可行的通常步骤
  timely : FactStatus      -- 遭拒后，特定补救有望在有关期间取得该证据
  proportionate : FactStatus -- 该补救的负担与取证需要相称
  bypassed : FactStatus    -- 另有适当、可行的非合同途径却未用
  deriving DecidableEq, Repr

/-- 不设必须另诉或必须催告几次的要求。未查明其他途径时须如实输入。 -/
def missedStep (p : Access) (s : Steps) :=
  let skipped := match s.attempt with
    | .never => p.workable.and s.ordinary
    | .declined tried => (s.timely.and s.proportionate).and tried.not
  (p.demand.and skipped).or ((nonContract p).and s.bypassed)

theorem firstRequest (p : Access) (s : Steps) :
    (missedStep p { s with attempt := .never } = .established ↔
      (p.demand = .established ∧ p.workable = .established ∧ s.ordinary = .established) ∨
      nonContract p = .established ∧ s.bypassed = .established) ∧
    (missedStep p { s with attempt := .never } = .negated ↔
      (p.demand = .negated ∨ p.workable = .negated ∨ s.ordinary = .negated) ∧
      (nonContract p = .negated ∨ s.bypassed = .negated)) := by
  simp [missedStep, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem furtherRemedy (p : Access) (s : Steps) (tried : FactStatus) :
    let gap := missedStep p { s with attempt := .declined tried }
    (gap = .established ↔
      (p.demand = .established ∧ s.timely = .established ∧ s.proportionate = .established ∧
        tried = .negated) ∨ nonContract p = .established ∧ s.bypassed = .established) ∧
    (gap = .negated ↔
      (p.demand = .negated ∨ s.timely = .negated ∨ s.proportionate = .negated ∨
        tried = .established) ∧ (nonContract p = .negated ∨ s.bypassed = .negated)) := by
  simp [missedStep, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

structure Expense where
  high : FactStatus        -- 有根据的显著高额恢复成本
  remains : FactStatus     -- 核对范围和费用分担后，实际负担仍显著失衡
  cheaper : FactStatus     -- 另有成本相称、同等可核验的方式
  accepted : FactStatus    -- 就该成本障碍法院认可其可正当化不交
  otherGround : FactStatus -- 费用以外的正当理由
  deriving DecidableEq, Repr

def goodReason (b : Expense) :=
  b.otherGround.or (b.high.and (b.remains.and (b.cheaper.not.and b.accepted)))

theorem expenseBounds (b : Expense) :
    (goodReason b = .established ↔ b.otherGround = .established ∨
      b.high = .established ∧ b.remains = .established ∧ b.cheaper = .negated ∧
      b.accepted = .established) ∧
    (goodReason b = .negated ↔ b.otherGround = .negated ∧
      (b.high = .negated ∨ b.remains = .negated ∨ b.cheaper = .established ∨
       b.accepted = .negated)) := by
  simp [goodReason, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 民诉法解释第 112 条第 2 款。限申请成立后因提交实际产生的费用。
即使申请人负担此项费用，尚须查明是否另有未解决的负担。 -/
theorem productionCost (r : DocumentProduction.Review) (incurred : FactStatus)
    (b : Expense) (h : b.otherGround = .negated) :
    ((DocumentProduction.review.expected r incurred).applicantBearsCost = .established ↔
      (DocumentProduction.review.expected r incurred).orderByRuling = .established ∧
      incurred = .established) ∧
    goodReason { b with remains := .negated } = .negated ∧
    goodReason { b with cheaper := .established } = .negated := by
  simp [DocumentProduction.review, FactStatus.and_eq_established_iff, goodReason, h,
    FactStatus.not, FactStatus.negated_and, FactStatus.and_negated, FactStatus.negated_or]

inductive RefusalReading where
  | independent | includeOmission
  deriving DecidableEq, Repr

structure NonProduction where
  steps : Steps
  chance : FactStatus     -- 要求具体且有合理的提交机会
  attributed : FactStatus -- 法院结合说明、往来等将不作为归责于委托方
  direct : FactStatus     -- 另有证据足认委托方本人拒交
  expense : Expense
  deriving DecidableEq, Repr

def refusalBy (r : RefusalReading) (p : Access) (n : NonProduction) :=
  match r with
  | .independent => n.direct
  | .includeOmission => n.direct.or (n.chance.and ((missedStep p n.steps).and n.attributed))

theorem personalRefusal (p : Access) (n : NonProduction) :
    (refusalBy .includeOmission p n = .established ↔ n.direct = .established ∨
      n.chance = .established ∧ missedStep p n.steps = .established ∧
      n.attributed = .established) ∧
    (refusalBy .includeOmission p n = .negated ↔ n.direct = .negated ∧
      (n.chance = .negated ∨ missedStep p n.steps = .negated ∨ n.attributed = .negated)) := by
  simp [refusalBy, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第 95 条先看控制、本人拒交及有无理由，再看个人的证明责任和具体主张。 -/
def unjustified (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) :=
  (controlAt c l p).and ((refusalBy r p n).and (goodReason n.expense).not)

theorem refusalBounds (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) :
    (unjustified c r l p n = .established ↔ controlAt c l p = .established ∧
      refusalBy r p n = .established ∧ goodReason n.expense = .negated) ∧
    (unjustified c r l p n = .negated ↔ controlAt c l p = .negated ∨
      refusalBy r p n = .negated ∨ goodReason n.expense = .established) := by
  simp [unjustified, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem omissionPivot (c : ControlReading) (l : LogLife) (p : Access) (n : NonProduction) :
    (unjustified c .includeOmission l p n = .established ∧
      unjustified c .independent l p n ≠ .established) ↔
      controlAt c l p = .established ∧ n.direct ≠ .established ∧
      n.chance = .established ∧ missedStep p n.steps = .established ∧
      n.attributed = .established ∧ goodReason n.expense = .negated := by
  simp only [ne_eq, (refusalBounds ..).1, refusalBy]
  grind [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

structure LinkClaim where
  claimed : FactStatus
  adopted : FactStatus
  sufficient : FactStatus
  deriving DecidableEq, Repr

def effortResponse (r : RefusalReading) (p : Access) (n : NonProduction) (k : LinkClaim) :
    Response95 :=
  ⟨refusalBy r p n, goodReason n.expense, k.claimed, k.adopted, k.sufficient⟩

theorem effortInference (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) (k : LinkClaim) :
    let e := asEvidence c l p (effortResponse r p n k)
    (mayInfer .faultOnly .wrongLink e = .established ↔
      unjustified c r l p n = .established ∧ k.claimed = .established) ∧
    (fromRecord .faultOnly .wrongLink e = .established ↔
      unjustified c r l p n = .established ∧ k.claimed = .established ∧
      k.adopted = .established ∧ k.sufficient = .established) ∧
    mayInfer .faultOnly .missedCheck e = .negated := by
  refine ⟨?_, ?_, (issueBoundary _).2.2⟩ <;>
    simp [effortResponse, unjustified, fromRecord, mayInfer, asEvidence, individualBears,
      GeneralEvidenceRefusal.generalInference, FactStatus.and_eq_established_iff, and_assoc]

/-- 每次只审一项指摘。weight 指全部证据足以查明该项，closedUnknown 仅在
已知审结仍不能查清时取真。即使措施确曾落实，也要另问能否证明。 -/
def careFinding (care weight : FactStatus) (closedUnknown : Bool) :=
  match care, weight with
  | .established, .established => CareFinding.diligent
  | .negated, .established => .omitted
  | _, _ => if closedUnknown then .unresolved else .unreported

/-- 只争首次核验。材料可以来自其他证据或恢复的内容。 -/
def careFrom (checks : Checks) (weight : FactStatus) (closedUnknown : Bool) :=
  careFinding (initialCare checks) weight closedUnknown

theorem rebuttalByChecks (a : Checks) (w : FactStatus) (closed : Bool) :
    (lackOfFault (careFrom a w closed) = .established ↔
      initialCare a = .established ∧ w = .established) ∧
    (lackOfFault (careFrom a w closed) = .negated ↔
      (initialCare a = .negated ∧ w = .established) ∨
      ((initialCare a = .undetermined ∨ w ≠ .established) ∧ closed = true)) := by
  cases h : initialCare a <;> cases w <;> cases closed <;>
    simp [careFrom, careFinding, h, lackOfFault]

/-- 比较同一次未提交的两种评价。先前尽责已证时，即使诉讼中另有拒交，
也不以这一点触发仅就首次核验主张的给付。 -/
def effortClaim (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) (k : LinkClaim) (f : Facts) (x : FactStatus)
    (d : CareFinding) :=
  accessClaim c l p (effortResponse r p n k) f x d

theorem effortPayment (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) (k : LinkClaim) (f : Facts) (x : FactStatus)
    (d : CareFinding) :
    (effortClaim c r l p n k f x d = .established ↔
      (x = .established ∨ (unjustified c r l p n = .established ∧ k.claimed = .established ∧
        k.adopted = .established ∧ k.sufficient = .established)) ∧
      f.infringement = .established ∧ f.damage = .established ∧
      f.causation = .established ∧ lackOfFault d = .negated) ∧
    (effortClaim c r l p n k f x d = .negated ↔
      (x = .negated ∧ (unjustified c r l p n = .negated ∨ k.claimed = .negated ∨
        k.adopted = .negated ∨ k.sufficient = .negated)) ∨
      f.infringement = .negated ∨ f.damage = .negated ∨ f.causation = .negated) := by
  have hd : (d = .omitted ∨ d = .unresolved) ↔ lackOfFault d = .negated := by
    cases d <;> decide
  simp only [effortClaim, (accessClaimBounds ..).1, (accessClaimBounds ..).2,
    (refusalBounds ..).1, (refusalBounds ..).2, (accessEvidence ..).2, hd,
    acceptedContent, effortResponse, and_assoc, or_assoc, and_self]

theorem effortPivot (c : ControlReading) (l : LogLife) (p : Access) (n : NonProduction)
    (k : LinkClaim) (f : Facts) (x : FactStatus) (d : CareFinding) :
    (effortClaim c .includeOmission l p n k f x d = .established ∧
      effortClaim c .independent l p n k f x d ≠ .established) ↔
      (unjustified c .includeOmission l p n = .established ∧
        unjustified c .independent l p n ≠ .established) ∧
      x ≠ .established ∧ k.claimed = .established ∧ k.adopted = .established ∧
      k.sufficient = .established ∧ f.infringement = .established ∧
      f.damage = .established ∧ f.causation = .established ∧ lackOfFault d = .negated := by
  simp only [ne_eq, (effortPayment ..).1]
  grind

theorem separateDates (c : ControlReading) (r : RefusalReading) (l : LogLife)
    (p : Access) (n : NonProduction) (k : LinkClaim) (f : Facts) (x : FactStatus)
    (a : Checks) (w : FactStatus) (closed : Bool)
    (h : personalProof f .established) :
    (initialCare a = .established → w = .established →
      effortClaim c r l p n k f x (careFrom a w closed) ≠ .established) ∧
    (effortClaim c r l p n k f .established .unresolved = .established) := by
  obtain ⟨_, hi, hd, hc⟩ := h
  constructor
  · intro ha hw pay
    have no := (rebuttalByChecks a w closed).1.mpr ⟨ha, hw⟩
    have fail := ((effortPayment ..).1.mp pay).2.2.2.2
    simp [no] at fail
  · exact (effortPayment ..).1.mpr ⟨Or.inl rfl, hi, hd, hc, rfl⟩

/-- 每组只改变点名的事实。具有具体合同权，假设当前仍能正常取得，
第三方的一次回绝并未令履行成为不可能。费用情形另有直接拒交证据。 -/
def effortTest (f : Facts) : Prop :=
  let p := { storedOnly with demand := .established, workable := .established }
  let s : Steps := ⟨.never, .established, .established, .established, .negated⟩
  let b : Expense := ⟨.negated, .negated, .negated, .negated, .negated⟩
  let n : NonProduction := ⟨s, .established, .established, .negated, b⟩
  let refused := { n with steps := { s with attempt := .declined .established } }
  let idle := { n with steps := { s with attempt := .declined .negated } }
  let fee := { b with high := .established, remains := .established, accepted := .established }
  let costly := { refused with direct := .established, expense := fee }
  let u := unjustified .effective .includeOmission (.made none) p
  let k : LinkClaim := ⟨.established, .established, .established⟩
  let pay := fun m => effortClaim .effective .includeOmission (.made none) p m k f
  u n = .established ∧ u { n with attributed := .negated } = .negated ∧
  u refused = .negated ∧ u { refused with direct := .established } = .established ∧
  u idle = .established ∧ u { idle with steps := { idle.steps with timely := .negated } } = .negated ∧
  u costly = .negated ∧
  u { costly with expense := { costly.expense with cheaper := .established } } = .established ∧
  pay n .negated .unresolved = .established ∧ pay n .negated .diligent ≠ .established ∧
  pay refused .established .unresolved = .established ∧
  pay idle .negated .unreported = .undetermined ∧
  pay costly .negated .unresolved = .negated ∧ pay costly .established .unresolved = .established

theorem threeEffortTests :
    effortTest (row true false false) ∧ effortTest (row true false true) ∧
    effortTest (row true true true) := by
  constructor
  · unfold effortTest
    decide
  constructor <;> unfold effortTest <;> decide

/-! ## 事后取不到日志，能否反推处理时已有组织过错？

限委托方自主决定本次处理，仅争与原错联风险有关的安排。
法定必备事项、行业特别义务均须另核。两种读法只比较在此之外
是否还须专门约定调取权。不能把诉讼时的控制直接填入事前措施。 -/

open CnLawNational.S.Economic.S064 in
theorem oversightPaths :
    s_9.live "1" ∧ s_21.live "1" ∧ s_51.hasPath [1, 1] = true ∧
    s_51.hasPath [1, 3] = true ∧ s_51.hasPath [1, 4] = true ∧
    s_55.hasPath [1, 3] = true ∧ s_56.live "2" ∧ s_59.live "1" ∧ s_69.live "1" := by
  decide

inductive PlanReading where
  | functional | specific
  deriving DecidableEq, Repr

structure LogPlan where
  needed : FactStatus    -- 依当时风险，保留可复核能力必要且相称
  clause : FactStatus    -- 约定特定日志调取权
  keep : FactStatus      -- 有覆盖必要期间的合法保存安排
  access : FactStatus    -- 能在需要时访问和核验
  restore : FactStatus   -- 能及时还原并取得可核验的记录
  substitute : FactStatus -- 其他合法且同等有效的风险防控办法
  deriving Repr

def dedicated (p : LogPlan) :=
  p.clause.and (p.keep.and (p.access.or p.restore))

def adequatePlan (r : PlanReading) (p : LogPlan) :=
  p.needed.not.or (match r with
    | .functional => (dedicated p).or p.substitute
    | .specific => dedicated p)

theorem planBounds (p : LogPlan) :
    (adequatePlan .functional p = .established ↔
      p.needed = .negated ∨
      (p.clause = .established ∧ p.keep = .established ∧
        (p.access = .established ∨ p.restore = .established)) ∨
      p.substitute = .established) ∧
    (adequatePlan .functional p = .negated ↔
      p.needed = .established ∧
      (p.clause = .negated ∨ p.keep = .negated ∨
        (p.access = .negated ∧ p.restore = .negated)) ∧
      p.substitute = .negated) := by
  simp [adequatePlan, dedicated, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 未确信有办法，不等于查明确无办法。 -/
theorem planPivot (p : LogPlan) :
    (adequatePlan .functional p = .established ∧
      adequatePlan .specific p ≠ .established) ↔
      p.needed ≠ .negated ∧ dedicated p ≠ .established ∧ p.substitute = .established := by
  simp only [adequatePlan, ne_eq, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]
  grind

/-- 仅计在本次损害仍可避免时可识别且须响应的预警。
其余相关措施包括适当选任、权限管理和适用的强制要求。 -/
structure Oversight where
  terms : FactStatus
  priorReview : FactStatus
  monitoring : FactStatus
  otherMeasures : FactStatus
  warning : FactStatus
  acted : FactStatus
  deriving Repr

def safeguards (s : Oversight) :=
  s.terms.and (s.priorReview.and (s.monitoring.and
    (s.otherMeasures.and (s.warning.not.or s.acted))))

def orgCare (r : PlanReading) (s : Oversight) (p : LogPlan) :=
  (safeguards s).and (adequatePlan r p)

theorem safeguardsNeeded (s : Oversight) (p : LogPlan) (r : PlanReading) :
    orgCare r s p = .established ↔
      s.terms = .established ∧ s.priorReview = .established ∧
      s.monitoring = .established ∧ s.otherMeasures = .established ∧
      (s.warning = .negated ∨ s.acted = .established) ∧
      adequatePlan r p = .established := by
  simp only [orgCare, safeguards, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

/-- 只对已查清的事实作投影。第 56 条保存年限仍由委托全链条模型另查，
不以其是否已经届满判断此前是否完成评估。 -/
def fromMandate (m : Mandate) (a : Assessment) (other warning acted : FactStatus) : Oversight :=
  let known := fun (b : Bool) => if b then FactStatus.established else .negated
  ⟨known m.termsComplete, known (a.prior && a.lawfulProperNecessary &&
    a.impactAndRisk && a.safeguards && a.recorded), known m.supervised, other, warning, acted⟩

theorem mandateProjection (m : Mandate) (a : Assessment) (o w t : FactStatus) :
    safeguards (fromMandate m a o w t) = .established ↔
      m.termsComplete = true ∧ m.supervised = true ∧ a.prior = true ∧
      a.lawfulProperNecessary = true ∧ a.impactAndRisk = true ∧ a.safeguards = true ∧
      a.recorded = true ∧ o = .established ∧ (w = .negated ∨ t = .established) := by
  simp [safeguards, fromMandate, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]
  grind

theorem orgEvidence (v w : FactStatus) (b : Bool) :
    (lackOfFault (careFinding v w b) = .established ↔
      v = .established ∧ w = .established) ∧
    (provenOmission (careFinding v w b) = .established ↔
      v = .negated ∧ w = .established) ∧
    (lackOfFault (careFinding v w b) = .negated ↔
      (v = .negated ∧ w = .established) ∨
      ((v = .undetermined ∨ w ≠ .established) ∧ b = true)) := by
  cases v <;> cases w <;> cases b <;> decide

/-- 因果只指委托方本次处理与原损害的联系。错联可来自其他证据或前节
采纳的日志内容。只比较这项组织过错，不要求个人再证明同一遗漏。 -/
def orgClaim (r : PlanReading) (s : Oversight) (p : LogPlan) (f : Facts)
    (err weight : FactStatus) (closed : Bool) :=
  proofTrigger .faultOnly f err (careFinding (orgCare r s p) weight closed)

theorem orgPayment (r : PlanReading) (s : Oversight) (p : LogPlan) (f : Facts)
    (x w : FactStatus) (b : Bool) :
    orgClaim r s p f x w b = .established ↔
      personalProof f x ∧
      ((orgCare r s p = .negated ∧ w = .established) ∨
        ((orgCare r s p = .undetermined ∨ w ≠ .established) ∧ b = true)) := by
  rw [orgClaim, (proofTrigger_iff ..).1, ← (orgEvidence ..).2.2]
  cases careFinding (orgCare r s p) w b <;> simp [lackOfFault]

/-- 只在已知审结的比较中，专项要求何时新增赔偿触发？ -/
theorem orgPivot (s : Oversight) (p : LogPlan) (f : Facts) (x w : FactStatus) :
    (orgClaim .specific s p f x w true = .established ∧
      orgClaim .functional s p f x w true ≠ .established) ↔
      personalProof f x ∧ w = .established ∧ safeguards s = .established ∧
      p.needed ≠ .negated ∧ dedicated p ≠ .established ∧ p.substitute = .established := by
  have aux (r : PlanReading) :
      orgClaim r s p f x w true = .established ↔
        personalProof f x ∧ ¬ (orgCare r s p = .established ∧ w = .established) := by
    rw [orgPayment]
    cases orgCare r s p <;> cases w <;> simp
  rw [aux, ne_eq, aux, ← planPivot]
  simp only [orgCare, FactStatus.and_eq_established_iff]
  grind

/-- 已查明拒交时委托方无控制。即便曾经约定调取，也不能通过这次拒交
推断错联。另有证据时仍可核定其组织责任。灭失前的妨碍举证另查。 -/
theorem noControlAtTrial (l : LogLife) (a : Access) (n : NonProduction)
    (k : LinkClaim) (f : Facts) (s : Oversight) (p : LogPlan) (w : FactStatus)
    (b : Bool) (h : controlAt .effective l a = .negated) :
    let d := careFinding (orgCare .functional s p) w b
    unjustified .effective .includeOmission l a n = .negated ∧
    (∀ x, effortClaim .effective .includeOmission l a n k f x d =
      orgClaim .functional s p f x w b) := by
  intro d
  constructor
  · simp [unjustified, h, FactStatus.negated_and]
  · intro x
    have hu := (accessEvidence .effective l a (effortResponse .includeOmission a n k)).2.mpr
      (Or.inl h)
    simp [effortClaim, accessClaim, orgClaim, d, hu, FactStatus.or_negated]

/-- 三行各自比较无专项条款、纸面调取权、机制已落实但受托人事后违约。
固定声明的损害属于同一错联。最后再把因果单独改为未定。 -/
def oversightTest (f : Facts) : Prop :=
  let m : Mandate := ⟨true,true,true,true,false,false,false,.inForce,false,false,false⟩
  let a : Assessment := ⟨true,true,true,true,true,3,3⟩
  let s := fromMandate m a .established .negated .negated
  let noneAgreed : LogPlan := ⟨.established,.negated,.negated,.negated,.negated,.negated⟩
  let equivalent := { noneAgreed with substitute := .established }
  let paper := { noneAgreed with clause := .established, keep := .established }
  let tested := { paper with restore := .established }
  let alerted := { s with warning := .established }
  let pay := fun q z => orgClaim .functional q z f .established .established true
  examine (.entrust m) a = .gap ∧
  examine (.entrust { m with assisted := true }) a = .met ∧
  pay s noneAgreed = .established ∧ pay s equivalent = .undetermined ∧
  orgClaim .specific s equivalent f .established .established true = .established ∧
  pay s { noneAgreed with needed := .negated } = .undetermined ∧
  pay s paper = .established ∧ pay s { paper with substitute := .established } = .undetermined ∧
  pay s tested = .undetermined ∧ pay alerted tested = .established ∧
  pay { alerted with acted := .established } tested = .undetermined ∧
  orgClaim .functional s tested f .established .negated true = .established ∧
  orgClaim .functional s tested f .established .negated false = .undetermined ∧
  orgClaim .functional s paper { f with causation := .undetermined }
    .established .established true = .undetermined

theorem threeOversightTests :
    oversightTest (row true false false) ∧ oversightTest (row true false true) ∧
    oversightTest (row true true true) := by
  constructor
  · unfold oversightTest
    decide
  constructor <;> unfold oversightTest <;> decide

/-! ## 收到纠错请求后，何时应先限制错误关联的展示？

限同一委托方自己的输出。按请求到达、尚能阻止一次后续展示、
该次展示及其新增损害分段。第 46 条的核实和纠错、第 8 条的临时防护
与第 69 条赔偿分查。暂停只针对争议关联。其他独立停止事由另算。 -/

open CnLaw.Generated.CivilCodePersonality CnLaw.Generated.CivilCodeTort
  CnLawNational.S.Economic.S064 in
theorem noticePaths :
    sec_1037.live "1" ∧ sec_1195.live "2" ∧ s_8.live "1" ∧ s_21.live "1" ∧
    s_44.live "1" ∧ s_46.live "1" ∧ s_46.live "2" ∧ s_47.live "2" ∧
    s_50.live "1" ∧ s_59.live "1" ∧ s_69.live "1" := by decide

/-- received 是本人就该条信息提出的更正或补充请求已经送达。
核实不以先证明信息确有错误为条件。是否已有合理履行时间分别认定。
评价到期时的履行事实，verified 取该时点是否已核实，迟来的履行不回填。 -/
structure ReviewPeriod where
  received : FactStatus
  timeToCheck : FactStatus
  timeToRepair : FactStatus
  deriving Repr

def checkDelay (d : ReviewPeriod) (r : Response) :=
  (d.received.and d.timeToCheck).and r.verified.not

def repairDelay (d : ReviewPeriod) (q : Quality) (r : Response) :=
  (d.received.and (defect q)).and (d.timeToRepair.and r.correctedInTime.not)

theorem reviewDelays (d : ReviewPeriod) (q : Quality) (r : Response) :
    (checkDelay d r = .established ↔
      d.received = .established ∧ d.timeToCheck = .established ∧ r.verified = .negated) ∧
    (checkDelay d r = .negated ↔
      d.received = .negated ∨ d.timeToCheck = .negated ∨ r.verified = .established) ∧
    (repairDelay d q r = .established ↔ d.received = .established ∧
      (q.inaccurate = .established ∨ q.incomplete = .established) ∧
      d.timeToRepair = .established ∧ r.correctedInTime = .negated) ∧
    (repairDelay d q r = .negated ↔ d.received = .negated ∨
      (q.inaccurate = .negated ∧ q.incomplete = .negated) ∨
      d.timeToRepair = .negated ∨ r.correctedInTime = .established) := by
  simp [checkDelay, repairDelay, defect, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

/-- 有根据的请求，已到两个履行时点。与前节核实和及时更正的证明衔接。 -/
theorem reviewCompleted (q : Quality) (r : Response) (h : defect q = .established) :
    let d : ReviewPeriod := ⟨.established, .established, .established⟩
    (checkDelay d r = .negated ∧ repairDelay d q r = .negated) ↔
      responseCare r = .established := by
  simp [checkDelay, repairDelay, responseCare, h, FactStatus.established_and,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-- 仅在日期顺序已查明时定位一次实际输出机会。first 是收到请求的时点，
lag 是个案认定的合理反应间隔。达到边界即可反应。停止自生效时起阻断后续
展示，none 表示已查明尚未停止。未查清的时间直接留待核实。 -/
def exposedAt (first lag event : Nat) (stop : Option Nat) : Bool :=
  decide (first + lag ≤ event) && stop.all (fun t => decide (event < t))

theorem exposurePeriod (first lag event : Nat) (stop : Option Nat) :
    exposedAt first lag event stop = true ↔
      first + lag ≤ event ∧ ∀ t, stop = some t → event < t := by
  cases stop <;> simp [exposedAt]

theorem exposureEdges (first lag : Nat) :
    exposedAt first (lag + 1) (first + lag) none = false ∧
    exposedAt first lag (first + lag) none = true ∧
    exposedAt first lag (first + lag) (some (first + lag)) = false ∧
    exposedAt first lag (first + lag) (some (first + lag + 1)) = true := by
  simp [exposedAt, Nat.add_assoc]

/-- 比较两种解释。只问核实期间继续展示这一项指摘，不从第 46 条
直接推出一律先暂停，也不以受托人提供日志为唯一核实办法。 -/
inductive InterimReading where
  | onWarning | onConfirmation
  deriving DecidableEq, Repr

structure Alert where
  credible : FactStatus    -- 到本次输出前已有可识别的具体可信警讯
  confirmed : FactStatus   -- 当时已确认错联，区别于后来查明的客观错误
  risk : FactStatus        -- 继续展示有可预见、实质的权益风险
  canPause : FactStatus    -- 及时暂停该关联可行且相称
  other : FactStatus       -- 有其他可行相称、同等有效的保护办法
  contained : FactStatus   -- 实际及时采取了足够的替代措施
  deriving Repr

def preventable (a : Alert) :=
  a.risk.and ((a.canPause.or a.other).and a.contained.not)

def interimGap (r : InterimReading) (a : Alert) :=
  let signal := match r with
    | .onWarning => a.confirmed.or a.credible
    | .onConfirmation => a.confirmed
  signal.and (preventable a)

theorem protectionBounds (a : Alert) :
    (preventable a = .established ↔ a.risk = .established ∧
      (a.canPause = .established ∨ a.other = .established) ∧ a.contained = .negated) ∧
    (preventable a = .negated ↔ a.risk = .negated ∨
      (a.canPause = .negated ∧ a.other = .negated) ∨ a.contained = .established) := by
  simp [preventable, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem interimBounds (a : Alert) :
    (interimGap .onWarning a = .established ↔
      (a.confirmed = .established ∨ a.credible = .established) ∧
      preventable a = .established) ∧
    (interimGap .onWarning a = .negated ↔
      (a.confirmed = .negated ∧ a.credible = .negated) ∨ preventable a = .negated) ∧
    (interimGap .onConfirmation a = .established ↔
      a.confirmed = .established ∧ preventable a = .established) ∧
    (interimGap .onConfirmation a = .negated ↔
      a.confirmed = .negated ∨ preventable a = .negated) := by
  simp [interimGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem warningPivot (a : Alert) :
    (interimGap .onWarning a = .established ∧
      interimGap .onConfirmation a ≠ .established) ↔
      a.credible = .established ∧ a.confirmed ≠ .established ∧
      preventable a = .established := by
  rw [(interimBounds a).1, ne_eq, (interimBounds a).2.2.1]
  grind

/-- 后次输出独立取证。exposed 指送达后已可合理反应时，错误关联仍对外展示。
additional 只计未在首次损害中重复评价的新增部分。link 只问后次处理对该部分
的因果关系。客观错误可在事后证明，无须当时已经确认。 -/
structure Increment where
  exposed : FactStatus
  wrong : FactStatus
  infringed : FactStatus
  additional : FactStatus
  link : FactStatus
  deriving Repr

def laterProof (d : ReviewPeriod) (h : Increment) : Prop :=
  d.received = .established ∧ h.exposed = .established ∧ h.wrong = .established ∧
  h.infringed = .established ∧ h.additional = .established ∧ h.link = .established

/-- 沿用只对过错分配举证风险的读法。未确认、未能证明无过错和
没有报道审结结论是三个不同的问题。w 只评价本次临时处置的证据。 -/
def laterPayment (r : InterimReading) (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (closed : Bool) :=
  let finding := careFinding (interimGap r a).not w closed
  (d.received.and (h.exposed.and h.wrong)).and
    (article69Paragraph1.expected h.infringed (h.additional.and h.link)
      (lackOfFault finding).not)

theorem laterBounds (r : InterimReading) (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (b : Bool) :
    (laterPayment r d a h w b = .established ↔
      laterProof d h ∧ ((interimGap r a = .established ∧ w = .established) ∨
        ((interimGap r a = .undetermined ∨ w ≠ .established) ∧ b = true))) ∧
    (laterPayment r d a h w b = .negated ↔ d.received = .negated ∨
      h.exposed = .negated ∨ h.wrong = .negated ∨ h.infringed = .negated ∨
      h.additional = .negated ∨ h.link = .negated) := by
  simp [laterPayment, laterProof, article69Paragraph1_established_iff,
    article69Paragraph1_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_undetermined_iff,
    (orgEvidence ..).2.2, and_assoc, or_assoc]

/-- 已知审结且其余给付事实已证。证明不能与查明确有遗漏分别计入。 -/
theorem atClose (r : InterimReading) (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) :
    laterPayment r d a h w true = .established ↔
      laterProof d h ∧ ¬ (interimGap r a = .negated ∧ w = .established) := by
  rw [(laterBounds ..).1]
  cases interimGap r a <;> cases w <;> simp

/-- 两种解释仅改动警讯的效力。已确认说在审结时能阻断而警讯说新增触发，
包括警讯或可防护性待核、负担人不能排除过错的情形。 -/
theorem laterPivot (d : ReviewPeriod) (a : Alert) (h : Increment) (w : FactStatus) :
    (laterPayment .onWarning d a h w true = .established ∧
      laterPayment .onConfirmation d a h w true ≠ .established) ↔
      laterProof d h ∧ w = .established ∧ a.confirmed = .negated ∧
      a.credible ≠ .negated ∧ preventable a ≠ .negated := by
  rw [atClose, ne_eq, atClose, (interimBounds a).2.1, (interimBounds a).2.2.2]
  grind

theorem confirmationImpliesWarning (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (b : Bool) :
    laterPayment .onConfirmation d a h w b = .established →
    laterPayment .onWarning d a h w b = .established := by
  cases b
  · simp only [(laterBounds ..).1, (interimBounds a).2.2.1, (interimBounds a).1]
    grind
  · rw [atClose, atClose, (interimBounds a).2.2.2, (interimBounds a).2.1]
    grind

/-- 如果另把同一临时措施的遗漏列为个人须证明的事实，沿用前节的
第二种分配。并列检验这一额外要求，不把它写成第 69 条的明文。 -/
def laterSeparate (r : InterimReading) (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (b : Bool) :=
  (laterPayment r d a h w b).and (provenOmission (careFinding (interimGap r a).not w b))

theorem laterAllocation (r : InterimReading) (d : ReviewPeriod) (a : Alert)
    (h : Increment) (w : FactStatus) (b : Bool) :
    (laterSeparate r d a h w b = .established ↔
      laterProof d h ∧ interimGap r a = .established ∧ w = .established) ∧
    (laterPayment r d a h w b = .established ∧
      laterSeparate r d a h w b ≠ .established ↔ laterProof d h ∧
        (interimGap r a = .undetermined ∨ w ≠ .established) ∧ b = true) := by
  simp only [laterSeparate, FactStatus.and_eq_established_iff, (laterBounds ..).1,
    (orgEvidence ..).2.1, FactStatus.not_eq_negated_iff, ne_eq]
  grind

/-- 另证遗漏时，改变给付触发所需的警讯及可防护性均须达到肯定状态。 -/
theorem separatePivot (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (b : Bool) :
    (laterSeparate .onWarning d a h w b = .established ∧
      laterSeparate .onConfirmation d a h w b ≠ .established) ↔
      laterProof d h ∧ w = .established ∧ a.credible = .established ∧
      a.confirmed ≠ .established ∧ preventable a = .established := by
  rw [(laterAllocation ..).1, ne_eq, (laterAllocation ..).1, ← warningPivot]
  grind

/-- 只争最初核验与后续继续展示，不从某阶段的举证结果推出另一阶段。
首次尽责证明阻断首次触发时，新增请求仍可成立。 -/
theorem distinctClaims (f : Facts) (c : Checks) (p : FactStatus) (firstClosed : Bool)
    (r : InterimReading) (d : ReviewPeriod) (a : Alert) (h : Increment)
    (w : FactStatus) (b : Bool) (hc : initialCare c = .established) (hp : p = .established) :
    (proofTrigger .faultOnly f .established (careFrom c p firstClosed) ≠ .established ∧
      laterPayment r d a h w b = .established) ↔
      laterProof d h ∧ ((interimGap r a = .established ∧ w = .established) ∨
        ((interimGap r a = .undetermined ∨ w ≠ .established) ∧ b = true)) := by
  simp [careFrom, careFinding, hc, hp, (proofTrigger_iff ..).1, (laterBounds ..).1]

/-- 同一输出在已知的有效暂停之后，或者尚来不及反应时，不能充作
本次继续展示的赔偿根据。不回溯消灭之前已经发生的损害。 -/
theorem effectivePause (r : InterimReading) (d : ReviewPeriod) (a : Alert)
    (h : Increment) (w : FactStatus) (b : Bool) (first lag event stop : Nat)
    (hx : event < first + lag ∨ stop ≤ event) :
    laterPayment r d a
      { h with exposed := .ofBool (exposedAt first lag event (some stop)) } w b =
      .negated := by
  apply (laterBounds ..).2.mpr
  right
  left
  rw [FactStatus.ofBool_eq_negated_iff]
  simp [exposedAt]
  omega

open CnLaw.Semantics.PersonalInfoDeletion in
/-- 更正请求不自动表示明确拒绝。下列另有拒绝，且同一记录另已满足
第 47 条第 2 款的条件。留存不授权展示。两点都不等到过错或损害查明。 -/
theorem separateStop (f : CnLaw.Findings.PublicInformationLiability.Facts)
    (z : CnLaw.Semantics.PersonalInfoDeletion.Facts) :
    publicBasis { f with refused := .established } = .negated ∧
    (mustStop z .other = true ↔ z.grounds ≠ [] ∧ z.deleted = false ∧
      (0 < z.daysLeft ∨ z.technicallyDifficult = true)) ∧
    mustStop z .storage = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [publicBasis, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  · simp [stop_iff]
  · simp [mustStop]

open CnLaw.Semantics.OnlineInfringeNoticeLoop in
/-- 委托方自行生成关联，未另认定有网络用户实施侵权。即使收到了附有
初步证据和身份信息的通知，也不能据此套用第 1195 条的扩大部分连带责任。 -/
theorem ownOutput (c : PlatformLiabilityCase) :
    art1195JointLiabilityOnExpansion
      { c with userInfringed := false, notice := ⟨true, true⟩, noticeReceived := true } =
      false ∧
    (art1195JointLiabilityOnExpansion c = true ↔
      c.userInfringed = true ∧ c.noticeReceived = true ∧
      c.notice.hasPreliminaryEvidence = true ∧ c.notice.hasRealIdentity = true ∧
      c.timelyNecessaryMeasures = false) := by
  exact ⟨rfl, by rw [art1195_untimely_measures_expansion_joint_iff,
    art1195_valid_notice_iff, and_assoc]⟩

/-- 原核验日志由受托人保管，恢复请求遭拒后，已查明合同不能履行，亦无
其他调取途径。不能归为本次无理由拒交。能控制展示与能控制日志分属两问。 -/
theorem logRefusal (n : NonProduction) (pursued : FactStatus)
    (d : ReviewPeriod) (a : Alert) (h : Increment)
    (hc : a.credible = .established) (hr : a.risk = .established)
    (hp : a.canPause = .established) (ht : a.contained = .negated) :
    let p := { storedOnly with demand := FactStatus.established }
    let refused := { n with steps := { n.steps with attempt := .declined pursued } }
    controlAt .effective (.made none) p = .negated ∧
    unjustified .effective .includeOmission (.made none) p refused = .negated ∧
    interimGap .onWarning a = .established ∧
    (laterPayment .onWarning d a h .established true = .established ↔
      laterProof d h) := by
  have gap := (interimBounds a).1.mpr
    ⟨Or.inr hc, (protectionBounds a).1.mpr ⟨hr, Or.inl hp, ht⟩⟩
  refine ⟨rfl, rfl, gap, ?_⟩
  simp [atClose, gap]

/-- 已暂停本次展示，不能仅靠这一步证明已及时核实、纠正。 -/
theorem pausedStillReview (r : InterimReading) (a : Alert) (q : Quality) (h : Increment)
    (w : FactStatus) (b : Bool) (bad : defect q = .established) :
    let d : ReviewPeriod := ⟨.established, .established, .established⟩
    let missed : Response := ⟨.negated, .negated⟩
    checkDelay d missed = .established ∧ repairDelay d q missed = .established ∧
    laterPayment r d a { h with exposed := .negated } w b = .negated := by
  simp [checkDelay, repairDelay, bad, (laterBounds ..).2, FactStatus.and, FactStatus.not]

/-- 风险和警讯已证，别无相当办法。能否暂停是此时唯一改变的事实。
暂停能力未明时，另查审结时委托方是否完成反证。 -/
theorem pausePivot (d : ReviewPeriod) (a : Alert) (h : Increment)
    (hp : laterProof d h) (hc : a.credible = .established)
    (hr : a.risk = .established) (ho : a.other = .negated) (ht : a.contained = .negated) :
    (interimGap .onWarning a = .established ↔ a.canPause = .established) ∧
    (laterPayment .onWarning d a h .established true = .established ↔
      a.canPause ≠ .negated) := by
  simp [atClose, hp, (interimBounds a).1, (interimBounds a).2.1,
    (protectionBounds a).1, (protectionBounds a).2, hc, hr, ho, ht]

/-- 其他给付事实已证。警讯可信、风险显著且没有替代措施。比较同一记录上
改用警讯说能否新增触发。两种举证分配对未明事实的要求恰好交错。 -/
theorem crossedReadings (d : ReviewPeriod) (a : Alert) (h : Increment)
    (hp : laterProof d h) (hc : a.credible = .established)
    (hr : a.risk = .established) (ho : a.other = .negated) (ht : a.contained = .negated) :
    let changes := fun (claim : InterimReading → Alert → FactStatus) =>
      claim .onWarning a = .established ∧ claim .onConfirmation a ≠ .established
    (changes (fun r z => laterPayment r d z h .established true) ↔
      a.confirmed = .negated ∧ a.canPause ≠ .negated) ∧
    (changes (fun r z => laterSeparate r d z h .established true) ↔
      a.confirmed ≠ .established ∧ a.canPause = .established) := by
  simp [laterPivot, separatePivot, hp, hc, (protectionBounds a).1, (protectionBounds a).2,
    hr, ho, ht]

/-- 原三行仅保留公开来源等坐标。将首次尽责改为已证。其后送达具体请求，
有可信警讯，现可暂停展示，错误在该时点尚未确认。后次错误、侵害、独立
新增损害与因果另设已证。核实最终及时完成，也不撤销中间一次错误展示。 -/
def noticeTest (f : Facts) : Prop :=
  let c : Checks := ⟨.established,.negated,.negated,.negated,.negated⟩
  let d : ReviewPeriod := ⟨.established,.established,.established⟩
  let q : Quality := ⟨.established,.negated,.undetermined,.negated,.negated⟩
  let a : Alert := ⟨.established,.negated,.established,.established,.negated,.negated⟩
  let h : Increment := ⟨.established,.established,.established,.established,.established⟩
  let pay := fun z v => laterPayment .onWarning d z v .established true
  let response : Response := ⟨.established,.established⟩
  lackOfFault (careFrom c .established true) = .established ∧
  proofTrigger .faultOnly f .established (careFrom c .established true) = .undetermined ∧
  checkDelay d response = .negated ∧ repairDelay d q response = .negated ∧
  checkDelay d ⟨.negated,.negated⟩ = .established ∧
  repairDelay d { q with inaccurate := .negated } ⟨.negated,.negated⟩ = .negated ∧
  pay a h = .established ∧
  laterSeparate .onWarning d a h .established true = .established ∧
  laterSeparate .onWarning d { a with canPause := .undetermined } h .established true =
    .negated ∧
  pay { a with canPause := .undetermined } h = .established ∧
  laterPayment .onConfirmation d a h .established true = .undetermined ∧
  pay { a with canPause := .negated } h = .undetermined ∧
  pay { a with other := .established, contained := .established } h = .undetermined ∧
  pay a { h with exposed := .negated } = .negated ∧
  pay a { h with additional := .negated } = .negated ∧
  pay a { h with link := .undetermined } = .undetermined ∧
  laterPayment .onWarning d a h .negated false = .undetermined ∧
  laterPayment .onWarning d a h .negated true = .established

theorem threeNoticeTests :
    noticeTest (row true false false) ∧ noticeTest (row true false true) ∧
    noticeTest (row true true true) := by
  constructor
  · unfold noticeTest
    decide
  constructor <;> unfold noticeTest <;> decide

/-- 请求、期间展示和新增损害等事实已证时，分别列出两种分配的全部输出。
已证尽责和材料未载在第一列相同，在第二列不同。审结不明只在第一列触发。 -/
theorem laterOutcomes (r : InterimReading) (d : ReviewPeriod) (a : Alert)
    (h : Increment) (w : FactStatus) (b : Bool) (hp : laterProof d h) :
    (laterPayment r d a h w b, laterSeparate r d a h w b) =
      match careFinding (interimGap r a).not w b with
      | .diligent => (.undetermined, .negated)
      | .omitted => (.established, .established)
      | .unresolved => (.established, .negated)
      | .unreported => (.undetermined, .undetermined) := by
  obtain ⟨recvd, shown, wrong, invaded, loss, linked⟩ := hp
  simp only [laterSeparate, laterPayment, recvd, shown, wrong, invaded, loss, linked]
  cases careFinding (interimGap r a).not w b <;> rfl

/-! ### 前台改正后，旧值仍在流转

每次固定一名被告、一个环节、一次旧值使用和一份未重复计算的新增损害。
只审后续处置。更正可由平台自行启动，不预设本人再次请求。 -/

open CnLawNational.S.Economic.S064 in
theorem relayPaths :
    s_4.live "2" ∧ s_8.live "1" ∧ s_9.live "1" ∧ s_20.live "2" ∧
    s_21.live "1" ∧ s_23.live "1" ∧ s_24.live "1" ∧ s_24.live "3" ∧
    s_46.live "2" ∧ s_51.live "1" ∧ s_57.live "1" ∧ s_59.live "1" ∧
    s_69.live "1" ∧ s_73.hasPath [1, 1] = true ∧ s_73.hasPath [1, 2] = true := by
  decide

/-- 接口已交付旧值，缓存旧副本实际命中并返回，或旧字段、由其派生的
旧分数至少一项进入决定且实际被采用。存储本身的合规性另审。 -/
inductive OldUse where
  | api (delivered : FactStatus)
  | cache (retained served : FactStatus)
  | decision (field score relied : FactStatus)
  deriving Repr

def usedOld : OldUse → FactStatus
  | .api delivered => delivered
  | .cache retained served => retained.and served
  | .decision field score relied => (field.or score).and relied

theorem useBounds (x y z : FactStatus) :
    usedOld (.api x) = x ∧
    (usedOld (.cache x y) = .established ↔ x = .established ∧ y = .established) ∧
    (usedOld (.cache x y) = .negated ↔ x = .negated ∨ y = .negated) ∧
    (usedOld (.decision x y z) = .established ↔
      (x = .established ∨ y = .established) ∧ z = .established) ∧
    (usedOld (.decision x y z) = .negated ↔
      (x = .negated ∧ y = .negated) ∨ z = .negated) := by
  simp [usedOld, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 关系限本次活动。委托须查实质授权与范围，共同处理须共同决定目的和方式。
对独立接收方的决定，另查上游自己的提供、指示或监督等行为与该环节的联系。 -/
inductive Relation where
  | entrusted (mandated inScope : FactStatus)
  | joint (purposes means : FactStatus)
  | independent
  deriving Repr

def participation (own : FactStatus) : Relation → FactStatus
  | .entrusted m s => own.or (m.and s)
  | .joint p w => own.or (p.and w)
  | .independent => own

theorem participationBounds (o x y : FactStatus) :
    (participation o (.entrusted x y) = .established ↔
      o = .established ∨ x = .established ∧ y = .established) ∧
    (participation o (.joint x y) = .established ↔
      o = .established ∨ x = .established ∧ y = .established) ∧
    participation o .independent = o := by
  simp [participation, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 只比较两种注意标准。两说均保留个案中另有依据的定向通知要求，
并另审更正跟进、避免扩大。风险说增加一条可以用等效措施满足的通知路径。 -/
inductive RelayReading where
  | specificOnly | riskBased
  deriving DecidableEq, Repr

structure FollowUp where
  specific : FactStatus    -- 对该接收者的特别通知要求已适用
  risk : FactStatus        -- 可预见继续使用会造成实质不利影响
  reachable : FactStatus   -- 可识别对象，可及时、合法、相称地发出最小必要信号
  equivalent : FactStatus  -- 已有同等可靠的纠错传递办法实际运作
  notified : FactStatus    -- 已及时向该对象履行相应通知
  canCorrect : FactStatus  -- 责任范围内有及时、合法、相称且可行的纠正或督促核验办法
  pursued : FactStatus     -- 已尽相应合理努力，区别于保证对方一定改好
  canLimit : FactStatus    -- 可及时、合法、相称地阻断扩大或采取同效措施
  contained : FactStatus   -- 已充分采取相应防护
  deriving Repr

def extraWarning (m : FollowUp) :=
  ((m.risk.and m.reachable).and m.equivalent.not).and m.notified.not

def correctionGap (m : FollowUp) := m.canCorrect.and m.pursued.not

def containmentGap (m : FollowUp) := (m.risk.and m.canLimit).and m.contained.not

def relayGap (r : RelayReading) (m : FollowUp) :=
  let common := (m.specific.and m.notified.not).or ((correctionGap m).or (containmentGap m))
  match r with
  | .specificOnly => common
  | .riskBased => common.or (extraWarning m)

theorem followUpBounds (m : FollowUp) :
    (relayGap .specificOnly m = .established ↔
      (m.specific = .established ∧ m.notified = .negated) ∨
      (m.canCorrect = .established ∧ m.pursued = .negated) ∨
      (m.risk = .established ∧ m.canLimit = .established ∧ m.contained = .negated)) ∧
    (relayGap .specificOnly m = .negated ↔
      (m.specific = .negated ∨ m.notified = .established) ∧
      (m.canCorrect = .negated ∨ m.pursued = .established) ∧
      (m.risk = .negated ∨ m.canLimit = .negated ∨ m.contained = .established)) ∧
    (relayGap .riskBased m = .established ↔ relayGap .specificOnly m = .established ∨
      m.risk = .established ∧ m.reachable = .established ∧ m.equivalent = .negated ∧
      m.notified = .negated) ∧
    (relayGap .riskBased m = .negated ↔ relayGap .specificOnly m = .negated ∧
      (m.risk = .negated ∨ m.reachable = .negated ∨ m.equivalent = .established ∨
       m.notified = .established)) := by
  simp [relayGap, extraWarning, correctionGap, containmentGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_established_iff, and_assoc, or_assoc]

/-- 已通知也可能遗漏另两项。仅有等效渠道不能免除已适用的特别通知。 -/
theorem distinctMeasures (r : RelayReading) (m : FollowUp) :
    relayGap r { m with notified := .established } =
      (correctionGap m).or (containmentGap m) ∧
    relayGap r { m with
      specific := .established, notified := .negated, equivalent := .established } = .established := by
  cases r <;> simp [relayGap, correctionGap, containmentGap, extraWarning, FactStatus.not,
    FactStatus.and_negated, FactStatus.negated_or, FactStatus.or_negated,
    FactStatus.and_established, FactStatus.established_or]

/-- 已向该对象及时送达合格更正指令。已可靠核实目标更新，或已无
必要且可行相称的后续步骤，或已尽此类努力，均可满足这一路径。未获回执
既不证明目标已更新，也不当然证明还可追查。 -/
def afterInstruction (m : FollowUp) (verified further tried : FactStatus) : FollowUp :=
  { m with notified := .established, pursued := verified.or (further.not.or tried) }

theorem instructionBounds (r : RelayReading) (m : FollowUp) (v f t : FactStatus) :
    (relayGap r (afterInstruction m v f t) = .established ↔
      (m.canCorrect = .established ∧ v = .negated ∧ f = .established ∧ t = .negated) ∨
      containmentGap m = .established) ∧
    (relayGap r (afterInstruction m v f t) = .negated ↔
      (m.canCorrect = .negated ∨ v = .established ∨ f = .negated ∨ t = .established) ∧
      containmentGap m = .negated) := by
  have h := (distinctMeasures r { m with pursued := v.or (f.not.or t) }).1
  unfold afterInstruction
  rw [h]
  simp [correctionGap, containmentGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_established_iff, and_assoc, or_assoc]

/-- 评价对象是这一名被告。own 只表示本人的处理活动与该环节有联系，
不预断其是否尽责。link 单独评价其处理与增量损害的因果关系。 -/
structure Participant where
  processor : FactStatus
  own : FactStatus
  relation : Relation
  infringed : FactStatus
  link : FactStatus
  deriving Repr

structure Replay where
  afterFront : FactStatus  -- 前台更正已生效，此后发生所查事件
  trace : OldUse
  wrong : FactStatus       -- 在后续处理目的和时点下仍属错漏，历史值可为真
  additional : FactStatus  -- 区别于风险和已经计入的损害
  deriving Repr

def relayProof (p : Participant) (e : Replay) : Prop :=
  e.afterFront = .established ∧ usedOld e.trace = .established ∧
  e.wrong = .established ∧ p.processor = .established ∧
  participation p.own p.relation = .established ∧ p.infringed = .established ∧
  e.additional = .established ∧ p.link = .established

/-- 新审一次后续处置，证明力针对本次指摘的全部相关措施。
不把首次处理的过错、因果或先前的无过错证明带入。 -/
def relayPayment (a : Allocation) (r : RelayReading) (p : Participant) (e : Replay)
    (m : FollowUp) (w : FactStatus) (closed : Bool) :=
  let d := careFinding (relayGap r m).not w closed
  let event := (e.afterFront.and (usedOld e.trace)).and e.wrong
  let actor := p.processor.and (participation p.own p.relation)
  let base := (event.and actor).and (article69Paragraph1.expected p.infringed
    (e.additional.and p.link) (lackOfFault d).not)
  match a with
  | .faultOnly => base
  | .separate => base.and (provenOmission d)

theorem relayBounds (r : RelayReading) (p : Participant) (e : Replay) (m : FollowUp)
    (w : FactStatus) (b : Bool) :
    (relayPayment .faultOnly r p e m w b = .established ↔
      relayProof p e ∧ ((relayGap r m = .established ∧ w = .established) ∨
        ((relayGap r m = .undetermined ∨ w ≠ .established) ∧ b = true))) ∧
    (relayPayment .faultOnly r p e m w b = .negated ↔
      e.afterFront = .negated ∨ usedOld e.trace = .negated ∨ e.wrong = .negated ∨
      p.processor = .negated ∨ participation p.own p.relation = .negated ∨
      p.infringed = .negated ∨ e.additional = .negated ∨ p.link = .negated) := by
  simp [relayPayment, relayProof, article69Paragraph1_established_iff,
    article69Paragraph1_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, FactStatus.not_eq_undetermined_iff,
    (orgEvidence ..).2.2, and_assoc, or_assoc]

theorem relayAllocation (r : RelayReading) (p : Participant) (e : Replay) (m : FollowUp)
    (w : FactStatus) (b : Bool) :
    (relayPayment .separate r p e m w b = .established ↔
      relayProof p e ∧ relayGap r m = .established ∧ w = .established) ∧
    (relayPayment .faultOnly r p e m w b = .established ∧
      relayPayment .separate r p e m w b ≠ .established ↔
      relayProof p e ∧ (relayGap r m = .undetermined ∨ w ≠ .established) ∧ b = true) := by
  have separate : relayPayment .separate r p e m w b =
      (relayPayment .faultOnly r p e m w b).and
        (provenOmission (careFinding (relayGap r m).not w b)) := rfl
  simp only [separate, FactStatus.and_eq_established_iff, (relayBounds ..).1,
    (orgEvidence ..).2.1, FactStatus.not_eq_negated_iff, ne_eq]
  grind

theorem relayAtClose (r : RelayReading) (p : Participant) (e : Replay) (m : FollowUp)
    (w : FactStatus) :
    relayPayment .faultOnly r p e m w true = .established ↔
      relayProof p e ∧ ¬ (relayGap r m = .negated ∧ w = .established) := by
  rw [(relayBounds ..).1]
  cases relayGap r m <;> cases w <;> simp

/-- 审结时，风险说究竟在哪些案件新增触发？前一分配只须未能排除
额外遗漏，后一分配要求该遗漏已证。两者对共同事项的证明要求也不同。 -/
theorem relayPivot (p : Participant) (e : Replay) (m : FollowUp) (w : FactStatus) :
    (relayPayment .faultOnly .riskBased p e m w true = .established ∧
      relayPayment .faultOnly .specificOnly p e m w true ≠ .established ↔
      relayProof p e ∧ w = .established ∧ relayGap .specificOnly m = .negated ∧
      m.risk ≠ .negated ∧ m.reachable ≠ .negated ∧ m.equivalent ≠ .established ∧
      m.notified ≠ .established) ∧
    (relayPayment .separate .riskBased p e m w true = .established ∧
      relayPayment .separate .specificOnly p e m w true ≠ .established ↔
      relayProof p e ∧ w = .established ∧ relayGap .specificOnly m ≠ .established ∧
      m.risk = .established ∧ m.reachable = .established ∧ m.equivalent = .negated ∧
      m.notified = .negated) := by
  constructor
  · rw [relayAtClose, ne_eq, relayAtClose, (followUpBounds m).2.2.2]
    grind
  · rw [(relayAllocation ..).1, ne_eq, (relayAllocation ..).1, (followUpBounds m).2.2.1]
    grind

/-- 接收方即便已触发，也不能补足独立上游自身的参与或因果。
对存留但未返回的缓存、未采用的旧输入同样不作推定。 -/
theorem noCarryOver (r : RelayReading) (p : Participant) (e : Replay)
    (m : FollowUp) (w x y : FactStatus) (b : Bool) :
    relayPayment .faultOnly r { p with relation := .independent, own := .negated }
      e m w b = .negated ∧
    relayPayment .faultOnly r { p with link := .negated } e m w b = .negated ∧
    relayPayment .faultOnly r p { e with trace := .cache x .negated } m w b = .negated ∧
    relayPayment .faultOnly r p { e with trace := .decision x y .negated } m w b =
      .negated := by
  simp [(relayBounds ..).2, participation, usedOld, FactStatus.and_negated]

/-- 对同一次决定，原字段已经更新，旧分数仍可能保留在特征表中。
此时采用与未用旧分数的差别，恰由其他要件和举证状态限定。 -/
theorem oldScorePivot (r : RelayReading) (p : Participant) (x t loss w : FactStatus)
    (m : FollowUp) :
    let e := fun score => Replay.mk t (.decision .negated score x) .established loss
    (relayPayment .faultOnly r p (e .established) m w true = .established ∧
      relayPayment .faultOnly r p (e .negated) m w true = .negated) ↔
      t = .established ∧ x = .established ∧ p.processor = .established ∧
      participation p.own p.relation = .established ∧ p.infringed = .established ∧
      loss = .established ∧ p.link = .established ∧
      ¬ (relayGap r m = .negated ∧ w = .established) := by
  simp [relayAtClose, (relayBounds ..).2, relayProof, usedOld, FactStatus.negated_or,
    FactStatus.established_and, FactStatus.negated_and, and_assoc]

open CnLaw.Semantics.AutomatedDecision in
/-- 固定使用旧分数且证明了其余事实的场合。第 24 条第 3 款的两个问题
随决定方式和重大性变化，第 69 条无需再加一个“仅自动化”门槛。 -/
theorem decisionRights (d : Decision) (p : Participant) (m : FollowUp)
    (hp : relayProof p ⟨.established, .decision .negated .established .established,
      .established, .established⟩)
    (hm : relayGap .riskBased m = .established) :
    ((rights d).requestExplanation = true ↔
      d.majorImpact = true ∧ d.mode ≠ .nonAutomated) ∧
    ((rights d).currentDecisionCoveredByRefusal = true ↔
      d.majorImpact = true ∧ d.mode = .solelyAutomated) ∧
    relayPayment .faultOnly .riskBased p
      ⟨.established, .decision .negated .established .established, .established, .established⟩
      m .established true = .established := by
  exact ⟨(rights_iff d).1, (rights_iff d).2.2, (relayBounds ..).1.mpr ⟨hp, .inl ⟨hm, rfl⟩⟩⟩

open CnLaw.Semantics.PiplIncident in
/-- 一次对外提供已通过既有核验，且未发生也无可能发生第 57 条所列事件。
两项均不回答此后是否应向接收方传递纠错信号。 -/
theorem differentRecipients (a : Assessment) (ha : assessed a = true)
    (d : Department) (effective : Bool) (m : FollowUp) :
    let v : Provision := ⟨⟨true, true⟩, true, true, true, true, .consent, true, .unchanged⟩
    let i : CnLaw.Semantics.PiplIncident.Facts := ⟨⟨.absent, .absent, .absent⟩, effective, d⟩
    examine (.provide v) a = .met ∧ required i .notifyDepartment = false ∧
    required i .notifyIndividual = false ∧
    (extraWarning m = .established ↔ m.risk = .established ∧ m.reachable = .established ∧
      m.equivalent = .negated ∧ m.notified = .negated) := by
  dsimp only
  refine ⟨(provision_iff ..).2 ?_, rfl, rfl, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha⟩
  · simp [extraWarning, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      and_assoc]

/-- 三行先前的合理范围、重大影响和同意保持不变。两种举证分配各有一例
只有它因通知解释而改变。另比收悉指令却未核验、只存未用与漏掉旧评分。 -/
def replayTest (f : Facts) : Prop :=
  let principal : Participant := ⟨.established, .negated, .entrusted .established .established,
    .established, .established⟩
  let recipient : Participant := { principal with own := .established, relation := .independent }
  let upstream : Participant := { principal with relation := .independent }
  let m : FollowUp := ⟨.negated, .established, .established, .negated, .negated,
    .established, .established, .established, .established⟩
  let api : Replay := ⟨.established, .api .established, .established, .established⟩
  let cache := { api with trace := .cache .established .established }
  let score := { api with trace := .decision .negated .established .established }
  let pay := fun p e z => relayPayment .faultOnly .riskBased p e z .established true
  let compare := fun a z =>
    (relayPayment a .specificOnly principal api z .established true,
     relayPayment a .riskBased principal api z .established true)
  candidate .aligned f = .established ∧
  damages { f with noFaultShown := .established } = .undetermined ∧
  pay principal api (afterInstruction m .negated .established .negated) = .established ∧
  pay principal api (afterInstruction m .negated .established .established) = .undetermined ∧
  pay principal api (afterInstruction m .negated .negated .negated) = .undetermined ∧
  pay principal cache { m with notified := .established, contained := .negated } = .established ∧
  pay principal { cache with trace := .cache .established .negated } m = .negated ∧
  pay recipient score m = .established ∧ pay upstream score m = .negated ∧
  pay { upstream with own := .established } score m = .established ∧
  pay { principal with link := .undetermined } score m = .undetermined ∧
  pay principal { score with additional := .negated } m = .negated ∧
  pay principal api { m with equivalent := .established } = .undetermined ∧
  compare .faultOnly { m with reachable := .undetermined } = (.undetermined, .established) ∧
  compare .separate { m with reachable := .undetermined } = (.negated, .negated) ∧
  compare .faultOnly { m with pursued := .undetermined } = (.established, .established) ∧
  compare .separate { m with pursued := .undetermined } = (.negated, .established)

theorem threeReplayTests :
    replayTest (row true false false) ∧ replayTest (row true false true) ∧
    replayTest (row true true true) := by
  constructor
  · unfold replayTest
    decide
  constructor <;> unfold replayTest <;> decide

/-! ### 被告以商业秘密为由拒交评分材料

同一笔更正后的决定。第 95 条先问当事人拒交的具体证据能证明什么。
评分变化、决定变化、归属于该被告的损失和第 69 条过错举证分别判断。 -/

/-- 拒绝公开本身没有拒交诉讼证据的含义。未查明是否拒交单列。 -/
inductive FileResponse where
  | publicOnly | produced | withheld | unclear
  deriving Repr

def litigationRefusal : FileResponse → FactStatus
  | .publicOnly | .produced => .negated
  | .withheld => .established
  | .unclear => .undetermined

/-- 仅作比较。第一项假定证据确属商业秘密便足以拒交，用来检验这一推论。
第二项审查本次保护措施和残余泄密风险。两者都另查其他正当理由。 -/
inductive SecretReading where
  | automatic | contextual
  deriving Repr

structure SecretPlea where
  secret : FactStatus      -- 经审查确属秘密，区别于单方声称
  secured : FactStatus     -- 已落实足以保护该秘密的措施
  residual : FactStatus    -- 具体剩余风险经审查足以支持拒交
  other : FactStatus       -- 独立的其他正当理由
  deriving Repr

def filingExcuse (r : SecretReading) (s : SecretPlea) :=
  s.other.or (s.secret.and (match r with
    | .automatic => .established
    | .contextual => s.secured.not.and s.residual))

/-- 对符合第 47 条范围、确属商业秘密的材料，控制人的提交义务、
提交后的不公开质证和拒交理由是三个不同判断。 -/
theorem protectedProduction (d : DocumentProduction.Document)
    (v : DocumentProduction.Secrecy) (s : SecretPlea)
    (hd : DocumentProduction.listed d = .established)
    (hv : v.businessSecret = .established) (hs : s.secret = .established) :
    DocumentProduction.production.expected d .established .established v =
      (.established, .established) ∧
    filingExcuse .automatic s = .established ∧
    (filingExcuse .contextual s = .negated ↔ s.other = .negated ∧
      (s.secured = .established ∨ s.residual = .negated)) := by
  refine ⟨Prod.ext ((DocumentProduction.production_iff ..).1.mpr ⟨rfl, hd⟩)
    ((DocumentProduction.production_iff ..).2.2.1.mpr ⟨hd, rfl, by simp [hv]⟩), ?_⟩
  simp [filingExcuse, hs, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

structure DecisionFile where
  party : FactStatus       -- 控制人是本案当事人
  existsAtRequest : FactStatus  -- 当时已有所指内容，包括可提取的电子记录
  control : FactStatus
  response : FileResponse
  plea : SecretPlea
  bears : FactStatus       -- 主张人对这一待证事实负举证责任
  adverse : FactStatus     -- 提出了特定的不利内容主张
  adopted : FactStatus     -- 法院实际采纳
  sufficient : FactStatus  -- 结合反证，所采内容足证该项中间事实
  deriving Repr

def filePower (r : SecretReading) (f : DecisionFile) :=
  GeneralEvidenceRefusal.generalInference.expected
    ⟨(f.party.and f.existsAtRequest).and f.control, litigationRefusal f.response,
      filingExcuse r f.plea, f.bears, f.adverse⟩

def fileSupport (r : SecretReading) (f : DecisionFile) :=
  ((filePower r f).and f.adopted).and f.sufficient

theorem filePowerBounds (r : SecretReading) (f : DecisionFile) :
    (filePower r f = .established ↔
      f.party = .established ∧ f.existsAtRequest = .established ∧
      f.control = .established ∧ f.response = .withheld ∧
      filingExcuse r f.plea = .negated ∧ f.bears = .established ∧
      f.adverse = .established) ∧
    (filePower r f = .negated ↔
      f.party = .negated ∨ f.existsAtRequest = .negated ∨
      f.control = .negated ∨ f.response = .publicOnly ∨ f.response = .produced ∨
      filingExcuse r f.plea = .established ∨ f.bears = .negated ∨
      f.adverse = .negated) := by
  cases h : f.response <;>
    simp [filePower, GeneralEvidenceRefusal.generalInference, h, litigationRefusal,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

theorem fileSupportBounds (r : SecretReading) (f : DecisionFile) :
    (fileSupport r f = .established ↔
      filePower r f = .established ∧ f.adopted = .established ∧ f.sufficient = .established) ∧
    (fileSupport r f = .negated ↔
      filePower r f = .negated ∨ f.adopted = .negated ∨ f.sufficient = .negated) := by
  simp [fileSupport, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    and_assoc, or_assoc]

/-- 哪些案件中，确属秘密却不当然足以拒交，会改变法院的认定权限？ -/
theorem excusePivot (f : DecisionFile) :
    (filePower .contextual f = .established ∧ filePower .automatic f = .negated) ↔
    f.party = .established ∧ f.existsAtRequest = .established ∧ f.control = .established ∧
      f.response = .withheld ∧ f.bears = .established ∧ f.adverse = .established ∧
      f.plea.secret = .established ∧ f.plea.other = .negated ∧
      (f.plea.secured = .established ∨ f.plea.residual = .negated) := by
  simp only [(filePowerBounds ..).1, (filePowerBounds ..).2, filingExcuse,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]
  grind

/-- 未生成的新试验、仅案外人持有、仅拒绝公开均不足。此处不排除
调查取证、调取既有输入参数、另行鉴定或查明委托方自身控制。 -/
theorem unavailableFiles (r : SecretReading) (f : DecisionFile) :
    filePower r { f with existsAtRequest := .negated } = .negated ∧
    filePower r { f with party := .negated } = .negated ∧
    filePower r { f with response := .publicOnly } = .negated ∧
    filePower r { f with response := .produced } = .negated := by
  simp [(filePowerBounds ..).2]


/-- 把涉人工智能《意见》第十七项的“对方当事人”孤立理解成可以
略去举证责任条件，会额外放行哪些请求？此处只比较，不据此改写第 95 条。 -/
theorem opponentOnly (r : SecretReading) (f : DecisionFile) :
    (filePower r { f with bears := .established } = .established ∧
      filePower r f ≠ .established) ↔
      f.party = .established ∧ f.existsAtRequest = .established ∧
      f.control = .established ∧ f.response = .withheld ∧
      filingExcuse r f.plea = .negated ∧ f.adverse = .established ∧
      f.bears ≠ .established := by
  simp only [ne_eq, (filePowerBounds ..).1]
  grind

/-- 最小的确定性拒绝评分例。更正后为 base 分，旧错项额外贡献 extra 分，
不低于 cut 即拒绝。extra 是本次输入经过实际权重换算的增量，不是裸权重。 -/
structure ScoreRule where
  base : Nat
  extra : Nat
  cut : Nat
  deriving Repr

def denies (q : ScoreRule) (old : Bool) :=
  decide (q.cut ≤ q.base + if old then q.extra else 0)

def switches (q : ScoreRule) := denies q true && !(denies q false)

theorem thresholdEffect (q : ScoreRule) :
    (switches q = true ↔ q.base < q.cut ∧ q.cut ≤ q.base + q.extra) ∧
    (switches q = false ↔ q.cut ≤ q.base ∨ q.base + q.extra < q.cut) ∧
    (switches q = true → 0 < q.extra) := by
  simp [switches, denies]
  omega

/-- 增量、阈值、原先拒绝都相同。两次更正都减少五分，只有第一次改判。 -/
theorem equalWeight :
    let x : ScoreRule := ⟨55, 5, 60⟩
    let y : ScoreRule := ⟨60, 5, 60⟩
    denies x true = true ∧ denies y true = true ∧
    switches x = true ∧ switches y = false := by decide

/-- 只由正面支持填补尚未认定的事项。路径走不通不证明相反事实。
已有结论取综合评价后的值，有冲突须先评价反证，不能强行覆盖。 -/
def completeFinding (prior cue : FactStatus) : FactStatus :=
  match prior with
  | .undetermined => if cue = .established then .established else .undetermined
  | x => x

theorem findingBounds (x y : FactStatus) :
    (completeFinding x y = .established ↔ x = .established ∨
      x = .undetermined ∧ y = .established) ∧
    (completeFinding x y = .negated ↔ x = .negated) ∧
    (completeFinding x y = .undetermined ↔ x = .undetermined ∧ y ≠ .established) := by
  cases x <;> cases y <;> decide

structure ScoringProof where
  weights : DecisionFile   -- 主张该版本特征的具体权重
  route : DecisionFile     -- 主张本笔决定实际采用了错误的旧输入
  rerun : DecisionFile     -- 主张既有对照结果记录了由拒绝变为通过
  used : FactStatus        -- 已有其他材料认定是否实际采用
  rule : ScoreRule
  calibrated : FactStatus  -- 结合其他证据可还原实际规则、增量、阈值与其余输入
  matched : FactStatus     -- 重算能复原原决定，只更正错项及依赖它的派生项
  carried : FactStatus     -- 技术结果的改变能传至最终决定，含实质人工复核
  damageLink : FactStatus  -- 对这一被告，最终决定与具体增量损失的联系另已查明
  deriving Repr

def actualUse (r : SecretReading) (p : ScoringProof) :=
  completeFinding p.used (fileSupport r p.route)

def viaWeights (r : SecretReading) (p : ScoringProof) :=
  ((fileSupport r p.weights).and p.calibrated).and (FactStatus.ofBool (switches p.rule))

def viaRerun (r : SecretReading) (p : ScoringProof) :=
  (fileSupport r p.rerun).and p.matched

/-- 已验明的规则算出不改判，与同条件重算记录所称的改判相冲突时，
先待核。没有权重材料时，仍可仅凭可比的既存对照结果证明技术变化。 -/
def scoreCheck (r : SecretReading) (p : ScoringProof) : FactStatus :=
  if fileSupport r p.weights = .established ∧ p.calibrated = .established ∧
      switches p.rule = false then .undetermined else .established

theorem scoreCheckBounds (r : SecretReading) (p : ScoringProof) :
    (scoreCheck r p = .undetermined ↔ fileSupport r p.weights = .established ∧
      p.calibrated = .established ∧
      (p.rule.cut ≤ p.rule.base ∨ p.rule.base + p.rule.extra < p.rule.cut)) ∧
    scoreCheck r p ≠ .negated := by
  unfold scoreCheck
  split <;> simp_all [(thresholdEffect ..).2.1]

/-- 只检验由拒交材料的特定内容证明“纠错能改变本笔技术结果”的两条路径。
未成立不排除其他证明方法，亦不排除数个独立充分原因。 -/
def switchSupport (r : SecretReading) (p : ScoringProof) :=
  (actualUse r p).and ((viaWeights r p).or ((viaRerun r p).and (scoreCheck r p)))

theorem switchBounds (r : SecretReading) (p : ScoringProof) :
    (actualUse r p = .established ↔ p.used = .established ∨
      p.used = .undetermined ∧ fileSupport r p.route = .established) ∧
    (switchSupport r p = .established ↔
      actualUse r p = .established ∧
      ((fileSupport r p.weights = .established ∧ p.calibrated = .established ∧
        p.rule.base < p.rule.cut ∧ p.rule.cut ≤ p.rule.base + p.rule.extra) ∨
       (fileSupport r p.rerun = .established ∧ p.matched = .established ∧
        scoreCheck r p = .established))) ∧
    (switchSupport r p = .negated ↔ actualUse r p = .negated ∨
      (viaWeights r p = .negated ∧ viaRerun r p = .negated)) := by
  refine ⟨(findingBounds ..).1, ?_, ?_⟩
  · simp [switchSupport, viaWeights, viaRerun, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.ofBool_eq_established_iff,
      (thresholdEffect ..).1, and_assoc]
  · simp [switchSupport, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      (scoreCheckBounds ..).2]

/-- 在权重路线以外，究竟何时拒交已有重算结果能够补上关键一环？ -/
theorem rerunPivot (r : SecretReading) (p : ScoringProof) :
    let absent := { p with rerun := { p.rerun with existsAtRequest := .negated } }
    (switchSupport r p = .established ∧ switchSupport r absent ≠ .established) ↔
      actualUse r p = .established ∧ viaWeights r p ≠ .established ∧
      fileSupport r p.rerun = .established ∧ p.matched = .established ∧
      scoreCheck r p = .established := by
  have h := (unavailableFiles r p.rerun).1
  have hn : fileSupport r { p.rerun with existsAtRequest := .negated } = .negated :=
    (fileSupportBounds ..).2.mpr (.inl h)
  dsimp only
  simp only [ne_eq, switchSupport, viaRerun,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  have hu : actualUse r { p with rerun := { p.rerun with existsAtRequest := .negated } } =
      actualUse r p := rfl
  have hw : viaWeights r { p with rerun := { p.rerun with existsAtRequest := .negated } } =
      viaWeights r p := rfl
  have hc : scoreCheck r { p with rerun := { p.rerun with existsAtRequest := .negated } } =
      scoreCheck r p := rfl
  rw [hu, hw, hc, hn]
  grind


/-- 本案明确由主张者证明该项时，穷尽举证仍真伪不明才按未证处理。
返回的是诉讼上的证明结果，未证不表示历史上没有发生。 -/
def claimItem (closed : Bool) (x : FactStatus) : FactStatus :=
  if closed && x == .undetermined then .negated else x

theorem claimItemBounds (b : Bool) (x : FactStatus) :
    (claimItem b x = .established ↔ x = .established) ∧
    (claimItem b x = .negated ↔ x = .negated ∨ b = true ∧ x = .undetermined) ∧
    (claimItem true x = .negated ↔ x ≠ .established) := by
  cases b <;> cases x <;> decide

structure DecisionCase where
  actor : Participant
  record : ScoringProof
  afterFront : FactStatus
  wrong : FactStatus
  additional : FactStatus
  deriving Repr

def decisionLink (r : SecretReading) (c : DecisionCase) :=
  completeFinding c.actor.link
    (((switchSupport r c.record).and c.record.carried).and c.record.damageLink)

theorem linkBounds (r : SecretReading) (c : DecisionCase) :
    (decisionLink r c = .established ↔ c.actor.link = .established ∨
      c.actor.link = .undetermined ∧ switchSupport r c.record = .established ∧
      c.record.carried = .established ∧ c.record.damageLink = .established) ∧
    (decisionLink r c = .negated ↔ c.actor.link = .negated) := by
  simp [decisionLink, (findingBounds ..).1, (findingBounds ..).2.1,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 聚焦旧评分可供调用、是否实际采用有争议的情形。分别标记采用与因果
的审理是否终结、无过错举证是否终结。案情摘要未载时不当作已经审结。 -/
def decisionActor (r : SecretReading) (c : DecisionCase) (b : Bool) :=
  { c.actor with link := claimItem b (decisionLink r c) }

def decisionReplay (r : SecretReading) (c : DecisionCase) (b : Bool) : Replay :=
  ⟨c.afterFront, .decision .negated .established (claimItem b (actualUse r c.record)),
    c.wrong, c.additional⟩

def decisionPayment (a : Allocation) (r : SecretReading) (c : DecisionCase) (b : Bool)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) (closed : Bool) :=
  relayPayment a s (decisionActor r c b) (decisionReplay r c b) m w closed

def decisionProof (r : SecretReading) (c : DecisionCase) : Prop :=
  c.afterFront = .established ∧ actualUse r c.record = .established ∧
  c.wrong = .established ∧ c.actor.processor = .established ∧
  participation c.actor.own c.actor.relation = .established ∧
  c.actor.infringed = .established ∧ c.additional = .established ∧
  decisionLink r c = .established

theorem decisionProofIff (r : SecretReading) (c : DecisionCase) (b : Bool) :
    relayProof (decisionActor r c b) (decisionReplay r c b) ↔ decisionProof r c := by
  simp [relayProof, decisionActor, decisionReplay, usedOld, decisionProof,
    FactStatus.negated_or, FactStatus.established_and, (claimItemBounds ..).1]

/-- 过错举证的两种解释均以采用、侵害、因果和增量损害等已证为前提。
仅在无过错举证终结后，两说才可能因尽责与否未查明而分开。 -/
theorem decisionBurdens (r : SecretReading) (c : DecisionCase) (b : Bool)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) (closed : Bool) :
    (decisionPayment .faultOnly r c b s m w true = .established ↔
      decisionProof r c ∧ ¬ (relayGap s m = .negated ∧ w = .established)) ∧
    (decisionPayment .separate r c b s m w closed = .established ↔
      decisionProof r c ∧ relayGap s m = .established ∧ w = .established) ∧
    (decisionPayment .faultOnly r c b s m w closed = .established ∧
      decisionPayment .separate r c b s m w closed ≠ .established ↔
      decisionProof r c ∧ (relayGap s m = .undetermined ∨ w ≠ .established) ∧ closed = true) := by
  unfold decisionPayment
  rw [relayAtClose, (relayAllocation ..).2, (relayAllocation ..).1, decisionProofIff]
  simp

/-- 即使已证明被告未尽责，实际采用或因果在举证终结后仍未证，
两种解释均不能触发此项赔偿。拒交行为本身没有进入过错判断。 -/
theorem causalShortfall (r : SecretReading) (c : DecisionCase)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) (closed : Bool)
    (h : actualUse r c.record ≠ .established ∨ decisionLink r c ≠ .established) :
    decisionPayment .faultOnly r c true s m w closed = .negated ∧
    decisionPayment .separate r c true s m w closed = .negated := by
  have hn : relayPayment .faultOnly s (decisionActor r c true) (decisionReplay r c true)
      m w closed = .negated := by
    rw [(relayBounds ..).2]
    simp only [decisionActor, decisionReplay, usedOld, FactStatus.negated_or,
      FactStatus.established_and, (claimItemBounds true _).2.2]
    grind
  refine ⟨hn, ?_⟩
  change (relayPayment .faultOnly s (decisionActor r c true) (decisionReplay r c true)
    m w closed).and (provenOmission (careFinding (relayGap s m).not w closed)) = .negated
  exact (FactStatus.and_eq_negated_iff ..).mpr (.inl hn)


/-- 把确属秘密均可拒交改为个案审查。什么情形下才会新增赔偿触发？
其余条件都成立时，旧解释下还欠缺采用证明，或只能靠本次推认补足因果。 -/
theorem decisionDifference (c : DecisionCase) (b : Bool)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) :
    (decisionPayment .faultOnly .contextual c b s m w true = .established ∧
      decisionPayment .faultOnly .automatic c b s m w true ≠ .established) ↔
      decisionProof .contextual c ∧ ¬ (relayGap s m = .negated ∧ w = .established) ∧
      (actualUse .automatic c.record ≠ .established ∨
       c.actor.link = .undetermined ∧ switchSupport .automatic c.record ≠ .established) := by
  simp only [ne_eq, (decisionBurdens _ _ _ _ _ _ true).1, decisionProof, (linkBounds ..).1]
  grind

/-- 三行分别固定首次处理。以下只改变后续处理的证据或尽责事实。
权重与实际路径合用、路径与既存重算合用都可能够。分别撤掉一道条件再审。 -/
def decisionTest (f : Facts) : Prop :=
  let y := FactStatus.established
  let n := FactStatus.negated
  let u := FactStatus.undetermined
  let doc : DecisionFile := ⟨y, y, y, .withheld, ⟨y, y, n, n⟩, y, y, y, y⟩
  let missing := { doc with existsAtRequest := n }
  let q : ScoringProof := ⟨doc, doc, missing, u, ⟨55, 5, 60⟩, y, y, y, y⟩
  let other := { q with weights := missing, rerun := doc }
  let actor : Participant := ⟨y, y, .independent, y, u⟩
  let m : FollowUp := ⟨n, y, y, n, y, y, u, y, y⟩
  let trial := fun r p a v b s =>
    decisionPayment s r ⟨a, p, y, y, y⟩ b .riskBased v y true
  let pay := fun p => trial .contextual p actor m true .faultOnly
  candidate .aligned f = y ∧ damages { f with noFaultShown := y } = u ∧
  pay q = y ∧ trial .automatic q actor m true .faultOnly = n ∧
  pay { q with route := missing } = n ∧ pay { q with weights := missing } = n ∧
  pay { q with calibrated := u } = n ∧ pay { q with rule := ⟨60, 5, 60⟩ } = n ∧
  switchSupport .contextual { q with rule := ⟨60, 5, 60⟩, rerun := doc } = u ∧
  pay { q with weights := { doc with adopted := n } } = n ∧
  pay { q with route := { doc with plea := ⟨y, n, y, n⟩ } } = n ∧
  pay other = y ∧ pay { other with matched := n } = n ∧
  pay { other with route := missing } = n ∧ pay { other with carried := n } = n ∧
  pay { other with damageLink := u } = n ∧ pay { other with used := n } = n ∧
  trial .contextual { other with matched := u } actor m false .faultOnly = u ∧
  trial .contextual q { actor with own := n } m true .faultOnly = n ∧
  trial .contextual q actor { m with pursued := y } true .faultOnly = u ∧
  trial .contextual q actor m true .separate = n ∧
  trial .contextual q actor { m with pursued := n } true .separate = y ∧
  trial .automatic { q with used := y } { actor with link := y } m true .faultOnly = y

theorem threeDecisionTests :
    decisionTest (row true false false) ∧ decisionTest (row true false true) ∧
    decisionTest (row true true true) := by
  constructor
  · unfold decisionTest
    decide
  constructor <;> unfold decisionTest <;> decide

/-! ### 没有现成重算报告，能否要求协助检验？

每次只问一项措施。本例控制人与受委托鉴定人分属不同主体。未制作成报告的
已有电子输出仍可单独调取。开通访问、按方案执行一次试验、重建系统和
代写意见是不同的行为，不能往回推成当时已经存在的输出。 -/

open CnLaw.Semantics.Procedural.CivilProcedurePart1

inductive TestStep where
  | extract | unlock | rerun | rebuild | authorOpinion
  deriving DecidableEq, Repr

structure TestDemand where
  step : TestStep
  file : DecisionFile     -- 提取或开放访问时指向现有对象。其余步骤只用主体和回应
  notified : FactStatus   -- 法院依法向该人调查或已通知其协助本次现场勘验
  necessary : FactStatus  -- 此人实施这一具体操作不可替代
  feasible : FactStatus   -- 能按要求操作，不需要重新开发
  protectedSite : FactStatus  -- 范围已限缩，秘密、第三人信息与运行安全已妥善处理
  technical : FactStatus  -- 与待证事实相关且有证明意义的专门性问题
  simpler : FactStatus    -- 调查或一般勘验即可查明
  reliable : FactStatus   -- 本例方法有争议，经审查具有科学可靠性
  assigned : FactStatus   -- 法院已委托，确定配对取样方案，由鉴定人主持
  deriving Repr

/-- 仅核法〔2020〕202号第 1、2 点所选条件。通过不表示应当准许申请。 -/
def trialScreen (d : TestDemand) :=
  (d.technical.and d.simpler.not).and d.reliable

/-- 第 95 条只检验本项请求的对象。若拒开系统也使原有日志不可取得，
对该日志另建提取请求，另证实际拒交及理由。 -/
def requestedInference (d : TestDemand) : FactStatus :=
  match d.step with
  | .extract => filePower .contextual d.file
  | _ => .negated

theorem requestedBounds (d : TestDemand) :
    (requestedInference d = .established ↔
      d.step = .extract ∧ filePower .contextual d.file = .established) ∧
    (requestedInference d = .negated ↔
      d.step ≠ .extract ∨ filePower .contextual d.file = .negated) ∧
    (d.file.existsAtRequest = .negated → requestedInference d = .negated) := by
  have h := (filePowerBounds .contextual d.file).2
  cases e : d.step <;> simp [requestedInference, e] <;> grind

theorem trialScreenBounds (d : TestDemand) :
    (trialScreen d = .established ↔ d.technical = .established ∧
      d.simpler = .negated ∧ d.reliable = .established) ∧
    (trialScreen d = .negated ↔ d.technical = .negated ∨
      d.simpler = .established ∨ d.reliable = .negated) := by
  simp [trialScreen, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc, or_assoc]

/-- 第 70、83 条的一般协助义务与争议中的具体操作范围分开。
两说均准调取现有对象、在必要范围开放原系统。扩张说另纳入受控的配对运行。
必要性、可行性与保护措施是检验具体要求的假设，未改写一般协助义务。 -/
def siteStep (d : TestDemand) :=
  FactStatus.all [d.notified, d.necessary, d.feasible, d.protectedSite]

def controlledPair (d : TestDemand) :=
  (siteStep d).and (d.assigned.and (trialScreen d))

def existingObject (d : TestDemand) :=
  d.file.existsAtRequest.and d.file.control

def specificAid (includeRun : Bool) (d : TestDemand) : FactStatus :=
  match d.step with
  | .extract => d.notified.and (existingObject d)
  | .unlock => (siteStep d).and (existingObject d)
  | .rerun => if includeRun then controlledPair d else .negated
  | .rebuild | .authorOpinion => .negated

theorem pairBounds (d : TestDemand) :
    (controlledPair d = .established ↔
      d.notified = .established ∧ d.necessary = .established ∧
      d.feasible = .established ∧ d.protectedSite = .established ∧
      d.assigned = .established ∧ d.technical = .established ∧
      d.simpler = .negated ∧ d.reliable = .established) ∧
    (controlledPair d = .negated ↔
      d.notified = .negated ∨ d.necessary = .negated ∨
      d.feasible = .negated ∨ d.protectedSite = .negated ∨
      d.assigned = .negated ∨ d.technical = .negated ∨
      d.simpler = .established ∨ d.reliable = .negated) := by
  simp [controlledPair, siteStep, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, (trialScreenBounds d).1, (trialScreenBounds d).2,
    and_assoc, or_assoc]

theorem assistanceRange (d : TestDemand) (b : Bool) :
    (specificAid b d = .established ↔
      (d.step = .extract ∧ d.notified = .established ∧
        d.file.existsAtRequest = .established ∧ d.file.control = .established) ∨
      (d.step = .unlock ∧ siteStep d = .established ∧
        d.file.existsAtRequest = .established ∧ d.file.control = .established) ∨
      (d.step = .rerun ∧ b = true ∧ controlledPair d = .established)) ∧
    (specificAid b d = .negated ↔
      (d.step = .extract ∧ (d.notified = .negated ∨
        d.file.existsAtRequest = .negated ∨ d.file.control = .negated)) ∨
      (d.step = .unlock ∧ (siteStep d = .negated ∨
        d.file.existsAtRequest = .negated ∨ d.file.control = .negated)) ∨
      (d.step = .rerun ∧ (b = false ∨ controlledPair d = .negated)) ∨
      d.step = .rebuild ∨ d.step = .authorOpinion) := by
  cases e : d.step <;> cases b <;>
    simp [specificAid, e, existingObject, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem assistanceDifference (d : TestDemand) :
    (specificAid true d = .established ∧ specificAid false d ≠ .established ↔
      d.step = .rerun ∧ controlledPair d = .established) ∧
    (specificAid true d ≠ specificAid false d ↔
      d.step = .rerun ∧ controlledPair d ≠ .negated) := by
  cases e : d.step <;> simp [specificAid, e]

/-- 当事人拒绝到场不改变勘验模型的输出。即使具备勘验手续、鉴定人
可以询问，仍要分别核对现场协助、调查配合及书面意见。 -/
theorem inspectionSeparation (s : Evidence.Art83Facts) (a : Evidence.Art80Facts)
    (i : Evidence.Art70Facts) :
    Evidence.art83Model.expected { s with partyOrAdultFamilyRefusedToAttend := .established } =
      Evidence.art83Model.expected { s with partyOrAdultFamilyRefusedToAttend := .negated } ∧
    ((Evidence.art83Model.expected s).inspectionProcedureValid = .established ∧
      (Evidence.art83Model.expected s).siteProtectionAssistanceMet ≠ .established ↔
      s.inspectorShowedCourtCredentials = .established ∧
      s.invitedLocalGrassrootsOrUnitRep = .established ∧
      s.notifiedUnitOrPersonAssists ≠ .established) ∧
    ((Evidence.art80Model.expected a).mayInquirePartiesAndWitnesses = .established ∧
      (Evidence.art80Model.expected a).writtenOpinionFormCompliant ≠ .established ↔
      a.isAppointedAppraiser = .established ∧ a.inquiryNecessary = .established ∧
      (a.writtenOpinionSubmitted ≠ .established ∨ a.signedOrSealedOnOpinion ≠ .established)) ∧
    ((Evidence.art70Model.expected i).cooperationDutyFulfilled = .established ↔
      i.courtRequestsEvidenceFromUnitOrIndividual = .established ∧
      i.unitOrIndividualCooperated = .established) := by
  refine ⟨rfl, ?_⟩
  simp only [Evidence.art83Model, Evidence.art80Model, Evidence.art70Model, LegalModel.literal,
    FactStatus.and_eq_established_iff, ne_eq]
  grind

open PreservationCoercionAndFees in
/-- 仅取第 117 条第 1 款第 1 项。须分别查明单位负协助义务以及拒绝或
妨碍的是法院调查取证。鉴定人自行提出请求、试验失败均不直接代入。 -/
def investigationOrder (unitDuty obstruction : FactStatus) :=
  let r := art117Model.expected ⟨unitDuty,
    fun | .obstructCourtInvestigation => obstruction | _ => .negated, .undetermined⟩
  (r.mustOrderAssistanceFulfillment, r.fineAndJudicialSuggestionPermitted)

theorem orderBounds (u o : FactStatus) :
    investigationOrder u o = (u.and o, u.and o) := by
  cases u <;> cases o <;> decide

/-- 《司法鉴定程序通则》第 29 条第 1 款第 3 项所列一条终止路径。主体不得混同，
不把算法运营者预设为鉴定委托人或被鉴定人。另有终止事由的情形单独审查。 -/
def mayEndTest (clientBreach subjectRefusal interference cannotContinue : FactStatus) :=
  ((clientBreach.or subjectRefusal).or interference).and cannotContinue

theorem terminationBounds (x y z k : FactStatus) :
    (mayEndTest x y z k = .established ↔
      (x = .established ∨ y = .established ∨ z = .established) ∧ k = .established) ∧
    (mayEndTest x y z k = .negated ↔
      (x = .negated ∧ y = .negated ∧ z = .negated) ∨ k = .negated) := by
  simp [mayEndTest, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- 第 31 条第 2 款的“相关材料”有多宽？只比较拒供支。第二说还纳入
拒开唯一通道、实质阻断原有检材。第三说更进一步，把按既定方案采集的
必要比对样本也算入。最后一步有争议，不能以能重跑为由推定。 -/
inductive SupplyReading where
  | existing | blocked | samples
  deriving DecidableEq, Repr

def materialScope (r : SupplyReading) (d : TestDemand) : FactStatus :=
  match d.step with
  | .extract => existingObject d
  | .unlock => if r = .existing then .negated else specificAid false d
  | .rerun => if r = .samples then controlledPair d else .negated
  | .rebuild | .authorOpinion => .negated

theorem scopeBounds (r : SupplyReading) (d : TestDemand) :
    (materialScope r d = .established ↔
      (d.step = .extract ∧ existingObject d = .established) ∨
      (d.step = .unlock ∧ r ≠ .existing ∧ siteStep d = .established ∧
        existingObject d = .established) ∨
      (d.step = .rerun ∧ r = .samples ∧ controlledPair d = .established)) ∧
    (materialScope r d = .negated ↔
      (d.step = .extract ∧ existingObject d = .negated) ∨
      (d.step = .unlock ∧ (r = .existing ∨ siteStep d = .negated ∨
        existingObject d = .negated)) ∨
      (d.step = .rerun ∧ (r ≠ .samples ∨ controlledPair d = .negated)) ∨
      d.step = .rebuild ∨ d.step = .authorOpinion) := by
  cases e : d.step <;> cases r <;>
    simp [materialScope, specificAid, e, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

/-- 固定按期申请、预交，专查与本项鉴定相关的材料。原模型第四个输出
不另限拒供期间或理由。回应由本项请求给出。另作须无正当理由的对照。
a.bearsBurden 是拒绝者的证明责任，d.file.bears 是对方主张具体不利内容
时的证明责任。二者须各自定位到待证事实。 -/
def supplyLoss (r : SupplyReading) (checkExcuse : Bool)
    (d : TestDemand) (a : AppraisalApplication.Facts) :=
  let item := (litigationRefusal d.file.response).and (materialScope r d)
  let facts := { a with
    noApplication := .negated
    noPrepayment := .negated
    bearsBurden := d.file.party.and a.bearsBurden
    refusalMaterials := item }
  let loss := (AppraisalApplication.rules.expected facts).2.2.2.1
  if checkExcuse then loss.and a.noJustificationRefusal else loss

/-- 专门性与证明责任、事实未明、拒供和因果四组事实缺一不可。 -/
def lossConditions (b : Bool) (d : TestDemand) (a : AppraisalApplication.Facts) : Prop :=
  d.file.party = .established ∧ a.bearsBurden = .established ∧
    a.factNeedsAppraisal = .established ∧ a.factUnascertained = .established ∧
    d.file.response = .withheld ∧ a.refusalCausedFailure = .established ∧
    (b = true → a.noJustificationRefusal = .established)

theorem supplyBounds (r : SupplyReading) (b : Bool)
    (d : TestDemand) (a : AppraisalApplication.Facts) :
    (supplyLoss r b d a = .established ↔
      lossConditions b d a ∧ materialScope r d = .established) ∧
    (supplyLoss r b d a = .negated ↔
      d.file.party = .negated ∨ a.bearsBurden = .negated ∨
      a.factNeedsAppraisal = .negated ∨ a.factUnascertained = .negated ∨
      d.file.response = .publicOnly ∨ d.file.response = .produced ∨
      a.refusalCausedFailure = .negated ∨ materialScope r d = .negated ∨
      b = true ∧ a.noJustificationRefusal = .negated) := by
  cases b <;> cases h : d.file.response <;>
    simp [supplyLoss, lossConditions, AppraisalApplication.rules, FactStatus.all,
      h, litigationRefusal, FactStatus.and_negated, FactStatus.negated_and,
      FactStatus.negated_or, FactStatus.and_established, FactStatus.established_and,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc, or_assoc] <;>
    grind

theorem suppliedObjectDifference (b : Bool) (d : TestDemand) (a : AppraisalApplication.Facts) :
    (supplyLoss .blocked b d a = .established ∧ supplyLoss .existing b d a ≠ .established ↔
      lossConditions b d a ∧ d.step = .unlock ∧ siteStep d = .established ∧
        existingObject d = .established) ∧
    (supplyLoss .samples b d a = .established ∧ supplyLoss .blocked b d a ≠ .established ↔
      lossConditions b d a ∧ d.step = .rerun ∧ controlledPair d = .established) := by
  cases h : d.step <;>
    simp [ne_eq, (supplyBounds ..).1, (scopeBounds ..).1, h, and_assoc] <;> grind

theorem reasonDifference (r : SupplyReading) (d : TestDemand) (a : AppraisalApplication.Facts) :
    (supplyLoss r false d a = .established ∧ supplyLoss r true d a ≠ .established ↔
      lossConditions false d a ∧ materialScope r d = .established ∧
      a.noJustificationRefusal ≠ .established) := by
  simp only [ne_eq, (supplyBounds ..).1, lossConditions]
  grind

/-- 同为拒交已有材料。本人须证明的事项真伪不明，可以只有举证不能。
仅对方负担的具体不利内容有推认空间时，本人不因此负第 31 条的证明责任。 -/
theorem independentLoss (d : TestDemand) (a : AppraisalApplication.Facts)
    (step : d.step = .extract) (held : existingObject d = .established) :
    (lossConditions true d a → d.file.bears = .negated →
      supplyLoss .existing true d a = .established ∧ requestedInference d = .negated) ∧
    (filePower .contextual d.file = .established → a.bearsBurden = .negated →
      requestedInference d = .established ∧ supplyLoss .existing true d a = .negated) := by
  constructor
  · intro h n
    exact ⟨(supplyBounds ..).1.mpr ⟨h, by simp [materialScope, step, held]⟩,
      (requestedBounds ..).2.1.mpr (.inr ((filePowerBounds ..).2.mpr (by simp [n])))⟩
  · intro h n
    exact ⟨(requestedBounds ..).1.mpr ⟨step, h⟩, (supplyBounds ..).2.mpr (by simp [n])⟩

/-- 其他证据已查明该事实或拒绝并非不能查明的原因时，排除拒供支。 -/
theorem refusalLimits (r : SupplyReading) (b : Bool)
    (d : TestDemand) (a : AppraisalApplication.Facts) :
    supplyLoss r b d { a with bearsBurden := .negated } = .negated ∧
    supplyLoss r b d { a with factUnascertained := .negated } = .negated ∧
    supplyLoss r b d { a with refusalCausedFailure := .negated } = .negated ∧
    (supplyLoss r b d { a with bearsBurden := .undetermined } ≠ .established) := by
  simp [ne_eq, (supplyBounds ..).1, (supplyBounds ..).2, lossConditions]

/-- 在功能解释下，拒开唯一通道可使本人的待证事项举证不能。
本项请求针对操作，不需要假定第 95 条下已有可推认内容。 -/
theorem accessWithoutReport (d : TestDemand) (a : AppraisalApplication.Facts)
    (step : d.step = .unlock) (h : lossConditions true d a)
    (locked : existingObject d = .established) (need : siteStep d = .established) :
    requestedInference d = .negated ∧ supplyLoss .existing true d a = .negated ∧
    supplyLoss .blocked true d a = .established := by
  simp [(requestedBounds ..).2.1, (supplyBounds ..).2, (supplyBounds ..).1,
    (scopeBounds ..).1, (scopeBounds ..).2, step, h, need, locked]

/-- 先前没有重算结果。即使按最广的材料解释，拒绝者对该事项不负举证
责任，或另有证据已使该事实查清，仍不能据此让其承担举证不能后果。 -/
theorem rerunLimits (d : TestDemand) (a : AppraisalApplication.Facts) (b : Bool)
    (step : d.step = .rerun) :
    requestedInference d = .negated ∧ supplyLoss .blocked b d a = .negated ∧
    (supplyLoss .samples b d a = .established ↔
      lossConditions b d a ∧ controlledPair d = .established) := by
  simp [(requestedBounds ..).2.1, (supplyBounds ..).2, (supplyBounds ..).1,
    (scopeBounds ..).1, (scopeBounds ..).2, step]

/-- 案外运维单位应否协助、是否妨碍法院调查须另查。即使两项均已认定，
也不能让案外单位承担本案当事人的两种证据后果。 -/
theorem outsideOperator (d : TestDemand) (a : AppraisalApplication.Facts)
    (r : SupplyReading) (b : Bool) (party : d.file.party = .negated) :
    requestedInference d = .negated ∧ supplyLoss r b d a = .negated ∧
    investigationOrder .established .established = (.established, .established) := by
  simp [(requestedBounds ..).2.1, (filePowerBounds ..).2, (supplyBounds ..).2,
    party, orderBounds, FactStatus.established_and]

/-- 鉴定人新做的配对试验。每一项给出同一可行运行状态的两次分数，
只变错项及其派生值。以下是保守的技术充分性测试，不设定法定证明标准。
空集、不能复现原拒绝、不同状态给出相反答案，都不足以下结论。 -/
def pairResult (xs : List ScoreRule) : FactStatus :=
  match xs with
  | [] => .undetermined
  | q :: qs =>
    if (q :: qs).all switches then .established
    else if (q :: qs).all (fun t => denies t false) then .negated
    else .undetermined

theorem pairResultBounds (xs : List ScoreRule) :
    (pairResult xs = .established ↔ xs ≠ [] ∧
      ∀ q ∈ xs, q.base < q.cut ∧ q.cut ≤ q.base + q.extra) ∧
    (pairResult xs = .negated ↔ xs ≠ [] ∧ ∀ q ∈ xs, q.cut ≤ q.base) := by
  cases xs with
  | nil => simp [pairResult]
  | cons q qs =>
    have eqv (t : ScoreRule) := (thresholdEffect t).1
    have under (t : ScoreRule) : denies t false = true ↔ t.cut ≤ t.base := by
      simp [denies]
    simp only [pairResult, List.all_eq_true, eqv, under, List.forall_mem_cons, ne_eq,
      List.cons_ne_nil, not_false_eq_true, true_and]
    grind

theorem mixedTrials (xs : List ScoreRule) (x y : ScoreRule)
    (hx : x ∈ xs) (hy : y ∈ xs)
    (a : x.base < x.cut) (b : y.cut ≤ y.base) :
    pairResult xs = .undetermined := by
  rw [FactStatus.eq_iff_established_and_negated]
  have h := pairResultBounds xs
  have ne : pairResult xs ≠ .established := fun e => (Nat.not_lt.mpr b) ((h.1.mp e).2 y hy).1
  have nn : pairResult xs ≠ .negated := fun e => (Nat.not_le.mpr a) ((h.2.mp e).2 x hx)
  simp [ne, nn]

structure TrialReport where
  states : List ScoreRule
  sameVersion : FactStatus   -- 原模型、策略及阈值
  isolated : FactStatus      -- 其他输入、环境及随机条件固定
  covered : FactStatus       -- 相关运行状态已覆盖，不能挑一个有利的种子
  materials : FactStatus     -- 鉴定材料依法可用，争议材料已由法院认定
  credited : FactStatus      -- 质证后法院采纳并认定足以证明技术结果
  deriving Repr

def usableTrial (t : TrialReport) :=
  FactStatus.all [t.sameVersion, t.isolated, t.covered, t.materials, t.credited]

/-- 任何一项不足，留下待核。尤其不能把缺报告直接当作更正后仍拒绝。 -/
def trialFinding (t : TrialReport) : FactStatus :=
  if usableTrial t = .established then pairResult t.states else .undetermined

theorem reportBounds (t : TrialReport) :
    let ok := t.sameVersion = .established ∧ t.isolated = .established ∧
      t.covered = .established ∧ t.materials = .established ∧ t.credited = .established
    (trialFinding t = .established ↔ ok ∧ t.states ≠ [] ∧
      ∀ q ∈ t.states, q.base < q.cut ∧ q.cut ≤ q.base + q.extra) ∧
    (trialFinding t = .negated ↔ ok ∧ t.states ≠ [] ∧ ∀ q ∈ t.states, q.cut ≤ q.base) := by
  have gate : usableTrial t = .established ↔ t.sameVersion = .established ∧
      t.isolated = .established ∧ t.covered = .established ∧
      t.materials = .established ∧ t.credited = .established := by
    simp [usableTrial, FactStatus.all, FactStatus.and_eq_established_iff]
  dsimp only
  unfold trialFinding
  split <;> simp_all only [(pairResultBounds ..).1, (pairResultBounds ..).2] <;> grind

/-- 没有可用的新结论，沿用对既有材料的判断。新结论与已查明的权重
推算或原有改判证据直接相反，技术问题待核。新试验不证明历史采用。 -/
def examinedSwitch (p : ScoringProof) (t : TrialReport) : FactStatus :=
  match trialFinding t with
  | .undetermined => switchSupport .contextual p
  | .established => (actualUse .contextual p).and (scoreCheck .contextual p)
  | .negated => if switchSupport .contextual p = .established then
      FactStatus.undetermined else FactStatus.negated

theorem examinedBounds (p : ScoringProof) (t : TrialReport) :
    (examinedSwitch p t = .established ↔
      (trialFinding t = .undetermined ∧ switchSupport .contextual p = .established) ∨
      (trialFinding t = .established ∧ actualUse .contextual p = .established ∧
        scoreCheck .contextual p = .established)) ∧
    (examinedSwitch p t = .negated ↔
      (trialFinding t = .undetermined ∧ switchSupport .contextual p = .negated) ∨
      (trialFinding t = .established ∧ actualUse .contextual p = .negated) ∨
      (trialFinding t = .negated ∧ switchSupport .contextual p ≠ .established)) := by
  cases h : trialFinding t <;>
    simp [examinedSwitch, h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, (scoreCheckBounds ..).2] <;> grind

def examinedLink (c : DecisionCase) (t : TrialReport) :=
  completeFinding c.actor.link
    (((examinedSwitch c.record t).and c.record.carried).and c.record.damageLink)

def examinedPayment (a : Allocation) (c : DecisionCase) (t : TrialReport) (closed : Bool)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) (faultClosed : Bool) :=
  relayPayment a s { c.actor with link := claimItem closed (examinedLink c t) }
    (decisionReplay .contextual c closed) m w faultClosed

/-- 没有新结论时不增减原有证据效力。先前另证的因果仍可成立。 -/
theorem noNewResult (c : DecisionCase) (t : TrialReport) (a : Allocation)
    (b : Bool) (s : RelayReading) (m : FollowUp) (w : FactStatus) (k : Bool)
    (h : t.states = [] ∨ usableTrial t ≠ .established ∨ pairResult t.states = .undetermined) :
    examinedLink c t = decisionLink .contextual c ∧
    examinedPayment a c t b s m w k = decisionPayment a .contextual c b s m w k := by
  have v : trialFinding t = .undetermined := by
    unfold trialFinding
    split <;> rcases h with h | h | h <;> simp_all [pairResult]
  have z : examinedSwitch c.record t = switchSupport .contextual c.record := by
    simp [examinedSwitch, v]
  simp [examinedPayment, decisionPayment, decisionActor, examinedLink, decisionLink, z]

/-- 何时新试验第一次补足因果？原有认定必须待核，且需要实际采用、
新技术结论、与已有规则相容、传到最终决定及另证损失联系。 -/
theorem newLink (c : DecisionCase) (t : TrialReport) :
    (examinedLink c t = .established ∧ decisionLink .contextual c ≠ .established ↔
      c.actor.link = .undetermined ∧ switchSupport .contextual c.record ≠ .established ∧
      trialFinding t = .established ∧ actualUse .contextual c.record = .established ∧
      scoreCheck .contextual c.record = .established ∧ c.record.carried = .established ∧
      c.record.damageLink = .established) := by
  simp only [ne_eq, examinedLink, (findingBounds ..).1, (linkBounds ..).1,
    FactStatus.and_eq_established_iff, (examinedBounds ..).1]
  grind

theorem examinedBurdens (c : DecisionCase) (t : TrialReport) (b : Bool)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) :
    let common := c.afterFront = .established ∧ actualUse .contextual c.record = .established ∧
      c.wrong = .established ∧ c.actor.processor = .established ∧
      participation c.actor.own c.actor.relation = .established ∧
      c.actor.infringed = .established ∧ c.additional = .established ∧
      examinedLink c t = .established
    (examinedPayment .faultOnly c t b s m w true = .established ↔
      common ∧ ¬ (relayGap s m = .negated ∧ w = .established)) ∧
    (examinedPayment .separate c t b s m w true = .established ↔
      common ∧ relayGap s m = .established ∧ w = .established) := by
  simp only [examinedPayment, relayAtClose, (relayAllocation ..).1, relayProof, decisionReplay,
    usedOld, FactStatus.negated_or, FactStatus.established_and, (claimItemBounds ..).1, and_self]

/-- 拒绝协助后没有做成试验。即便过错已证，不能填补审结仍欠的采用或因果。 -/
theorem failedTrialLimit (c : DecisionCase) (t : TrialReport) (s : RelayReading)
    (m : FollowUp) (w : FactStatus) (k : Bool) (h : t.states = [])
    (missing : actualUse .contextual c.record ≠ .established ∨
      decisionLink .contextual c ≠ .established) :
    examinedPayment .faultOnly c t true s m w k = .negated ∧
    examinedPayment .separate c t true s m w k = .negated := by
  rw [(noNewResult c t .faultOnly true s m w k (.inl h)).2,
    (noNewResult c t .separate true s m w k (.inl h)).2]
  exact causalShortfall .contextual c s m w k missing

/-- 限同一处理者，且拒供导致不能查明的恰为其无过错抗辩所需的事实。
此对应关系须另证。审结仍未证明尽责，也没有证明遗漏时，两种分配分开。 -/
theorem lossOnCare (d : TestDemand) (a : AppraisalApplication.Facts) (r : SupplyReading)
    (c : DecisionCase) (t : TrialReport) (s : RelayReading) (m : FollowUp) (w : FactStatus)
    (loss : supplyLoss r true d a = .established)
    (same : a.factUnascertained = .established →
      careFinding (relayGap s m).not w true = .unresolved) :
    (examinedPayment .faultOnly c t true s m w true = .established ↔
      relayProof { c.actor with link := claimItem true (examinedLink c t) }
        (decisionReplay .contextual c true)) ∧
    examinedPayment .separate c t true s m w true = .negated := by
  have h := same (((supplyBounds ..).1.mp loss).1.2.2.2.1)
  constructor
  · rw [examinedPayment, (relayBounds ..).1]
    cases g : relayGap s m <;> cases w <;> simp_all [FactStatus.not, careFinding]
  · simp only [examinedPayment, relayPayment, h, provenOmission, FactStatus.and_negated]

/-- 原三行仍限首次处理。假设没有既存重算输出，后来才做独立试验。
纠错能否跨越阈值、能否复现、是否实际采用和原决定是否受影响分别撤换。 -/
def appraisalTest (f : Facts) : Prop :=
  let y := FactStatus.established
  let n := FactStatus.negated
  let u := FactStatus.undetermined
  let missing : DecisionFile := ⟨y, n, y, .withheld, ⟨y, y, n, n⟩, y, y, y, y⟩
  let x : ScoreRule := ⟨55, 5, 60⟩
  let z : ScoreRule := ⟨60, 5, 60⟩
  let t : TrialReport := ⟨[x], y, y, y, y, y⟩
  let q : ScoringProof := ⟨missing, missing, missing, y, x, y, y, y, y⟩
  let c : DecisionCase := ⟨⟨y, y, .independent, y, u⟩, q, y, y, y⟩
  let m : FollowUp := ⟨n, y, y, n, y, y, u, y, y⟩
  let pay := fun p v => examinedPayment .faultOnly { c with record := p } v true .riskBased m y true
  candidate .aligned f = y ∧ damages { f with noFaultShown := y } = u ∧
  decisionLink .contextual c = u ∧ pay q t = y ∧
  pay q { t with states := [] } = n ∧ pay q { t with covered := u } = n ∧
  pay q { t with states := [z] } = n ∧ pairResult [x, z] = u ∧
  pairResult [⟨54, 5, 60⟩] = u ∧ pay { q with used := u } t = n ∧
  pay { q with carried := n } t = n ∧ pay { q with damageLink := u } t = n ∧
  examinedPayment .separate c t true .riskBased m y true = n ∧
  examinedPayment .faultOnly c t true .riskBased { m with pursued := y } y true = u

theorem threeAppraisalTests :
    appraisalTest (row true false false) ∧ appraisalTest (row true false true) ∧
    appraisalTest (row true true true) := by
  constructor
  · unfold appraisalTest
    decide
  constructor <;> unfold appraisalTest <;> decide

/-! ### 旧模型灭失后，能否认定更正会改变当时的决定？

限同一当事人被指毁损本笔决定所用、可特定的历史电子文件。先查是否尚能复原，
再分开检验记录缺项、妨害审理、妨碍对方使用及损害因果。反事实报告从未生成。
本节的技术事实仅指其余条件相同，只纠正错项和相应派生项，评分会由拒绝变为通过。 -/

/-- 已知原分数、拒绝线和错项有正增量。两条规则都能解释原拒绝，
更正的结果却相反，当且仅当拒绝线为正且原分数严格高于它。 -/
def fitsDenial (score cut : Nat) (q : ScoreRule) : Prop :=
  q.base + q.extra = score ∧ q.cut = cut ∧ 0 < q.extra ∧ denies q true = true

theorem fitsDenialBounds (score cut : Nat) (q : ScoreRule) :
    fitsDenial score cut q ↔ q.base + q.extra = score ∧ q.cut = cut ∧
      q.base < score ∧ cut ≤ score := by
  simp only [fitsDenial, denies, decide_eq_true_eq, ite_true]
  omega

theorem ambiguousDenial (score cut : Nat) :
    (∃ x y, fitsDenial score cut x ∧ fitsDenial score cut y ∧
      switches x = true ∧ switches y = false) ↔ 0 < cut ∧ cut < score := by
  simp only [fitsDenial, (thresholdEffect ..).1, (thresholdEffect ..).2.1, denies,
    decide_eq_true_eq, ite_true]
  constructor
  · rintro ⟨x, y, hx, hy, h, k⟩
    omega
  · intro h
    refine ⟨⟨cut - 1, score + 1 - cut, cut⟩, ⟨cut, score - cut, cut⟩, ?_⟩
    dsimp
    omega

/-- 原件现已无法使用。复原包括从受托方、备份或可验证的等效重建取得同一版本。
另查该版本是否不可替代，以及若有它，其他输入、运行环境等是否足以完成鉴定。 -/
structure Recovery where
  unavailable : FactStatus
  courtCopy : FactStatus
  restorable : FactStatus
  indispensable : FactStatus
  otherwiseReady : FactStatus
  deriving Repr

def versionLost (l : LogLife) (r : Recovery) :=
  FactStatus.all [formed l, r.unavailable, r.courtCopy.not, r.restorable.not]

def lossPreventedTest (l : LogLife) (r : Recovery) :=
  ((versionLost l r).and r.indispensable).and r.otherwiseReady

theorem lossBounds (l : LogLife) (r : Recovery) :
    (versionLost l r = .established ↔ formed l = .established ∧
      r.unavailable = .established ∧ r.courtCopy = .negated ∧ r.restorable = .negated) ∧
    (versionLost l r = .negated ↔ formed l = .negated ∨
      r.unavailable = .negated ∨ r.courtCopy = .established ∨ r.restorable = .established) ∧
    (lossPreventedTest l r = .established ↔ versionLost l r = .established ∧
      r.indispensable = .established ∧ r.otherwiseReady = .established) ∧
    (lossPreventedTest l r = .negated ↔ versionLost l r = .negated ∨
      r.indispensable = .negated ∨ r.otherwiseReady = .negated) := by
  simp only [lossPreventedTest, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    and_assoc, or_assoc]
  simp [versionLost, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 本次仅要求提取已灭失的那份文件。即使把回应列为拒交，也无现成对象。
先前尚可调取时的拒交须另查。保管失当本身不填入第 31 条的拒供项。 -/
theorem missingAtRequest (d : TestDemand) (a : AppraisalApplication.Facts)
    (b : Bool) (r : SupplyReading) (step : d.step = .extract)
    (lost : d.file.existsAtRequest = .negated) :
    requestedInference d = .negated ∧ supplyLoss r b d a = .negated := by
  refine ⟨(requestedBounds d).2.2 lost, (supplyBounds r b d a).2.mpr ?_⟩
  have h : materialScope r d = .negated := by
    simp [materialScope, step, existingObject, lost, FactStatus.negated_and]
  simp [h]

/-- 保全到达的阶段均取毁损行为当时。后两项指对该人、该文件已生效的保全裁定，
并区分是否已实际采取措施。仅申请保全不等于已经裁定。 -/
inductive HoldStage where
  | none | applied | binding | secured | unknown
  deriving DecidableEq, Repr

def orderInForce : HoldStage → FactStatus
  | .none | .applied => .negated
  | .binding | .secured => .established
  | .unknown => .undetermined

structure VersionEvent where
  life : LogLife
  essential : FactStatus  -- 该部分是法定记录不可替代的内容
  timelyNotice : FactStatus  -- 毁损前已收到指明本笔决定和争议版本的异议
  canPreserve : FactStatus   -- 当时确能合法留存
  stage : HoldStage
  party : FactStatus      -- 对该人适用当事人规则
  documentary : FactStatus  -- 该电子文件适用书证规则，相关程序条件已核
  conduct : DocumentProduction.Conduct  -- 行为时的控制、持有、特定目的和毁损等

/-- 第 55 条第 2 项独立触发。只算第 56 条第 2 款下的提前中断。 -/
def versionGap (v : VersionEvent) :=
  (logGaps ⟨.negated, .established, .negated, .negated, .negated, .negated, .undetermined⟩
    v.essential v.life).2

theorem versionGapBounds (v : VersionEvent) :
    (versionGap v = .established ↔ v.essential = .established ∧
      ∃ y, y < 3 ∧ v.life = .made (some (y, false))) ∧
    (versionGap v = .negated ↔ v.essential = .negated ∨ v.life = .never ∨
      ∃ y b, 3 ≤ y ∧ v.life = .made (some (y, b))) := by
  unfold versionGap
  rw [(storageGap ..).1, (storageGap ..).2]
  have yes : ImpactAssessment.required.expected
      ⟨.negated, .established, .negated, .negated, .negated, .negated, .undetermined⟩ =
      .established := by decide
  simp [yes]

/-- 第 48 条第 2 款的认定权限。factClaim 只指对方主张以该文件证明的具体事实。
通知、法定保管期和保全裁定可以影响对目的的评价，均不直接代填目的。 -/
def versionPower (v : VersionEvent) :=
  (v.party.and v.documentary).and (destructionPower v.life v.conduct)

theorem versionPowerBounds (v : VersionEvent) :
    (versionPower v = .established ↔ v.party = .established ∧ v.documentary = .established ∧
      formed v.life = .established ∧ v.conduct.controls = .established ∧
      v.conduct.holds = .established ∧ v.conduct.obstructionPurpose = .established ∧
      (v.conduct.destroyed = .established ∨ v.conduct.otherActMakingUnusable = .established) ∧
      v.conduct.factClaim = .established) ∧
    (versionPower v = .negated ↔ v.party = .negated ∨ v.documentary = .negated ∨
      formed v.life = .negated ∨ v.conduct.controls = .negated ∨
      v.conduct.holds = .negated ∨ v.conduct.obstructionPurpose = .negated ∨
      (v.conduct.destroyed = .negated ∧ v.conduct.otherActMakingUnusable = .negated) ∨
      v.conduct.factClaim = .negated) := by
  simp only [versionPower, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (destructionConditions ..).1, (destructionConditions ..).2, and_assoc, or_assoc, true_and]

/-- 作为对照，假定收到具体异议后有能力留存而仍毁损，即可替代妨碍目的。
这是一项待检验的扩张假说，不能由第 113 条的文字直接推出。 -/
def noticeInsteadOfPurpose (v : VersionEvent) :=
  let expanded := v.conduct.obstructionPurpose.or (v.timelyNotice.and v.canPreserve)
  versionPower { v with conduct := { v.conduct with obstructionPurpose := expanded } }

theorem noticeOverreach (v : VersionEvent) :
    (noticeInsteadOfPurpose v = .established ∧ versionPower v ≠ .established) ↔
    v.party = .established ∧ v.documentary = .established ∧ formed v.life = .established ∧
    v.conduct.controls = .established ∧ v.conduct.holds = .established ∧
    (v.conduct.destroyed = .established ∨ v.conduct.otherActMakingUnusable = .established) ∧
    v.conduct.factClaim = .established ∧ v.timelyNotice = .established ∧
    v.canPreserve = .established ∧ v.conduct.obstructionPurpose ≠ .established := by
  simp only [noticeInsteadOfPurpose, ne_eq, (versionPowerBounds ..).1,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

open PreservationCoercionAndFees in
/-- 本次只核民诉法第 114 条第 1 款第 1 项中的毁灭重要证据妨碍审理，
以及第 6 项的拒不履行。其余行为另查。实际采取何种制裁仍由法院决定。 -/
def proceduralPower (v : VersionEvent) (key hindered refusedOrder : FactStatus) :=
  let destroyed := FactStatus.all [formed v.life, v.conduct.destroyed, key, hindered]
  let refused := (orderInForce v.stage).and refusedOrder
  (art114Model.expected ⟨(fun
    | .forgeOrDestroyKeyEvidence => destroyed
    | .refuseToPerformEffectiveJudgmentOrRuling => refused
    | _ => .negated), .undetermined, .undetermined⟩).fineOrDetentionPermitted

theorem proceduralBounds (v : VersionEvent) (k h o : FactStatus) :
    (proceduralPower v k h o = .established ↔
      (formed v.life = .established ∧ v.conduct.destroyed = .established ∧
        k = .established ∧ h = .established) ∨
      ((v.stage = .binding ∨ v.stage = .secured) ∧ o = .established)) ∧
    (proceduralPower v k h o = .negated ↔
      (formed v.life = .negated ∨ v.conduct.destroyed = .negated ∨
        k = .negated ∨ h = .negated) ∧
      (v.stage = .none ∨ v.stage = .applied ∨ o = .negated)) := by
  have aux (a b : FactStatus) :
      (PreservationCoercionAndFees.art114Model.expected
        ⟨(fun | .forgeOrDestroyKeyEvidence => a
              | .refuseToPerformEffectiveJudgmentOrRuling => b
              | _ => .negated), .undetermined, .undetermined⟩).fineOrDetentionPermitted =
        a.or b := by cases a <;> cases b <;> decide
  unfold proceduralPower
  dsimp only
  rw [aux]
  cases hs : v.stage <;> simp [orderInForce, FactStatus.all, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 损毁对象是历史电子文件。再问对方具体主张是否正是评分翻转，
该文件在本案能否证明它，以及法院结合反证是否实际采纳。 -/
structure VersionClaim where
  event : VersionEvent
  changeClaim : FactStatus
  probative : FactStatus
  adopted : FactStatus

def inferredChange (q : VersionClaim) :=
  FactStatus.all [versionPower q.event, q.changeClaim, q.probative, q.adopted]

theorem inferredBounds (q : VersionClaim) :
    (inferredChange q = .established ↔ versionPower q.event = .established ∧
      q.changeClaim = .established ∧ q.probative = .established ∧ q.adopted = .established) ∧
    (inferredChange q = .negated ↔ versionPower q.event = .negated ∨
      q.changeClaim = .negated ∨ q.probative = .negated ∨ q.adopted = .negated) := by
  simp [inferredChange, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 限无法补做鉴定的场景。先保留既有证据所作认定。仅在原有因果待核时，
用所认定的评分变化补足其中一环。不能覆盖已查明的相反因果结论，
与已校验规则抵触时也不能仅靠该推认补足。 -/
def versionLink (c : DecisionCase) (q : VersionClaim) :=
  completeFinding (decisionLink .contextual c)
    (FactStatus.all [actualUse .contextual c.record, inferredChange q,
      scoreCheck .contextual c.record, c.record.carried, c.record.damageLink])

theorem versionLinkBounds (c : DecisionCase) (q : VersionClaim) :
    (versionLink c q = .established ↔ decisionLink .contextual c = .established ∨
      decisionLink .contextual c = .undetermined ∧ actualUse .contextual c.record = .established ∧
      inferredChange q = .established ∧ scoreCheck .contextual c.record = .established ∧
      c.record.carried = .established ∧ c.record.damageLink = .established) ∧
    (versionLink c q = .negated ↔ c.actor.link = .negated) := by
  simp [versionLink, (findingBounds ..).1, (findingBounds ..).2.1, (linkBounds ..).2,
    FactStatus.all, FactStatus.and_eq_established_iff]

/-- 无法完成试验与无法证明事实有别。只在此项推认首次补足因果时列出全部条件。 -/
theorem inferenceAddsLink (c : DecisionCase) (q : VersionClaim) :
    (versionLink c q = .established ∧ decisionLink .contextual c ≠ .established) ↔
    c.actor.link = .undetermined ∧ switchSupport .contextual c.record ≠ .established ∧
    actualUse .contextual c.record = .established ∧ versionPower q.event = .established ∧
    q.changeClaim = .established ∧ q.probative = .established ∧ q.adopted = .established ∧
    scoreCheck .contextual c.record = .established ∧ c.record.carried = .established ∧
    c.record.damageLink = .established := by
  rw [(versionLinkBounds ..).1]
  simp only [decisionLink, (findingBounds ..).1, (findingBounds ..).2.2, (inferredBounds ..).1,
    ne_eq, FactStatus.and_eq_established_iff]
  grind

/-- 仍只分配本次处理的过错。审结时个人就具体损害及因果举证不足，
与审结时处理者未能证明自己没有过错，分别处理。 -/
def versionPayment (a : Allocation) (c : DecisionCase) (q : VersionClaim)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) :=
  relayPayment a s { c.actor with link := claimItem true (versionLink c q) }
    (decisionReplay .contextual c true) m w true

theorem versionBurdens (c : DecisionCase) (q : VersionClaim)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) :
    let common := c.afterFront = .established ∧ actualUse .contextual c.record = .established ∧
      c.wrong = .established ∧ c.actor.processor = .established ∧
      participation c.actor.own c.actor.relation = .established ∧
      c.actor.infringed = .established ∧ c.additional = .established ∧
      versionLink c q = .established
    (versionPayment .faultOnly c q s m w = .established ↔
      common ∧ ¬ (relayGap s m = .negated ∧ w = .established)) ∧
    (versionPayment .separate c q s m w = .established ↔
      common ∧ relayGap s m = .established ∧ w = .established) := by
  simp only [versionPayment, relayAtClose, (relayAllocation ..).1, relayProof, decisionReplay,
    usedOld, FactStatus.negated_or, FactStatus.established_and, (claimItemBounds ..).1, and_self]

/-- 第 48 条的权限何时通过本项事实认定第一次触发赔偿？未证明无过错
可以补足过错这一环，但不能补足未传到实际决定的变化或未证明的损失联系。 -/
theorem inferenceAddsPayment (c : DecisionCase) (q : VersionClaim)
    (s : RelayReading) (m : FollowUp) (w : FactStatus) :
    (versionPayment .faultOnly c q s m w = .established ∧
      decisionPayment .faultOnly .contextual c true s m w true ≠ .established) ↔
    c.afterFront = .established ∧ c.wrong = .established ∧ c.actor.processor = .established ∧
    participation c.actor.own c.actor.relation = .established ∧
    c.actor.infringed = .established ∧ c.additional = .established ∧
    ¬ (relayGap s m = .negated ∧ w = .established) ∧
    c.actor.link = .undetermined ∧ switchSupport .contextual c.record ≠ .established ∧
    actualUse .contextual c.record = .established ∧ versionPower q.event = .established ∧
    q.changeClaim = .established ∧ q.probative = .established ∧ q.adopted = .established ∧
    scoreCheck .contextual c.record = .established ∧ c.record.carried = .established ∧
    c.record.damageLink = .established := by
  have h := inferenceAddsLink c q
  rw [(versionBurdens ..).1, ne_eq, (decisionBurdens _ _ _ _ _ _ true).1]
  unfold decisionProof
  simp only [ne_eq] at *
  grind

theorem versionShortfall (c : DecisionCase) (q : VersionClaim)
    (s : RelayReading) (m : FollowUp) (w : FactStatus)
    (missing : actualUse .contextual c.record ≠ .established ∨
      c.additional = .negated ∨
      versionLink c q ≠ .established) :
    versionPayment .faultOnly c q s m w = .negated ∧
    versionPayment .separate c q s m w = .negated := by
  have h : versionPayment .faultOnly c q s m w = .negated := by
    rw [versionPayment, (relayBounds ..).2]
    simp only [decisionReplay, usedOld, FactStatus.negated_or,
      FactStatus.established_and, (claimItemBounds true _).2.2]
    grind
  refine ⟨h, ?_⟩
  change (versionPayment .faultOnly c q s m w).and
    (provenOmission (careFinding (relayGap s m).not w true)) = .negated
  exact (FactStatus.and_eq_negated_iff ..).mpr (.inl h)

/-- 一份确已形成、行为人控制且持有的电子文件被删除。对方已提出相应事实主张。
y 是保管中断时已满的周年数。预设该人能合法留存，未预设其妨碍目的。 -/
def removedVersion (y : Nat) (essential notice : FactStatus)
    (stage : HoldStage) (purpose : FactStatus) : VersionEvent :=
  ⟨.made (some (y, false)), essential, notice, .established, stage, .established,
    .established, ⟨.established, .negated, .undetermined, .negated, .established,
    purpose, .established, .negated, .established⟩⟩

def noCopy : Recovery :=
  ⟨.established, .negated, .negated, .established, .established⟩

/-- 四种情形都可以造成永久不能。能力、目的与曾否收到争议通知另核。 -/
theorem removedBounds (y : Nat) (e n p : FactStatus) (s : HoldStage) :
    let v := removedVersion y e n s p
    lossPreventedTest v.life noCopy = .established ∧
    lossPreventedTest v.life { noCopy with courtCopy := .established } = .negated ∧
    lossPreventedTest v.life { noCopy with restorable := .undetermined } = .undetermined ∧
    lossPreventedTest v.life { noCopy with otherwiseReady := .negated } = .negated ∧
    versionPower v = p := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 一、正常迭代。非必需记录，常规轮换，已查明没有妨碍目的、妨害审理或拒令。
反面检验：满三年后为妨碍使用而删除，仍可进入事实推认。 -/
theorem routineUpdate (y : Nat) :
    let v := removedVersion y .negated .negated .none .negated
    let late := removedVersion (y + 3) .established .negated .none .established
    versionGap v = .negated ∧ versionPower v = .negated ∧
    proceduralPower v .established .negated .negated = .negated ∧
    versionGap late = .negated ∧ versionPower late = .established := by
  refine ⟨(versionGapBounds _).2.mpr (.inl rfl), rfl, rfl, ?_, rfl⟩
  exact (versionGapBounds _).2.mpr (.inr (.inr ⟨y + 3, false, by omega, rfl⟩))

/-- 二、保存期限内删除必需的内容，记录缺项确定，推认权限仍随目的变化。 -/
theorem earlyRemoval (y : Nat) (h : y < 3) (p : FactStatus) :
    let v := removedVersion y .established .negated .none p
    versionGap v = .established ∧ versionPower v = p := by
  refine ⟨(versionGapBounds _).1.mpr ⟨rfl, y, h, rfl⟩, ?_⟩
  cases p <;> rfl

/-- 三、受通知且能保存，目的未明。若另有针对性清除指令证明目的，结论才变。 -/
theorem notifiedRemoval (y : Nat) :
    let v := removedVersion y .negated .established .none .undetermined
    versionPower v = .undetermined ∧ noticeInsteadOfPurpose v = .established ∧
    versionPower { v with canPreserve := .negated } = .undetermined ∧
    noticeInsteadOfPurpose { v with canPreserve := .negated } = .undetermined ∧
    versionPower (removedVersion y .negated .established .none .established) = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 四、已经保全后故意毁灭重要证据且妨碍审理。即便拒令未查明，
程序制裁权限仍成立。故意删除与以妨碍对方使用为目的须分别判断。 -/
theorem securedRemoval (y : Nat) (p : FactStatus) :
    let v := removedVersion y .negated .established .secured p
    versionPower v = p ∧ proceduralPower v .established .established .undetermined = .established ∧
    proceduralPower v .negated .negated .established = .established ∧
    proceduralPower { v with stage := .applied } .negated .negated .established = .negated ∧
    versionPower { v with party := .negated } = .negated := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 固定原拒绝、旧值实际采用和损失联系。无可用副本、无既有重算结果，
也没有新鉴定。四行仅改版本历史。末行再单独撤掉认定、传递、损失联系等条件。
同时保留以别的材料独立证明因果和校准后明确不改判的对照。 -/
theorem fourVersionOutcomes :
    let y := FactStatus.established
    let n := FactStatus.negated
    let u := FactStatus.undetermined
    let a := removedVersion 2 n n .none n
    let b := removedVersion 2 y n .none n
    let d := removedVersion 2 n y .none u
    let e := removedVersion 2 n y .secured y
    let q : VersionClaim := ⟨e, y, y, y⟩
    let unavailable : DecisionFile := ⟨y, n, n, .unclear, ⟨n, y, n, n⟩, y, y, n, n⟩
    let weight := { unavailable with
      existsAtRequest := y, control := y, response := .withheld, adopted := y, sufficient := y }
    let p : ScoringProof :=
      ⟨unavailable, unavailable, unavailable, y, ⟨55, 10, 60⟩, u, n, y, y⟩
    let c : DecisionCase := ⟨⟨y, y, .independent, y, u⟩, p, y, y, y⟩
    let m : FollowUp := ⟨n, y, y, n, y, y, u, y, y⟩
    let pay := fun x z => versionPayment .faultOnly x z .riskBased m y
    let check := fun r => pay { c with record := r } q
    let result := fun v => pay c { q with event := v }
    decisionLink .contextual c = u ∧
    result a = n ∧ result b = n ∧ result d = n ∧ result e = y ∧
    result (removedVersion 2 n y .none y) = y ∧
    pay c { q with changeClaim := n } = n ∧ pay c { q with probative := u } = n ∧
    pay c { q with adopted := n } = n ∧ check { p with used := u } = n ∧
    check { p with carried := n } = n ∧ check { p with damageLink := u } = n ∧
    check { p with weights := weight, calibrated := y, rule := ⟨60, 5, 60⟩ } = n ∧
    pay { c with additional := n } q = n ∧
    pay { c with actor := { c.actor with link := n } } q = n ∧
    pay { c with actor := { c.actor with link := y } } { q with event := a } = y ∧
    versionPayment .separate c q .riskBased m y = n ∧
    versionPayment .faultOnly c q .riskBased { m with pursued := y } y = u := by
  decide

end CnLaw.Findings.PublicInformationLiability
