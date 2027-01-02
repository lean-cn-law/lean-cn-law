import CnLaw.Semantics.Procedural.CivilProcedure.GeneralEvidenceRefusal
import CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence

/-!
# 保护算法证据时，哪一种负担下降？拒绝方案能说明什么？

诉中固定同一版本、输入及调用记录，另查后续鉴定和提交。下列比较是待复核假设。
民诉法第71、84条，民事证据规定第27、34、48、95、99条，民诉法解释第113条，
个保法第6、13、51条，数据安全法第27条。知产证据规定第13、26条限于相应案件。
版本、案例及变量含义见 docs/mapping/cross-department/protected-algorithm-proof.md。
-/

namespace CnLaw.Findings.ProtectedAlgorithmProof

open CnLaw CnLaw.Organization
open CnLaw.Semantics.CivilProcedure
open CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence

/-! 同一固定目标、同一计价单位、已查实的非负整数支出。无法估价不填零。
固定、停机和逐批处理算入保全，后续审计或鉴定另计。不折价出售保密或质证权利。 -/
structure Budget where
  setup : Nat
  downtime : Nat
  unit : Nat
  later : Nat

def fixed (b : Budget) (n : Nat) := b.setup + b.downtime + b.unit * n
def total (b : Budget) (n : Nat) := fixed b n + b.later

/-- 设置与停机合计不降、单位成本不升时，比较增加的固定支出与节省的逐批成本。 -/
theorem breakEven (b p : Budget) (n : Nat)
    (h : b.setup + b.downtime ≤ p.setup + p.downtime) (k : p.unit ≤ b.unit) :
    let extra := p.setup + p.downtime - (b.setup + b.downtime)
    let saved := (b.unit - p.unit) * n
    (fixed p n < fixed b n ↔ extra < saved) ∧
    (fixed p n = fixed b n ↔ extra = saved) ∧
    (fixed b n < fixed p n ↔ saved < extra) := by
  have hmul := Nat.mul_le_mul_right n k
  simp only [fixed, Nat.sub_mul]
  omega

theorem reversal (b p : Budget) (n : Nat) (h : fixed p n < fixed b n) :
    (total b n < total p n ↔ fixed b n - fixed p n + b.later < p.later) ∧
    (total b n = total p n ↔ fixed b n - fixed p n + b.later = p.later) ∧
    (total p n < total b n ↔ p.later < fixed b n - fixed p n + b.later) := by
  unfold total
  omega

/-- 按保密裁定限制用途、限定字段与人员、隔离环境鉴定。仅为假设报价。 -/
def ordinary : Budget := ⟨1, 1, 4, 8⟩
def order : Budget := ⟨5, 1, 4, 2⟩
def limited : Budget := ⟨10, 2, 2, 22⟩
def isolated : Budget := ⟨16, 4, 1, 30⟩

theorem threeSchedules (n : Nat) :
    fixed order n = fixed ordinary n + 4 ∧ total order n + 2 = total ordinary n ∧
    (fixed limited n < fixed ordinary n ↔ 5 < n) ∧
    (fixed limited n = fixed ordinary n ↔ n = 5) ∧
    (total limited n < total ordinary n ↔ 12 < n) ∧
    (total limited n = total ordinary n ↔ n = 12) ∧
    (fixed isolated n < fixed ordinary n ↔ 6 < n) ∧
    (fixed isolated n = fixed ordinary n ↔ n = 6) ∧
    (total isolated n < total ordinary n ↔ 13 < n) ∧
    total isolated n ≠ total ordinary n := by
  simp only [fixed, total, order, ordinary, limited, isolated]
  omega

/-- 同样多花四单位设置成本，避免超过四单位的原停机损失才节省保全开支。 -/
theorem orderAvoidingShutdown (n d : Nat) :
    (fixed order n < fixed { ordinary with downtime := 1 + d } n ↔ 4 < d) ∧
    (fixed order n = fixed { ordinary with downtime := 1 + d } n ↔ 4 = d) := by
  simp only [fixed, order, ordinary]
  omega

/-! 两个均能固定证据、通过初步适法审查的选项。比较各自对持有人、个人的影响次序。
数字仅表示同一维度内的顺序，不把两种影响相加。 -/
structure Impact where
  holder : Nat
  person : Nat

def noWorse (x y : Impact) : Prop := x.holder ≤ y.holder ∧ x.person ≤ y.person

theorem noCommonMinimum (x y : Impact) :
    ¬ (noWorse x y ∨ noWorse y x) ↔
      (x.holder < y.holder ∧ y.person < x.person) ∨
      (y.holder < x.holder ∧ x.person < y.person) := by
  unfold noWorse
  omega

/-- 两个目标分离时，第三项若要同时最小，必须分别达到两个低点或更低。 -/
theorem thirdOption (x y z : Impact) (h : x.holder < y.holder) (k : y.person < x.person) :
    ((noWorse x y ∧ noWorse x z) ∨ (noWorse y x ∧ noWorse y z) ∨
      (noWorse z x ∧ noWorse z y)) ↔ z.holder ≤ x.holder ∧ z.person ≤ y.person := by
  unfold noWorse
  omega

/-! 不把可申请保全等同于法院已决定采取某种措施。审查同一套可实施的安排。
三项防护仅就本案实际需要审查，不涉及的风险经查排除后视为已满足。
允许另行组合方案，但须对组合整体重新核实，不能拼接互斥方案的有利事实。 -/
inductive Mode where
  | undertaking (boundBeforeAccess purposeRestricted : FactStatus)
  | restricted (approvedRecipients essentialFieldsKept : FactStatus)
  | enclave (environmentVerified resultsReviewable : FactStatus)

def implemented : Mode → FactStatus
  | .undertaking bound purpose => bound.and purpose
  | .restricted access fields => access.and fields
  | .enclave room results => room.and results

structure Plan where
  mode : Mode
  lawfulScope : FactStatus
  reliableCapture : FactStatus
  feasible : FactStatus
  canContest : FactStatus
  secret : FactStatus
  security : FactStatus
  personal : FactStatus

def checks (p : Plan) := [implemented p.mode, p.lawfulScope, p.reliableCapture,
  p.feasible, p.canContest, p.secret, p.security, p.personal]

def suitable (p : Plan) := FactStatus.all (checks p)

theorem planBounds (p : Plan) :
    (suitable p = .established ↔ ∀ s ∈ checks p, s = .established) ∧
    (suitable p = .negated ↔ ∃ s ∈ checks p, s = .negated) ∧
    (suitable p = .undetermined ↔
      (∀ s ∈ checks p, s ≠ .negated) ∧ ∃ s ∈ checks p, s = .undetermined) :=
  ⟨FactStatus.all_eq_established_iff _, FactStatus.all_eq_negated_iff _,
    FactStatus.all_eq_undetermined_iff _⟩

theorem requiredTogether (p : Plan) :
    (suitable p = .established ↔ implemented p.mode = .established ∧
      p.lawfulScope = .established ∧ p.reliableCapture = .established ∧
      p.feasible = .established ∧ p.canContest = .established ∧
      p.secret = .established ∧ p.security = .established ∧ p.personal = .established) ∧
    (suitable p = .negated ↔ implemented p.mode = .negated ∨
      p.lawfulScope = .negated ∨ p.reliableCapture = .negated ∨
      p.feasible = .negated ∨ p.canContest = .negated ∨
      p.secret = .negated ∨ p.security = .negated ∨ p.personal = .negated) := by
  simp [suitable, checks, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

def cheaperCandidate (f : Art84Facts) (p : Plan) (b a : Budget) (n : Nat) :=
  FactStatus.all [(art84Model.expected f).inLitigationPreservationEligible, suitable p,
    .ofBool (decide (fixed a n < fixed b n))]

theorem cheaperCandidateIff (f : Art84Facts) (p : Plan) (b a : Budget) (n : Nat) :
    (cheaperCandidate f p b a n = .established ↔
      (f.evidenceMayBeLost = .established ∨ f.evidenceHardToObtainLater = .established) ∧
      f.inLitigationStage = .established ∧ f.partyAppliedOrCourtExOfficio = .established ∧
      suitable p = .established ∧ fixed a n < fixed b n) ∧
    (cheaperCandidate f p b a n = .negated ↔
      (f.evidenceMayBeLost = .negated ∧ f.evidenceHardToObtainLater = .negated) ∨
      f.inLitigationStage = .negated ∨ f.partyAppliedOrCourtExOfficio = .negated ∨
      suitable p = .negated ∨ fixed b n ≤ fixed a n) := by
  simp [cheaperCandidate, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, (art84_evidence_preservation_iff f).1,
    (art84_evidence_preservation_iff f).2.1, and_assoc, or_assoc, Nat.not_lt]

/-- 第71条。保证不公开与实际进行质证是两个审查结果。 -/
theorem noPublicDisplay (f : Art71Facts) (hp : f.shownInPublicHearing = .negated)
    (hq : f.crossExaminedByParties = .negated) :
    (art71Model.expected f).confidentialityCompliant = .established ∧
    (art71Model.expected f).crossExaminationCompliant = .negated := by
  simp [art71Model, LegalModel.withExpected, hp, hq, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 这一步只核对单项拒绝。已释明且可在期限内使用的同一方案，才足以检验
“没有任何可行保护途径”这一具体解释。有效替代和其他正当理由还要另查。 -/
structure Offer where
  plan : Plan
  explained : FactStatus
  inTime : FactStatus
  declined : FactStatus

def refusedOption (o : Offer) :=
  FactStatus.all [suitable o.plan, o.explained, o.inTime, o.declined]

def probe (offers : List Offer) := FactStatus.any (offers.map refusedOption)

theorem probeBounds (xs : List Offer) :
    (probe xs = .established ↔ ∃ o ∈ xs, suitable o.plan = .established ∧
      o.explained = .established ∧ o.inTime = .established ∧ o.declined = .established) ∧
    (probe xs = .negated ↔ ∀ o ∈ xs, suitable o.plan = .negated ∨
      o.explained = .negated ∨ o.inTime = .negated ∨ o.declined = .negated) ∧
    (probe xs = .undetermined ↔ (∀ o ∈ xs, refusedOption o ≠ .established) ∧
      ∃ o ∈ xs, refusedOption o = .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [probe, FactStatus.any_eq_established_iff, refusedOption, FactStatus.all,
      FactStatus.and_eq_established_iff]
  · simp [probe, FactStatus.any_eq_negated_iff, refusedOption, FactStatus.all,
      FactStatus.and_eq_negated_iff]
  · simp [probe, FactStatus.any_eq_undetermined_iff]

/-- 被检验的具体解释：没有及时说明且切实可用的保护途径。
只对提交给法院的选项清单求值，空清单不说明现实中别无办法。 -/
def noRoute (xs : List Offer) :=
  (FactStatus.any (xs.map fun o =>
    FactStatus.all [suitable o.plan, o.explained, o.inTime])).not

theorem routeRebuttal (xs : List Offer) :
    (noRoute xs = .negated ↔ ∃ o ∈ xs, suitable o.plan = .established ∧
      o.explained = .established ∧ o.inTime = .established) ∧
    (noRoute xs = .established ↔ ∀ o ∈ xs, suitable o.plan = .negated ∨
      o.explained = .negated ∨ o.inTime = .negated) := by
  simp [noRoute, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.any_eq_established_iff, FactStatus.any_eq_negated_iff, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 反驳“没有保护途径”并不需要证明拒绝。反过来也不能从可用推出拒绝。 -/
theorem refusalAddsConduct (xs : List Offer) (h : probe xs = .established) :
    noRoute xs = .negated := by
  obtain ⟨o,mem,p,e,t,_⟩ := (probeBounds xs).1.mp h
  exact (routeRebuttal xs).1.mpr ⟨o,mem,p,e,t⟩

/-- 对照假说。把拒绝任一合适安排直接视为目的已证，会在哪些输入改变第48条结果？
同一主体、特定既有电子文件和争点，适用书证规则，无特别规定。
控制分别按请求提交和实施毁损行为时取值。第95条与第48条第二款各查其主张。 -/
structure Record where
  submission : GeneralEvidenceRefusal.Facts
  controlAtAct : FactStatus
  held : FactStatus
  destroyed : FactStatus
  otherwiseDisabled : FactStatus
  factClaim : FactStatus
  purpose : FactStatus

def content (r : Record) := GeneralEvidenceRefusal.generalInference.expected r.submission

def fact (r : Record) (motive : FactStatus) :=
  (DocumentProduction.inference.expected
    ⟨r.controlAtAct, .undetermined, .undetermined, .undetermined,
     r.held, motive, r.destroyed, r.otherwiseDisabled, r.factClaim⟩).2

def shortcut (r : Record) (xs : List Offer) := fact r (r.purpose.or (probe xs))

theorem contentBounds (r : Record) :
    (content r = .established ↔ r.submission.control = .established ∧
      r.submission.refusal = .established ∧ r.submission.goodCause = .negated ∧
      r.submission.burden = .established ∧ r.submission.adverseClaim = .established) ∧
    (content r = .negated ↔ r.submission.control = .negated ∨
      r.submission.refusal = .negated ∨ r.submission.goodCause = .established ∨
      r.submission.burden = .negated ∨ r.submission.adverseClaim = .negated) := by
  simp [content, GeneralEvidenceRefusal.generalInference, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem factBounds (r : Record) (m : FactStatus) :
    (fact r m = .established ↔ r.controlAtAct = .established ∧
      r.held = .established ∧ m = .established ∧
      (r.destroyed = .established ∨ r.otherwiseDisabled = .established) ∧
      r.factClaim = .established) ∧
    (fact r m = .negated ↔ r.controlAtAct = .negated ∨
      r.held = .negated ∨ m = .negated ∨
      (r.destroyed = .negated ∧ r.otherwiseDisabled = .negated) ∨
      r.factClaim = .negated) := by
  simp [fact, DocumentProduction.inference, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 额外产生肯定推认权限的完整输入域。包括目的待核与已有反证两种情况。 -/
theorem overreach (r : Record) (xs : List Offer) :
    (shortcut r xs = .established ∧ fact r r.purpose ≠ .established) ↔
      probe xs = .established ∧ r.purpose ≠ .established ∧
      r.controlAtAct = .established ∧ r.held = .established ∧
      (r.destroyed = .established ∨ r.otherwiseDisabled = .established) ∧
      r.factClaim = .established := by
  simp only [shortcut, (factBounds _ _).1, FactStatus.or_eq_established_iff, Ne]
  constructor
  · rintro ⟨⟨c,h,m,d,a⟩,no⟩
    have q : r.purpose ≠ .established := fun e => no ⟨c,h,e,d,a⟩
    exact ⟨m.resolve_left q, q, c, h, d, a⟩
  · rintro ⟨o,q,c,h,d,a⟩
    exact ⟨⟨c,h,.inr o,d,a⟩, fun v => q v.2.2.1⟩

/-- 只检验知产证据规定第13条的“拒不配合”分支，另有妨害行为的另查。
末项指该拒绝所致，保全失败的时间顺序本身不足。 -/
def ipRefusal (ip noCause refusal causedFailure : FactStatus) :=
  FactStatus.all [ip, noCause, refusal, causedFailure]

theorem ipBounds (ip u r f : FactStatus) :
    (ipRefusal ip u r f = .established ↔ ip = .established ∧ u = .established ∧
      r = .established ∧ f = .established) ∧
    (ipRefusal ip u r f = .negated ↔ ip = .negated ∨ u = .negated ∨
      r = .negated ∨ f = .negated) := by
  simp [ipRefusal, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-! 下列为构造例，均非裁判事实。 -/
def protectedPlan (m : Mode) : Plan :=
  ⟨m, .established, .established, .established, .established,
    .established, .established, .established⟩

def decline (p : Plan) : Offer := ⟨p, .established, .established, .established⟩
def bindUse := protectedPlan (.undertaking .established .established)
def narrow := protectedPlan (.restricted .established .established)
def lab := protectedPlan (.enclave .established .established)

theorem routeChecks (a b : FactStatus) :
    suitable (protectedPlan (.undertaking a b)) = a.and b ∧
    suitable (protectedPlan (.restricted a b)) = a.and b ∧
    suitable (protectedPlan (.enclave a b)) = a.and b := by
  cases a <;> cases b <;> decide

theorem threeRefusals :
    probe [decline bindUse] = .established ∧
    probe [decline narrow] = .established ∧
    probe [decline lab] = .established ∧
    probe [decline { bindUse with security := .undetermined }] = .undetermined ∧
    probe [decline { narrow with personal := .negated }] = .negated ∧
    probe [decline { lab with canContest := .negated }] = .negated ∧
    probe [decline { lab with secret := .negated }] = .negated ∧
    probe [] = .negated := by decide

/-- 分别有应对每一项风险的安排，未必有一套能同时应对三项。 -/
def separate := [decline { bindUse with security := .negated },
  decline { narrow with personal := .negated }, decline { lab with secret := .negated }]

theorem cannotPool :
    (∃ o ∈ separate, o.plan.secret = .established) ∧
    (∃ o ∈ separate, o.plan.security = .established) ∧
    (∃ o ∈ separate, o.plan.personal = .established) ∧
    probe separate = .negated ∧ probe (decline lab :: separate) = .established := by
  refine ⟨⟨_, List.Mem.head _, rfl⟩, ⟨_, List.Mem.tail _ (.head _), rfl⟩,
    ⟨_, List.Mem.head _, rfl⟩, ?_⟩
  decide

def withheld (m d : FactStatus) : Record :=
  ⟨⟨.established, .established, .negated, .established, .established⟩,
   .established, .established, d, .negated, .established, m⟩

theorem sameConduct (m : FactStatus) (xs : List Offer) (h : probe xs = .established) :
    content (withheld m .established) = .established ∧
    fact (withheld m .established) m = m ∧
    shortcut (withheld m .established) xs = .established ∧
    shortcut (withheld m .negated) xs = .negated := by
  unfold shortcut
  rw [h]
  cases m <;> decide

/-- 同意通过另一有效途径提交，或独立正当理由未查清。 -/
theorem otherResponses :
    let r := withheld .undetermined .negated
    probe [decline bindUse, { decline lab with declined := .negated }] = .established ∧
    content { r with submission := { r.submission with refusal := .negated } } = .negated ∧
    content { r with submission := { r.submission with goodCause := .undetermined } } =
      .undetermined ∧
    ipRefusal .established .established .established .negated = .negated ∧
    ipRefusal .established .established .established .established = .established := by
  decide

/-- 同样排除无路可走的解释。是接受、拒绝、还是尚未表态，须由独立证据区分。 -/
theorem availableButNotRefused (x : FactStatus) :
    let o : Offer := { decline narrow with declined := x }
    noRoute [o] = .negated ∧ probe [o] = x := by
  cases x <;> decide

/-- 各项不利后果的许可不相互代替。同一当事人先拒交，后续是否毁损另查。 -/
theorem contentsWithoutDestruction :
    let r := withheld .undetermined .negated
    content r = .established ∧ fact r r.purpose = .negated ∧
    ipRefusal .negated .established .established .established = .negated := by decide

theorem destructionWithoutRefusal :
    let r := withheld .established .established
    let t := { r with submission := { r.submission with refusal := .negated } }
    content t = .negated ∧ fact t t.purpose = .established ∧ probe [] = .negated := by decide

/-- 同一诉中情形，两套可行安排均减少保全支出，但没有共同最小的影响排序。
可行性只指能实施、能承载争点，最终的选择与比例审查尚未完成。 -/
theorem crossedPlans :
    let f : Art84Facts := ⟨.established, .undetermined, .established, .established,
      .negated, .negated, .negated, .negated, .negated⟩
    let x : Impact := ⟨1, 3⟩
    let y : Impact := ⟨2, 1⟩
    cheaperCandidate f narrow ordinary limited 10 = .established ∧
    cheaperCandidate f lab ordinary isolated 10 = .established ∧
    (fixed ordinary 10, fixed limited 10, fixed isolated 10, fixed order 10) = (42,32,30,46) ∧
    (total ordinary 10, total limited 10, total isolated 10, total order 10) = (50,54,60,48) ∧
    ¬ (noWorse x y ∨ noWorse y x) ∧ noWorse ⟨1,1⟩ x ∧ noWorse ⟨1,1⟩ y := by
  unfold noWorse
  decide

/-- 便宜不能补足任一实质缺口。未查明不等于已否定。 -/
theorem cheapYetUnusable (f : Art84Facts) (h :
    (art84Model.expected f).inLitigationPreservationEligible = .established) :
    cheaperCandidate f { narrow with reliableCapture := .negated } ordinary limited 10 =
      .negated ∧
    cheaperCandidate f { lab with canContest := .negated } ordinary isolated 10 =
      .negated ∧
    cheaperCandidate f { lab with lawfulScope := .undetermined } ordinary isolated 10 =
      .undetermined := by
  unfold cheaperCandidate
  rw [h]
  decide

/-- 三种安排全拒，目的仍可能待核。有额外证据证明目的时，权限结论才改变。 -/
theorem allDeclined :
    let xs := [decline bindUse, decline narrow, decline lab]
    let r := withheld .undetermined .established
    probe xs = .established ∧ noRoute xs = .negated ∧
    fact r r.purpose = .undetermined ∧ shortcut r xs = .established ∧
    fact r .established = .established ∧ fact r .negated = .negated := by decide

/-- 毁损后已无控制。后来的提取失败不抹去行为时控制，也不等同于该次拒交。 -/
theorem lostControl :
    let r := withheld .established .established
    let t := { r with submission := { r.submission with
      control := .negated, refusal := .negated, goodCause := .undetermined } }
    content t = .negated ∧ fact t t.purpose = .established ∧
    fact { t with controlAtAct := .undetermined } t.purpose = .undetermined := by decide

end CnLaw.Findings.ProtectedAlgorithmProof
