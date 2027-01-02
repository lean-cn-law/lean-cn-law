import CnLaw.Semantics.Procedural.CivilProcedure.ElectronicData
import CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence

/-!
# 受限核验能证明什么

待人工复核的解释对照。固定同一保全对象、目的、争点和接收人，先检验输出能否区分有关情形，
再查形成过程、异议渠道和第三人保护。保全前比较备选措施，事后另查实际质证。
数值、信息上限与核验条件均为研究假设。法源、案例与适用边界见
docs/mapping/cross-department/minimal-evidence-verification.md。
-/

namespace CnLaw.Findings.MinimalEvidenceVerification

open CnLaw.Organization CnLaw.Semantics
open CnLaw.Semantics.Procedural.CivilProcedurePart1.Evidence

/-- 观察值相同的两段历史，对待证问题必须有相同答案。 -/
def Determines {H A B : Type} (view : H → A) (question : H → B) : Prop :=
  ∀ x y, view x = view y → question x = question y

/-- 若接收人至多能区分 cap 所区分的情形，可行的中间输出存在当且仅当上限本身足够。
这里只证明信息量条件，不构造取证技术，也不授权处理。 -/
theorem disclosure_possible_iff {H A B : Type} (cap : H → A) (q : H → B) :
    (∃ v : H → B, Determines v q ∧ Determines cap v) ↔ Determines cap q := by
  constructor
  · rintro ⟨v, hv, hc⟩ x y h
    exact hv x y (hc x y h)
  · exact fun h => ⟨q, fun _ _ e => e, h⟩

/-- 假想决策。争议项加五分，与案外人的标记无关。 -/
structure History where
  base : Nat
  disputed : Bool
  peer : Bool

def score (h : History) := h.base + if h.disputed then 5 else 0
def passed (h : History) := decide (60 ≤ score h)
def changed (h : History) := passed h && decide (h.base < 60)

theorem changed_iff (h : History) :
    changed h = true ↔ h.disputed = true ∧ 55 ≤ h.base ∧ h.base < 60 := by
  rcases h with ⟨b, d, p⟩
  cases d <;> simp [changed, passed, score] <;> omega

/-- 即使精确分数相同，去除争议项能否改变结果仍然可不同。 -/
theorem score_insufficient : ¬ Determines score changed := by
  intro h
  have he := h ⟨57, true, false⟩ ⟨62, false, false⟩ rfl
  contradiction

/-- 均返回是否通过，另可返回反事实差异或案外人标记。 -/
structure Scope where
  difference : Bool
  peer : Bool
  deriving DecidableEq, Repr

def report (s : Scope) (h : History) :=
  (passed h, s.difference && changed h, s.peer && h.peer)

/-- 全称检验披露之间的信息关系。必要性由两对不可区分的历史分别给出。 -/
theorem report_iff (s t : Scope) :
    Determines (report s) (report t) ↔
      (t.difference = true → s.difference = true) ∧ (t.peer = true → s.peer = true) := by
  constructor
  · intro h
    constructor
    · intro ht
      cases hs : s.difference <;> try rfl
      have he := h ⟨57, true, false⟩ ⟨62, false, false⟩ (by simp [report, hs, passed, score])
      simp [report, ht, changed, passed, score] at he
    · intro ht
      cases hs : s.peer <;> try rfl
      have he := h ⟨62, false, false⟩ ⟨62, false, true⟩ (by simp [report, hs, passed, score, changed])
      simp [report, ht] at he
  · rintro ⟨hd, hp⟩ x y e
    simp only [report, Prod.mk.injEq] at e ⊢
    refine ⟨e.1, ?_, ?_⟩
    · cases h : t.difference
      · rfl
      · simpa [hd h] using e.2.1
    · cases h : t.peer
      · rfl
      · simpa [hp h] using e.2.2

/-- 本例的严格上限只允许传出回答争点所需的信息。 -/
def issue (wide : Bool) := report ⟨wide, false⟩
def sufficient (s : Scope) (wide : Bool) := !wide || s.difference
def restrained (s : Scope) (wide : Bool) := !s.peer && (!s.difference || wide)

theorem scope_tests (s : Scope) (w : Bool) :
    (sufficient s w = true ↔ Determines (report s) (issue w)) ∧
    (restrained s w = true ↔ Determines (issue w) (report s)) := by
  rcases s with ⟨d, p⟩
  cases d <;> cases p <;> cases w <;> simp [issue, report_iff, sufficient, restrained]

theorem exact_scope (s : Scope) (w : Bool) :
    sufficient s w = true ∧ restrained s w = true ↔ s = ⟨w, false⟩ := by
  rcases s with ⟨d, p⟩
  cases d <;> cases p <;> cases w <;> decide

/-- 若争点改为与他人竞争名额，原信息上限可能根本无解。 -/
def wins (h : History) := passed h && !h.peer

theorem ranking_needs_review {A : Type} (w : Bool) :
    ¬ ∃ v : History → A, Determines v wins ∧ Determines (issue w) v := by
  rintro ⟨v, hv, hc⟩
  have he := hv ⟨62, false, false⟩ ⟨62, false, true⟩ (hc _ _ rfl)
  contradiction

/-- 两次答复可以合起来识别案外人。设统计范围内只有当事人与另一人。 -/
def count (h : History) := h.disputed.toNat + h.peer.toNat

theorem combined_queries :
    ¬ Determines count History.peer ∧ ¬ Determines History.disputed History.peer ∧
    Determines (fun h => (count h, h.disputed)) History.peer := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have e := h ⟨62, true, false⟩ ⟨62, false, true⟩ rfl
    contradiction
  · have e := h ⟨62, true, false⟩ ⟨62, true, true⟩ rfl
    contradiction
  · rintro ⟨_, d, p⟩ ⟨_, d', p'⟩ e
    cases d <;> cases d' <;> cases p <;> cases p' <;> simp_all [count]

/-- 当事人提交直接打印件，分数内容已经公证且无足以推翻的反证。 -/
def certifiedScore (h : History) :=
  (score h, ElectronicData.assess (.printout true) {} true .absentOrInsufficient)

theorem authentic_score_still_insufficient :
    (∀ h, (certifiedScore h).2 = (true, .mustConfirm)) ∧
    ¬ Determines certifiedScore changed := by
  refine ⟨fun _ => rfl, fun hc => score_insufficient ?_⟩
  intro x y eq
  exact hc x y (by simp [certifiedScore, eq])

/-- 执行后核验。每条路径有两项需从外部证据查明的事实。 -/
inductive Method where
  | localQuery (snapshot queryLog : FactStatus)
  | trustedEnvironment (configuration inputOutputLink : FactStatus)
  | verifiedResult (verification statementMatches : FactStatus)
  deriving Repr

def Method.check : Method → FactStatus
  | .localQuery snapshot queryLog => snapshot.and queryLog
  | .trustedEnvironment configuration inputOutputLink => configuration.and inputOutputLink
  | .verifiedResult verification statementMatches => verification.and statementMatches

/-- 法院实际取得的单项材料。第23条复制件路径须明确原始载体确有困难并记明来源和制作经过。 -/
inductive Medium where
  | original
  | copy (difficulty originAndProcess : FactStatus)
  | missing
  | unknown

def Medium.check : Medium → FactStatus
  | .original => .established
  | .copy difficulty originAndProcess => difficulty.and originAndProcess
  | .missing => .negated
  | .unknown => .undetermined

/-- 仅查所列程序要件。第27条保全笔录独立于第23条的载体要求。 -/
inductive Source where
  | preserved (medium : Medium) (preservationRecord : FactStatus)
  | investigated (medium : Medium)
  | partySubmission (form : ElectronicData.Form)

def Source.check : Source → FactStatus
  | .preserved m record => m.check.and record
  | .investigated m => m.check
  | .partySubmission form => .ofBool (ElectronicData.meetsOriginal form)

/-- 直接检查指当事人接触底层材料。受限复核须能反馈异议。
鉴定路径另查第34条鉴定材料质证，不能用技术人员内部复核替代。 -/
inductive Review where
  | direct (access : FactStatus)
  | supervised (response : FactStatus)
  | appraisal (materialsExamined reportChallenge : FactStatus)

def Review.check (m : Method) : Review → FactStatus
  | .direct access => match m with
    | .verifiedResult .. => .negated
    | _ => access
  | .supervised response => response
  | .appraisal materialsExamined reportChallenge => materialsExamined.and reportChallenge

/-- 事后查明的事实。技术核验、当事人异议、案外人保护与报告的额外限制分列。 -/
structure Execution where
  method : Method
  scope : Scope
  source : Source
  historicalInputsAndVersion : FactStatus
  integrityReview : FactStatus
  basisExplained : FactStatus
  objectionsPossible : FactStatus
  review : Review
  lawfulProcessing : FactStatus
  necessaryCollection : FactStatus
  accessAndRetention : FactStatus
  residualRiskControlled : FactStatus

def trace (p : Execution) := FactStatus.all
  [p.source.check, p.method.check, p.historicalInputsAndVersion, p.integrityReview]

def contest (p : Execution) (w : Bool) := FactStatus.all
  [.ofBool (sufficient p.scope w), p.basisExplained, p.objectionsPossible, p.review.check p.method]

def thirdPartyProtection (p : Execution) := FactStatus.all
  [.ofBool (!p.scope.peer), p.lawfulProcessing, p.necessaryCollection,
    p.accessAndRetention, p.residualRiskControlled]

/-- 本人差异信息的额外限制仅是本例的披露假设。 -/
def withinCap (s : Scope) (w : Bool) := !s.difference || w

def reviewed (p : Execution) (w : Bool) (h : Art71Facts) :=
  let r := art71Model.expected h
  FactStatus.all [trace p, contest p w, thirdPartyProtection p, .ofBool (withinCap p.scope w),
    r.crossExaminationCompliant, r.confidentialityCompliant]

theorem reviewed_iff (p : Execution) (w : Bool) (h : Art71Facts) :
    reviewed p w h = .established ↔
      trace p = .established ∧ contest p w = .established ∧
      thirdPartyProtection p = .established ∧ withinCap p.scope w = true ∧
      (h.presentedInCourt = .established ∧ h.crossExaminedByParties = .established) ∧
      ((∀ c, h.involvesConfidential c = .negated) ∨ h.shownInPublicHearing = .negated) := by
  have a := art71_cross_examination_and_secrecy_iff h
  simp [reviewed, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, a.1, a.2.2.1]

theorem reviewed_scope (p : Execution) (w : Bool) (h : Art71Facts)
    (ok : reviewed p w h = .established) : p.scope = ⟨w, false⟩ := by
  obtain ⟨_, c, r, limit, _⟩ := (reviewed_iff p w h).mp ok
  simp only [contest, thirdPartyProtection, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff] at c r
  apply (exact_scope p.scope w).mp
  refine ⟨c.1, ?_⟩
  unfold restrained
  rw [Bool.and_eq_true]
  exact ⟨r.1, limit⟩

/-- 在本例的名额规则下，已知通过却未胜出，即可从裁判结果反推他人状态。 -/
theorem outcome_reveals_peer (h : History) (a : passed h = true) (b : wins h = false) :
    h.peer = true := by
  simpa [wins, a] using b

/-! ## 诉中保全的事前比较 -/

/-- 由卷宗核定的标识。保全对象包含时点及版本，接收人包含访问权限。
标识未查清时应先查明，不能以共同默认编号代替。 -/
structure ComparisonKey where
  evidence : Nat
  purpose : Nat
  audience : Nat
  deriving DecidableEq, Repr

/-- 选用何种技术与是否要求新工作是两个问题。后两种工作另查具体授权。 -/
inductive Task where
  | existing
  | rerun (authority : FactStatus)
  | buildEnvironment (authority : FactStatus)

def Task.additional : Task → FactStatus
  | .existing => .established
  | .rerun a | .buildEnvironment a => a

/-- 仅含事前可评估的条件。拟披露范围与实际出示的报告可以不同。 -/
structure Proposal where
  key : ComparisonKey
  task : Task
  scope : Scope
  specificAuthority : FactStatus
  feasible : FactStatus
  canPreserve : FactStatus
  reviewPlanned : FactStatus
  safeguardsPlanned : FactStatus
  holderImpact : Option Nat
  personalImpact : Option Nat

def eligible (x : Proposal) (w : Bool) := FactStatus.all
  [x.specificAuthority, x.task.additional, x.feasible, x.canPreserve,
    x.reviewPlanned, x.safeguardsPlanned, .ofBool (sufficient x.scope w),
    .ofBool (restrained x.scope w)]

/-- 缺失的影响评估不能当成零。两个序数越小，影响越轻。 -/
def atMost : Option Nat → Option Nat → FactStatus
  | some x, some y => .ofBool (decide (x ≤ y))
  | _, _ => .undetermined

def noGreater (x y : Proposal) :=
  (atMost x.holderImpact y.holderImpact).and (atMost x.personalImpact y.personalImpact)

inductive Relation where
  | separate | tied | dominates | dominated | tradeoff | pending
  deriving DecidableEq, Repr

/-- 对同域方案按两个方向比较影响，不判断方案资格。 -/
def relation (x y : Proposal) : Relation :=
  if x.key ≠ y.key then .separate
  else match noGreater x y, noGreater y x with
    | .established, .established => .tied
    | .established, .negated => .dominates
    | .negated, .established => .dominated
    | .negated, .negated => .tradeoff
    | _, _ => .pending

/-- 已知一项影响更重就无法同时取到两个最小值。另一项待核时仍未必能判定支配。 -/
def against (x y : Proposal) (w : Bool) :=
  if x.key = y.key then (eligible y w).not.or (noGreater x y)
  else .established

/-- 候选 x 连同同域备选项比较。只问 x 是否同时达到两个最小值。 -/
def jointMinimum (f : Art84Facts) (w : Bool) (x : Proposal) (ys : List Proposal) :=
  FactStatus.all ((art84Model.expected f).inLitigationPreservationEligible :: eligible x w ::
    ys.map (fun y => against x y w))

theorem jointMinimum_iff (f : Art84Facts) (w : Bool) (x : Proposal) (ys : List Proposal) :
    jointMinimum f w x ys = .established ↔
      ((f.evidenceMayBeLost = .established ∨ f.evidenceHardToObtainLater = .established) ∧
        f.inLitigationStage = .established ∧ f.partyAppliedOrCourtExOfficio = .established) ∧
      eligible x w = .established ∧
      ∀ y ∈ ys, x.key = y.key → eligible y w ≠ .negated → noGreater x y = .established := by
  have test (y : Proposal) :
      against x y w = .established ↔
        (x.key = y.key → eligible y w ≠ .negated → noGreater x y = .established) := by
    by_cases h : x.key = y.key
    · unfold against
      cases eligible y w <;> simp [h, FactStatus.not, FactStatus.or_eq_established_iff]
    · simp [against, h]
  have mapped : FactStatus.all (ys.map fun y => against x y w) = .established ↔
      ∀ y ∈ ys, x.key = y.key → eligible y w ≠ .negated → noGreater x y = .established := by
    simp [FactStatus.all_eq_established_iff, test]
  unfold jointMinimum
  rw [FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.all,
    FactStatus.and_eq_established_iff, (art84_evidence_preservation_iff f).1, mapped]

theorem jointMinimum_negated_iff (f : Art84Facts) (w : Bool) (x : Proposal) (ys : List Proposal) :
    jointMinimum f w x ys = .negated ↔
      (art84Model.expected f).inLitigationPreservationEligible = .negated ∨
      eligible x w = .negated ∨
      ∃ y ∈ ys, x.key = y.key ∧ eligible y w = .established ∧ noGreater x y = .negated := by
  have test (y : Proposal) : against x y w = .negated ↔
      x.key = y.key ∧ eligible y w = .established ∧ noGreater x y = .negated := by
    by_cases h : x.key = y.key
    · unfold against
      cases eligible y w <;> simp [h, FactStatus.not, FactStatus.or_eq_negated_iff]
    · simp [against, h]
  simp only [jointMinimum, FactStatus.all_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
  simp [test]

theorem jointMinimum_pending_iff (f : Art84Facts) (w : Bool) (x : Proposal) (ys : List Proposal) :
    jointMinimum f w x ys = .undetermined ↔
      (art84Model.expected f).inLitigationPreservationEligible ≠ .negated ∧
      eligible x w ≠ .negated ∧ (∀ y ∈ ys, against x y w ≠ .negated) ∧
      ((art84Model.expected f).inLitigationPreservationEligible = .undetermined ∨
       eligible x w = .undetermined ∨ ∃ y ∈ ys, against x y w = .undetermined) := by
  simp only [jointMinimum, FactStatus.all_eq_undetermined_iff, List.mem_cons, forall_eq_or_imp,
    exists_eq_or_imp]
  simp [and_assoc]

theorem unrelated_ignored (f : Art84Facts) (w : Bool) (x y : Proposal)
    (ys : List Proposal) (h : x.key ≠ y.key) :
    jointMinimum f w x (y :: ys) = jointMinimum f w x ys := by
  have skip : against x y w = .established := by simp [against, h]
  simp only [jointMinimum, List.map_cons, FactStatus.all, skip, FactStatus.established_and]

/-- 同域且两项排序都已知时，权衡恰好对应两项严格反向。 -/
theorem tradeoff_iff (x y : Proposal) (a b c d : Nat)
    (same : x.key = y.key) (h₁ : x.holderImpact = some a) (h₂ : x.personalImpact = some b)
    (h₃ : y.holderImpact = some c) (h₄ : y.personalImpact = some d) :
    relation x y = .tradeoff ↔ (a < c ∧ d < b) ∨ (c < a ∧ b < d) := by
  by_cases ac : a ≤ c <;> by_cases bd : b ≤ d <;> by_cases ca : c ≤ a <;> by_cases db : d ≤ b <;>
    simp [relation, same, noGreater, h₁, h₂, h₃, h₄, atMost, ac, bd, ca, db,
      FactStatus.ofBool, FactStatus.and] <;> omega

/-- 两项影响反向排序时，两方案均不满足共同最小，但相互之间均未被支配。 -/
theorem split_minima (f : Art84Facts) (w : Bool) (x y : Proposal)
    (hx : eligible x w = .established) (hy : eligible y w = .established)
    (opposed : relation x y = .tradeoff) :
    jointMinimum f w x [y] = .negated ∧ jointMinimum f w y [x] = .negated := by
  have facts : x.key = y.key ∧ noGreater x y = .negated ∧ noGreater y x = .negated := by
    unfold relation at opposed
    split at opposed
    · contradiction
    · cases a : noGreater x y <;> cases b : noGreater y x <;> simp_all
  simp [jointMinimum_negated_iff, facts.1, facts.2.1, facts.2.2, hx, hy]

/-! ## 对照情境。下列有利事实是算例输入，不推定实际已经发生。 -/

def hearing : Art71Facts :=
  ⟨.established, .established, fun c => .ofBool (decide (c = .tradeSecret)), .negated⟩

def pendingSuit : Art84Facts :=
  ⟨.established, .undetermined, .established, .established, .undetermined,
    .undetermined, .undetermined, .undetermined, .undetermined⟩

def sample (m : Method) (w : Bool) : Execution where
  method := m
  scope := ⟨w, false⟩
  source := .preserved (.copy .established .established) .established
  historicalInputsAndVersion := .established
  integrityReview := .established
  basisExplained := .established
  objectionsPossible := .established
  review := .supervised .established
  lawfulProcessing := .established
  necessaryCollection := .established
  accessAndRetention := .established
  residualRiskControlled := .established

def onsite := sample (.localQuery .established .established) true
def enclave := sample (.trustedEnvironment .established .established) true
def resultOnly := sample (.verifiedResult .established .established)

theorem sample_status (a b : FactStatus) (w : Bool) :
    let expected : FactStatus :=
      if a = .negated ∨ b = .negated then .negated
      else if a = .established ∧ b = .established then .established else .undetermined
    reviewed (sample (.localQuery a b) w) w hearing = expected ∧
    reviewed (sample (.trustedEnvironment a b) w) w hearing = expected ∧
    reviewed (sample (.verifiedResult a b) w) w hearing = expected := by
  cases a <;> cases b <;> cases w <;> decide

theorem local_query_tests :
    reviewed onsite true hearing = .established ∧
    trace { onsite with method := .localQuery .established .negated } = .negated ∧
    contest { onsite with objectionsPossible := .negated } true = .negated ∧
    thirdPartyProtection { onsite with necessaryCollection := .negated } = .negated := by decide

theorem trusted_environment_tests :
    reviewed enclave true hearing = .established ∧
    trace { enclave with historicalInputsAndVersion := .negated } = .negated ∧
    contest { enclave with review := .supervised .negated } true = .negated ∧
    thirdPartyProtection { enclave with scope := ⟨true, true⟩ } = .negated := by decide

theorem result_tests :
    reviewed (resultOnly false) false hearing = .established ∧
    reviewed (resultOnly false) true hearing = .negated ∧
    reviewed (resultOnly true) true hearing = .established ∧
    reviewed (resultOnly true) false hearing = .negated ∧
    trace { resultOnly true with method := .verifiedResult .established .negated } = .negated ∧
    contest { resultOnly true with basisExplained := .negated } true = .negated ∧
    thirdPartyProtection { resultOnly true with residualRiskControlled := .negated } = .negated := by decide

theorem separate_limits :
    thirdPartyProtection (resultOnly true) = .established ∧
    withinCap (resultOnly true).scope false = false ∧
    thirdPartyProtection { resultOnly false with scope := ⟨false, true⟩ } = .negated ∧
    withinCap ⟨false, true⟩ false = true := by decide

theorem procedure_tests :
    reviewed { onsite with source := .preserved .original .established } true hearing = .established ∧
    reviewed { onsite with source := .preserved .original .negated } true hearing = .negated ∧
    reviewed { onsite with source := .investigated .original } true hearing = .established ∧
    reviewed { onsite with source := .partySubmission (.printout true) } true hearing = .established ∧
    reviewed { onsite with source := .partySubmission (.printout false) } true hearing = .negated ∧
    reviewed onsite true { hearing with crossExaminedByParties := .negated } = .negated ∧
    reviewed enclave true { hearing with shownInPublicHearing := .established } = .negated := by decide

theorem copy_status (d r b : FactStatus) :
    reviewed { onsite with source := .preserved (.copy d r) b } true hearing =
      FactStatus.all [d, r, b] := by
  cases d <;> cases r <;> cases b <;> rfl

/-- 只涉及个人隐私这一类别时，穷尽隐私事实和公开出示的九种组合。 -/
theorem personal_privacy_tests (privacy publicHearing : FactStatus) :
    let h := { hearing with
      involvesConfidential := fun c => if c = .personalPrivacy then privacy else .negated
      shownInPublicHearing := publicHearing }
    reviewed onsite true h = privacy.not.or publicHearing.not := by
  cases privacy <;> cases publicHearing <;> rfl

theorem result_without_record :
    reviewed { resultOnly true with source := .preserved .missing .established }
      true hearing = .negated ∧
    reviewed { resultOnly true with review := .supervised .negated } true hearing = .negated ∧
    reviewed { resultOnly true with review := .direct .established } true hearing = .negated ∧
    reviewed { onsite with review := .direct .established } true hearing = .established := by decide

theorem appraisal_requires_examination (p : Execution) (w : Bool) (h : Art71Facts)
    (materials report : FactStatus)
    (ok : reviewed { p with review := .appraisal materials report } w h = .established) :
    materials = .established ∧ report = .established := by
  have hc := ((reviewed_iff _ _ _).mp ok).2.1
  simp [contest, Review.check, FactStatus.all, FactStatus.and_eq_established_iff] at hc
  exact hc.2.2.2

theorem appraisal_status (a : FactStatus) :
    reviewed { enclave with review := .appraisal a .established } true hearing = a := by
  cases a <;> rfl

def candidate (h i : Nat) : Proposal where
  key := ⟨1, 1, 1⟩
  task := .existing
  scope := ⟨true, false⟩
  specificAuthority := .established
  feasible := .established
  canPreserve := .established
  reviewPlanned := .established
  safeguardsPlanned := .established
  holderImpact := some h
  personalImpact := some i

theorem comparison_domain_tests :
    let compareWith := fun k => jointMinimum pendingSuit true (candidate 2 2)
      [{ candidate 1 1 with key := k }]
    compareWith ⟨1, 1, 1⟩ = .negated ∧
    compareWith ⟨2, 1, 1⟩ = .established ∧
    compareWith ⟨1, 2, 1⟩ = .established ∧
    compareWith ⟨1, 1, 2⟩ = .established := by decide

theorem alternatives (v : FactStatus) :
    jointMinimum pendingSuit true (candidate 2 2) [{ candidate 1 1 with feasible := v }] =
      v.not := by cases v <;> rfl

theorem comparison_tests :
    relation (candidate 2 2) (candidate 1 1) = .dominated ∧
    relation (candidate 1 2) (candidate 2 1) = .tradeoff ∧
    relation (candidate 1 2) (candidate 1 2) = .tied ∧
    relation (candidate 1 2) { candidate 1 1 with personalImpact := none } = .pending ∧
    jointMinimum pendingSuit true (candidate 1 2)
      [{ candidate 1 1 with personalImpact := none }] = .undetermined ∧
    jointMinimum pendingSuit true (candidate 2 2)
      [{ candidate 1 1 with personalImpact := none }] = .negated := by decide

theorem preservation_tests :
    jointMinimum pendingSuit true (candidate 2 2) [{ candidate 1 1 with scope := ⟨false, false⟩ }] =
      .established ∧
    jointMinimum pendingSuit true (candidate 2 2) [candidate 1 1] = .negated ∧
    jointMinimum pendingSuit true { candidate 1 1 with task := .buildEnvironment .undetermined }
      [] = .undetermined ∧
    jointMinimum pendingSuit true { candidate 1 1 with task := .rerun .negated } [] = .negated ∧
    jointMinimum { pendingSuit with evidenceMayBeLost := .negated, evidenceHardToObtainLater := .negated }
      true (candidate 2 2) [] = .negated := by decide

/-- 即使事前计划完整可行，执行后的留痕仍须独立查证。 -/
theorem stages_independent (log : FactStatus) :
    jointMinimum pendingSuit true (candidate 1 1) [candidate 2 2] = .established ∧
    reviewed { onsite with method := .localQuery .established log } true hearing = log := by
  cases log <;> decide

/-- 其他条件已满足时，核验者不能把不明载体当作已知缺失，也不能略去单项保障。 -/
theorem execution_safeguards (v : FactStatus) :
    trace { onsite with source := .preserved .unknown .established } = .undetermined ∧
    reviewed { onsite with integrityReview := v } true hearing = v ∧
    reviewed { enclave with lawfulProcessing := v } true hearing = v ∧
    reviewed { resultOnly true with accessAndRetention := v } true hearing = v := by
  cases v <;> decide

/-- 即使影响较轻，授权、固定能力、复核和保护安排也须分别核实。 -/
theorem proposal_safeguards (v : FactStatus) :
    let x := candidate 1 1
    let test := fun p => jointMinimum pendingSuit true p [candidate 2 2]
    test { x with specificAuthority := v } = v ∧
    test { x with canPreserve := v } = v ∧
    test { x with reviewPlanned := v } = v ∧
    test { x with safeguardsPlanned := v } = v ∧
    test { x with scope := ⟨true, true⟩ } = .negated ∧
    relation x { x with key := ⟨1, 1, 2⟩ } = .separate := by
  cases v <;> decide

/-- 诉中路径成立不填补诉前事实。逐一排除另外两个法院连结点，第三个未知仍须待核。 -/
theorem preservation_routes :
    let pre := fun f => (art84Model.expected f).preActionPreservationEligible
    (art84Model.expected pendingSuit).inLitigationPreservationEligible = .established ∧
    jointMinimum { pendingSuit with evidenceMayBeLost := .negated }
      true (candidate 1 1) [] = .undetermined ∧
    pre { pendingSuit with courtAtEvidenceLocation := .negated, courtAtRespondentDomicile := .negated } = .undetermined ∧
    pre { pendingSuit with courtAtEvidenceLocation := .negated, courtHasCaseJurisdiction := .negated } = .undetermined ∧
    pre { pendingSuit with courtAtRespondentDomicile := .negated, courtHasCaseJurisdiction := .negated } = .undetermined := by decide

end CnLaw.Findings.MinimalEvidenceVerification
