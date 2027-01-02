import CnLaw.Kernel.Source.Basic
import CnLaw.Kernel.Logic.FactStatus

/-!
# CnLaw.Kernel.Interpretation — 多解释语义建模、法源依据与跨模型稳健性内核

本模块将**形式化模型的数学正确性**与**法律解释的规范忠实性**在内核层面分离（回应 #160 与 #169）：
- **方法可组合且可扩展**：常见解释方法（文义、体系、目的、历史、合宪）与自定义标签（如比较法、当然解释、类推等）以 `List Method` 组合保存；方法标签仅作溯源元数据，本身不构成证明。
- **区分法源类型与生效范围**：显式区分全国人大常委会法律解释、两高司法解释、行政法规、部门规章/行政规范性文件（如登记提交材料规范）、指导性案例、参考案例、学理意见与反事实/修法模型。
- **防误报、防越域与防空真不变量**：
  1. 语义等价的不同表达（如精确向上取整阈值与整数交叉相乘）永不构成 `DisagreeOn`；
  2. 适用域互不相交的规则（如不同施行时期或不同适用范围）不构成冲突；
  3. 未核验（`unverified`）、已被有权规范取代（`supersededByAuthority`）或反事实（`counterfactual`）分支不得进入现行规则集；
  4. 跨解释稳健性质 `RobustPropertyOn D` 同时检查**现行状态**与**对目标域 `D` 的适用性（`appliesTo D`）**，且显式要求存在至少一个现行且适用于 `D` 的候选解释，防止空集合真空成立，并确保超出适用域（如尚未施行）的候选分支既不能成立也不能推翻目标域上的稳健结论；
  5. 只要存在任一现行且适用于 `D` 的可接受解释不出现该反例，就不能将该单一分支反例宣称为跨解释稳健的法定漏洞。
-/

namespace CnLaw.Interpretation

/-- 法律解释方法标签（可组合、可扩展，仅用于溯源标注，不替代规范依据或证明）。 -/
inductive Method where
  | literal
  | systematic
  | purposive
  | historical
  | constitutional
  | custom (label : String)
  deriving DecidableEq, Repr, Inhabited

/-- 解释所依托的法源或参考依据类别。 -/
inductive AuthorityKind where
  | statutoryText              -- 原始或配套成文规范；本身不等于有权解释文书
  | legislativeInterpretation  -- 全国人大常委会法律解释
  | judicialInterpretation     -- 最高法/最高检司法解释
  | adminRegulation            -- 国务院行政法规
  | adminNormative             -- 部门规章、行政规范性文件及登记材料规范等
  | guidingCase                -- 最高法/最高检指导性案例
  | referenceCase              -- 人民法院案例库参考案例
  | doctrinalOpinion           -- 学理意见或实务通说
  | counterfactualOrDraft      -- 反事实假设模型或修法草案对照
  deriving DecidableEq, Repr, Inhabited

/-- 解释依据的来源与时间/适用范围说明（日期采用 `YYYYMMDD` 整数）。 -/
structure AuthorityBasis where
  kind : AuthorityKind
  sourceTitle : String
  documentNumber : String := ""
  effectiveDate : Option Nat := none
  endDate : Option Nat := none
  scopeNote : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- 按 `YYYYMMDD` 整数日期检查该依据是否落入其已知生效区间 `[effectiveDate, endDate)`。 -/
def AuthorityBasis.activeOn (b : AuthorityBasis) (date : Nat) : Bool :=
  let afterStart := match b.effectiveDate with
    | none => true
    | some s => decide (s ≤ date)
  let beforeEnd := match b.endDate with
    | none => true
    | some e => decide (date < e)
  afterStart && beforeEnd

/-- 候选解释的采用与审查状态。 -/
inductive CandidateStatus where
  | activeAuthoritative    -- 已被适用范围内的有权规范或正式解释确认
  | admissibleOpen         -- 仍属可接受的开放候选解释（尚未被有权规范排除）
  | unverified             -- 尚未完成跨规范与实务依据核查
  | supersededByAuthority  -- 在适用范围内已被有权规范/登记口径排除，保留供对照
  | counterfactual         -- 反事实前提模型或修法提案对照
  deriving DecidableEq, Repr, Inhabited

/-- 仅 `activeAuthoritative` 与 `admissibleOpen` 可进入现行可接受规则集。 -/
def CandidateStatus.inCurrentRuleSet : CandidateStatus → Bool
  | .activeAuthoritative => true
  | .admissibleOpen => true
  | .unverified => false
  | .supersededByAuthority => false
  | .counterfactual => false

/-- 配套证据的用途不能仅由它的出现推断。 -/
inductive SupportRole where
  | relatedProvision | companionNorm | authoritativeInterpretation | historicalText
  deriving DecidableEq, Repr

structure InterpretiveSupport (Source : Type) where
  source : Source
  role : SupportRole
  scopeNote : String

inductive ScopeEffect where
  | restricted | expanded | unchanged
  deriving DecidableEq, Repr

/-- Whether an actual enumeration is exhaustive. An independently
interpreted open marker permits external membership evidence; it does
not itself establish membership in an unlisted case. -/
inductive EnumerationExtent where
  | exhaustive | nonExhaustive
  deriving DecidableEq, Repr

/-- Structural inclusion, structural exclusion, or an independent observation.
This is not a logical connective or an affirmative legal permission. -/
inductive EnumerationDisposition where
  | listed | excluded | observe
  deriving DecidableEq

/-- One scope decision after the actual roster has been resolved. Neither
numbering nor the number of members determines the extent. -/
def EnumerationExtent.disposition (extent : EnumerationExtent) (listed : Bool) : EnumerationDisposition :=
  if listed then .listed else if extent == .exhaustive then .excluded else .observe

/-- An open unlisted case still needs its independently bound observation. -/
def EnumerationDisposition.assess (d : EnumerationDisposition)
    (observe : Unit → CnLaw.Organization.FactStatus) : CnLaw.Organization.FactStatus :=
  match d with
  | .listed => .established
  | .excluded => .negated
  | .observe => observe ()

/-- The independently interpreted legal effect of an apposition. A
syntactic apposition does not by itself identify two legal objects, exhaust
an enumeration, or create an applicability condition. -/
inductive AppositionReading where
  | identifies | specifies | exemplifies
  deriving DecidableEq, Repr

/-- 字段出处标记。只标作者确知由 AI 生成的字段，不标官方原文或机器推导的类型。 -/
inductive ReviewAuthoredField where
  | conclusion | scopeNote | scopeFacets | methods | scopeEffect | assumptions | externalFacts
  deriving DecidableEq, Repr

/-- 作者对从原文到形式化判断的溯源说明，法源类型由调用方给定。
本记录不实现候选解释的适用、权威或冲突判断；这些仍由 Candidate 及 InterpretiveAuthority 处理。
方法仅为溯源；不保存采纳状态，避免与 Candidate.status 平行。
该说明不构成法律审核结论。
建模约定与需要外部认定的事实分别列明，不伪装成法条明文。 -/
structure Reading (Source : Type) where
  source : Source
  methods : List Method
  conclusion : String
  scopeNote : String
  supporting : List (InterpretiveSupport Source) := []
  assumptions : List String := []
  externalFacts : List String := []
  /-- 与比较读法的范围差异；不等同于解释方法，也不表示已采纳。 -/
  scopeEffect : Option ScopeEffect := none
  aiFields : List ReviewAuthoredField := []

/-- 仅检查说明完整性；不据此确认解释是否正确、是否有权或是否适用于个案。 -/
def Reading.described (r : Reading Source) : Bool :=
  !r.methods.isEmpty && !r.conclusion.trimAscii.isEmpty && !r.scopeNote.trimAscii.isEmpty &&
  r.supporting.all (fun s => !s.scopeNote.trimAscii.isEmpty) &&
  r.assumptions.all (fun s => !s.trimAscii.isEmpty) &&
  r.externalFacts.all (fun s => !s.trimAscii.isEmpty)

/-- 挂载在同一法定条文标识上的有类型候选解释。 -/
structure Candidate (C : Type) where
  id : String
  provisionId : String
  methods : List Method
  basis : AuthorityBasis
  status : CandidateStatus
  applies : C → Prop
  holds : C → Prop

/-- 判断该候选解释是否属于现行可接受规则集。 -/
def Candidate.isCurrent {C : Type} (c : Candidate C) : Bool :=
  c.status.inCurrentRuleSet

/-- 判断该候选解释是否覆盖目标适用域 `D` 上的全部情形。 -/
def Candidate.appliesTo {C : Type} (c : Candidate C) (D : C → Prop) : Prop :=
  ∀ x, D x → c.applies x

/-- 在给定适用域 `D` 上，两条规则语义等价（不以语法树不同误判冲突）。 -/
def EquivalentOn {C : Type} (D R₁ R₂ : C → Prop) : Prop :=
  ∀ c, D c → (R₁ c ↔ R₂ c)

/-- 在共同适用域 `D` 上，两条规则对至少一个具体情形给出相反真值结论。 -/
def DisagreeOn {C : Type} (D R₁ R₂ : C → Prop) : Prop :=
  ∃ c, D c ∧ ((R₁ c ∧ ¬ R₂ c) ∨ (R₂ c ∧ ¬ R₁ c))

/--
目标适用域 `D` 上的跨解释稳健性：
存在至少一个现行且适用于 `D` 的候选解释，且全部现行并适用于 `D` 的候选解释均满足性质 `P`。
显式要求非空见证与适用域覆盖，既防空集合真空成立，也防尚未施行或越域分支污染结论。
-/
def RobustPropertyOn {C : Type} (D : C → Prop) (candidates : List (Candidate C))
    (P : (C → Prop) → Prop) : Prop :=
  (∃ cand ∈ candidates, cand.isCurrent = true ∧ cand.appliesTo D) ∧
  (∀ cand ∈ candidates, cand.isCurrent = true → cand.appliesTo D → P cand.holds)

/-- A candidate can answer a case only within its status, source window and case scope. -/
def Candidate.eligibleAt {C : Type} (cand : Candidate C) (day : Nat) (facts : C) : Prop :=
  cand.isCurrent = true ∧ cand.basis.activeOn day = true ∧ cand.applies facts

/--
All eligible interpretations agree with the stated outcome in this case, with at least
one eligible interpretation. Test both positive and negative outcomes by using
different propositions for `outcome`.
-/
def ConclusionAt {C : Type} (candidates : List (Candidate C)) (day : Nat) (facts : C)
    (outcome : Prop) : Prop :=
  (∃ cand ∈ candidates, cand.eligibleAt day facts) ∧
  (∀ cand ∈ candidates, cand.eligibleAt day facts → (cand.holds facts ↔ outcome))

/-- A missing candidate leaves the case open, including when the source is out of date. -/
theorem conclusionAt_requires_eligible {C : Type} (candidates : List (Candidate C))
    (day : Nat) (facts : C) (outcome : Prop)
    (h : ConclusionAt candidates day facts outcome) :
    ∃ cand ∈ candidates, cand.eligibleAt day facts :=
  h.1

/-- A disagreeing local exception can refute a conclusion for its own case. -/
theorem eligible_branch_refutes_conclusionAt {C : Type} (candidates : List (Candidate C))
    (cand : Candidate C) (day : Nat) (facts : C) (outcome : Prop)
    (hmem : cand ∈ candidates) (helig : cand.eligibleAt day facts)
    (hdisagree : ¬ (cand.holds facts ↔ outcome)) :
    ¬ ConclusionAt candidates day facts outcome :=
  fun h => hdisagree (h.2 cand hmem helig)

/-- A branch whose source is inactive cannot be used even if its case predicate matches. -/
theorem inactive_source_not_eligible {C : Type} (cand : Candidate C) (day : Nat) (facts : C)
    (h : cand.basis.activeOn day = false) : ¬ cand.eligibleAt day facts := by
  simp [Candidate.eligibleAt, h]

/-- 语义等价的两条规则在共同适用域上永不构成语义分歧。 -/
theorem not_disagree_of_equivalent {C : Type} (D R₁ R₂ : C → Prop)
    (heq : EquivalentOn D R₁ R₂) :
    ¬ DisagreeOn D R₁ R₂ := by
  intro ⟨c, hD, hdiff⟩
  have hiff := heq c hD
  rcases hdiff with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

/-- 共同适用域上的语义分歧具有对称性。 -/
theorem disagree_symmetric {C : Type} (D R₁ R₂ : C → Prop) :
    DisagreeOn D R₁ R₂ ↔ DisagreeOn D R₂ R₁ := by
  constructor
  · intro ⟨c, hD, h⟩
    exact ⟨c, hD, h.symm⟩
  · intro ⟨c, hD, h⟩
    exact ⟨c, hD, h.symm⟩

/-- 适用域互不相交的两条规则（例如施行日前后或不同地域）在交集域上不产生分歧。 -/
theorem disjoint_domains_no_disagreement {C : Type} (D₁ D₂ R₁ R₂ : C → Prop)
    (hdisj : ∀ c, ¬ (D₁ c ∧ D₂ c)) :
    ¬ DisagreeOn (fun c => D₁ c ∧ D₂ c) R₁ R₂ := by
  intro ⟨c, hD, _⟩
  exact hdisj c hD

/-- 未核验候选不得进入现行规则集。 -/
theorem unverified_not_in_current {C : Type} (c : Candidate C)
    (h : c.status = .unverified) :
    c.isCurrent = false := by
  simp [Candidate.isCurrent, h, CandidateStatus.inCurrentRuleSet]

/-- 已被有权规范取代的候选不得进入现行规则集。 -/
theorem superseded_not_in_current {C : Type} (c : Candidate C)
    (h : c.status = .supersededByAuthority) :
    c.isCurrent = false := by
  simp [Candidate.isCurrent, h, CandidateStatus.inCurrentRuleSet]

/-- 反事实或修法提案模型不得进入现行规则集。 -/
theorem counterfactual_not_in_current {C : Type} (c : Candidate C)
    (h : c.status = .counterfactual) :
    c.isCurrent = false := by
  simp [Candidate.isCurrent, h, CandidateStatus.inCurrentRuleSet]

/-- 空候选列表在任意适用域 `D` 上永不真空满足 `RobustPropertyOn`。 -/
theorem robustOn_not_vacuous_nil {C : Type} (D : C → Prop) (P : (C → Prop) → Prop) :
    ¬ RobustPropertyOn D ([] : List (Candidate C)) P := by
  intro ⟨⟨cand, hmem, _⟩, _⟩
  cases hmem

/-- 只要存在一个现行且适用于 `D` 的可接受解释不满足 `P`，就不能断言 `P` 在 `D` 上跨解释稳健成立。 -/
theorem single_branch_failure_refutes_robustOn {C : Type}
    (D : C → Prop) (candidates : List (Candidate C)) (cand : Candidate C)
    (P : (C → Prop) → Prop)
    (hmem : cand ∈ candidates)
    (hcur : cand.isCurrent = true)
    (happ : cand.appliesTo D)
    (hfail : ¬ P cand.holds) :
    ¬ RobustPropertyOn D candidates P := by
  intro ⟨_, hall⟩
  exact hfail (hall cand hmem hcur happ)

/-- 状态隔离定理：保留或移除非现行候选（已取代/未核验/反事实对照）不改变目标域 `D` 上的 `RobustPropertyOn`。 -/
theorem non_current_branch_isolated {C : Type}
    (D : C → Prop) (cand : Candidate C) (candidates : List (Candidate C))
    (P : (C → Prop) → Prop)
    (hnot : cand.isCurrent = false) :
    RobustPropertyOn D (cand :: candidates) P ↔ RobustPropertyOn D candidates P := by
  constructor
  · intro ⟨⟨w, hw, hwcur, hwapp⟩, hall⟩
    have hw' : w ∈ candidates := by
      rcases List.mem_cons.mp hw with rfl | hrest
      · rw [hnot] at hwcur
        cases hwcur
      · exact hrest
    exact ⟨⟨w, hw', hwcur, hwapp⟩,
      fun x hx hxcur hxapp => hall x (List.mem_cons_of_mem cand hx) hxcur hxapp⟩
  · intro ⟨⟨w, hw, hwcur, hwapp⟩, hall⟩
    refine ⟨⟨w, List.mem_cons_of_mem cand hw, hwcur, hwapp⟩, ?_⟩
    intro x hx hxcur hxapp
    rcases List.mem_cons.mp hx with rfl | hrest
    · rw [hnot] at hxcur
      cases hxcur
    · exact hall x hrest hxcur hxapp

/-- 适用域隔离定理：不覆盖目标域 `D`（例如尚未施行）的候选分支既不能成立也不能推翻 `D` 上的 `RobustPropertyOn`。 -/
theorem out_of_scope_branch_isolated {C : Type}
    (D : C → Prop) (cand : Candidate C) (candidates : List (Candidate C))
    (P : (C → Prop) → Prop)
    (hout : ¬ cand.appliesTo D) :
    RobustPropertyOn D (cand :: candidates) P ↔ RobustPropertyOn D candidates P := by
  constructor
  · intro ⟨⟨w, hw, hwcur, hwapp⟩, hall⟩
    have hw' : w ∈ candidates := by
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact False.elim (hout hwapp)
      · exact hrest
    exact ⟨⟨w, hw', hwcur, hwapp⟩,
      fun x hx hxcur hxapp => hall x (List.mem_cons_of_mem cand hx) hxcur hxapp⟩
  · intro ⟨⟨w, hw, hwcur, hwapp⟩, hall⟩
    refine ⟨⟨w, List.mem_cons_of_mem cand hw, hwcur, hwapp⟩, ?_⟩
    intro x hx hxcur hxapp
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact False.elim (hout hxapp)
    · exact hall x hrest hxcur hxapp

/-- 生效日之前，依据的 `activeOn` 恒为 `false`。 -/
theorem authority_activeOn_before_start_false (b : AuthorityBasis) (s d : Nat)
    (hs : b.effectiveDate = some s) (hlt : d < s) :
    b.activeOn d = false := by
  simp only [AuthorityBasis.activeOn, hs, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  omega

/-- 终止日当日及之后，依据的 `activeOn` 恒为 `false`。 -/
theorem authority_activeOn_after_end_false (b : AuthorityBasis) (e d : Nat)
    (he : b.endDate = some e) (hle : e ≤ d) :
    b.activeOn d = false := by
  simp only [AuthorityBasis.activeOn, he, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- AI: Transport a checked difference through the parent node at the same instant
and facts. The composition must preserve the distinction, witnessed by recovering
the two child observations from the parent observations. Unknown is not evidence. -/
theorem liftKnownDifference
    {Child : Type u} {Parent : Type v}
    {childBefore childAfter : Option Child} {parentBefore parentAfter : Option Parent}
    {left right : Child} {leftParent rightParent : Parent}
    (childLeft : childBefore = some left) (childRight : childAfter = some right)
    (different : left ≠ right)
    (parentLeft : parentBefore = some leftParent) (parentRight : parentAfter = some rightParent)
    (project : Parent → Child)
    (recoverLeft : project leftParent = left) (recoverRight : project rightParent = right) :
    childBefore ≠ childAfter ∧ parentBefore ≠ parentAfter := by
  constructor
  · intro equal
    exact different (Option.some.inj (childLeft.symm.trans (equal.trans childRight)))
  · intro equal
    have same := Option.some.inj (parentLeft.symm.trans (equal.trans parentRight))
    exact different (recoverLeft.symm.trans ((congrArg project same).trans recoverRight))

namespace NodeObservation

/-- AI: Equality here is equality for this observation, not equivalence over a legal scope. -/
inductive Comparison where
  | distinguished | sameHere | unresolved
  deriving DecidableEq, Repr

/-- AI: A true branch is sufficient, but an unresolved branch is not a denial. -/
def orKnown : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def compareKnown [DecidableEq Answer] : Option Answer → Option Answer → Comparison
  | some left, some right => if left = right then .sameHere else .distinguished
  | _, _ => .unresolved

/-- AI: Both candidates are evaluated on a single factual situation at a single instant. -/
structure DifferenceAt {Facts : Type u} {Instant : Type v} {Answer : Type w}
    (before after : Facts → Instant → Option Answer) (facts : Facts) (instant : Instant) where
  left : Answer
  right : Answer
  beforeKnown : before facts instant = some left
  afterKnown : after facts instant = some right
  different : left ≠ right

/-- AI: Consume the existing child proof, rather than asking the clause author for a new witness.
Each parent evaluation remains tied to the same facts and instant. -/
def DifferenceAt.lift
    {childBefore childAfter : Facts → Instant → Option Child}
    {parentBefore parentAfter : Facts → Instant → Option Parent}
    {facts : Facts} {instant : Instant}
    (child : DifferenceAt childBefore childAfter facts instant)
    (project : Parent → Child)
    (left right : Parent)
    (beforeKnown : parentBefore facts instant = some left)
    (afterKnown : parentAfter facts instant = some right)
    (recoverLeft : project left = child.left) (recoverRight : project right = child.right) :
    DifferenceAt parentBefore parentAfter facts instant :=
  ⟨left, right, beforeKnown, afterKnown, fun equal =>
    child.different (recoverLeft.symm.trans ((congrArg project equal).trans recoverRight))⟩

/-- AI: Compose the same legal observation with either child interpretation.
Other inputs to the parent are carried by the same facts and instant. -/
def observeThrough (compose : Facts → Instant → Child → Option Judgment)
    (observe : Facts → Instant → Option Child) (facts : Facts) (instant : Instant) : Option Judgment :=
  (observe facts instant).bind (compose facts instant)

/-- AI: Reuse the child's witness, but prove a difference on the selected legal
judgment, not on interpretation metadata or the child's answer stored in a trace. -/
def DifferenceAt.through
    {before after : Facts → Instant → Option Child} {facts : Facts} {instant : Instant}
    (child : DifferenceAt before after facts instant)
    (compose : Facts → Instant → Child → Option Judgment)
    {left right : Judgment}
    (leftKnown : compose facts instant child.left = some left)
    (rightKnown : compose facts instant child.right = some right)
    (differs : left ≠ right) :
    DifferenceAt (observeThrough compose before) (observeThrough compose after) facts instant :=
  ⟨left, right,
    by unfold observeThrough; rw [child.beforeKnown]; exact leftKnown,
    by unfold observeThrough; rw [child.afterKnown]; exact rightKnown,
    differs⟩

/-- AI: A fixed input can keep the same legal judgment despite one child change.
This is not equivalence over a whole legal domain. -/
theorem DifferenceAt.sameJudgmentHere
    {before after : Facts → Instant → Option Child} {facts : Facts} {instant : Instant}
    (child : DifferenceAt before after facts instant)
    (compose : Facts → Instant → Child → Option Judgment)
    {judgment : Judgment}
    (leftKnown : compose facts instant child.left = some judgment)
    (rightKnown : compose facts instant child.right = some judgment) :
    observeThrough compose before facts instant = some judgment ∧
      observeThrough compose after facts instant = some judgment := by
  exact ⟨by unfold observeThrough; rw [child.beforeKnown]; exact leftKnown,
         by unfold observeThrough; rw [child.afterKnown]; exact rightKnown⟩

theorem DifferenceAt.comparison [DecidableEq Answer]
    {before after : Facts → Instant → Option Answer} {facts : Facts} {instant : Instant}
    (proof : DifferenceAt before after facts instant) :
    compareKnown (before facts instant) (after facts instant) = .distinguished := by
  simp [compareKnown, proof.beforeKnown, proof.afterKnown, proof.different]

/-- AI: The disagreement is admissible only when both interpretations apply.
The evidence and applicability are indexed by the same factual instant. -/
structure ApplicableDifferenceAt {Facts Instant Answer : Type}
    (inScope : Facts → Instant → Prop)
    (before after : Facts → Instant → Option Answer) (facts : Facts) (instant : Instant) where
  applicable : inScope facts instant
  difference : DifferenceAt before after facts instant

/-- AI: Parent applicability is checked on the child's actual witness. There is
no assumption that a valid child observation makes every parent judgment applicable. -/
def ApplicableDifferenceAt.through
    {childScope parentScope : Facts → Instant → Prop}
    {before after : Facts → Instant → Option Child} {facts : Facts} {instant : Instant}
    (child : ApplicableDifferenceAt childScope before after facts instant)
    (compose : Facts → Instant → Child → Option Judgment)
    (inParentScope : childScope facts instant → parentScope facts instant)
    {left right : Judgment}
    (leftKnown : compose facts instant child.difference.left = some left)
    (rightKnown : compose facts instant child.difference.right = some right)
    (differs : left ≠ right) :
    ApplicableDifferenceAt parentScope (observeThrough compose before) (observeThrough compose after)
      facts instant :=
  ⟨inParentScope child.applicable, child.difference.through compose leftKnown rightKnown differs⟩

/-- AI: Boolean node observations reuse the existing propositional disagreement notion.
Using explicit some/false keeps an unobserved answer from acting like a denial. -/
theorem ApplicableDifferenceAt.disagreeOn
    {inScope : Facts → Instant → Prop} {before after : Facts → Instant → Option Bool}
    {facts : Facts} {instant : Instant} (proof : ApplicableDifferenceAt inScope before after facts instant) :
    DisagreeOn (fun c : Facts × Instant => inScope c.1 c.2)
      (fun c => before c.1 c.2 = some true)
      (fun c => after c.1 c.2 = some true) := by
  rcases proof with ⟨applicable, ⟨left, right, beforeKnown, afterKnown, different⟩⟩
  refine ⟨(facts, instant), applicable, ?_⟩
  change (before facts instant = some true ∧ ¬ after facts instant = some true) ∨
    (after facts instant = some true ∧ ¬ before facts instant = some true)
  rw [beforeKnown, afterKnown]
  cases left <;> cases right <;> simp_all


end NodeObservation

-- Regression fixture. The local exception covers one case inside a wider domain.
private def defaultFixture : Candidate Bool :=
  { id := "test-default", provisionId := "test", methods := []
    basis := ⟨.adminNormative, "fixture", "", none, none, ""⟩
    status := .activeAuthoritative, applies := fun _ => True, holds := fun _ => True }

private def localFixture : Candidate Bool :=
  { defaultFixture with
    id := "test-local"
    basis := { defaultFixture.basis with effectiveDate := some 20260501 }
    applies := (· = true)
    holds := fun _ => False }

private theorem overlapping_exception_regression :
    ConclusionAt [defaultFixture, localFixture] 20260430 true True ∧
    ConclusionAt [defaultFixture, localFixture] 20260501 false True ∧
    ¬ ConclusionAt [defaultFixture, localFixture] 20260501 true True := by
  simp [ConclusionAt, Candidate.eligibleAt, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet,
    AuthorityBasis.activeOn, defaultFixture, localFixture]

end CnLaw.Interpretation
