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
end CnLaw.Interpretation
namespace CnLaw.Interpretation.NodeObservation

/-- A false branch is decisive, but an unresolved branch is not an affirmation. -/
def andKnown : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none
end CnLaw.Interpretation.NodeObservation
