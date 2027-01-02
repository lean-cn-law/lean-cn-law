-- Reproduction at lean-cn-law/lean-cn-law d47bb806b528e1f6d481365c3e7cfaa6d91db9a2.
-- Only selected computational definitions. See provenance in the report.
import Init
namespace CnLaw.Semantics.ElectronicData
structure Grounds where
  adverseToParty : Bool := false
  submittedByParty : Bool := false
  keptByParty : Bool := false
  neutralThirdParty : Bool := false
  recordsData : Bool := false
  preservesData : Bool := false
  providesData : Bool := false
  confirmsData : Bool := false
  formedInOrdinaryBusiness : Bool := false
  keptAsArchives : Bool := false
  savedTransmittedExtractedAsAgreed : Bool := false

def ordinary (g : Grounds) : Bool :=
  (g.adverseToParty && (g.submittedByParty || g.keptByParty)) ||
  (g.neutralThirdParty && g.recordsData && g.preservesData && (g.providesData || g.confirmsData)) ||
  g.formedInOrdinaryBusiness || g.keptAsArchives || g.savedTransmittedExtractedAsAgreed

inductive Counter where
  | absentOrInsufficient
  | rebutsOnly
  | overturns
  deriving DecidableEq, Repr

/-- 仅表示第九十四条的效力。review 保留第九十三条审查，并不否定真实性。 -/
inductive Effect where
  | review
  | mayConfirm
  | mustConfirm
  deriving DecidableEq, Repr

def effect (g : Grounds) (contentNotarized : Bool) (c : Counter) : Effect :=
  if contentNotarized && c != .overturns then .mustConfirm
  else if ordinary g && c == .absentOrInsufficient then .mayConfirm
  else .review
end CnLaw.Semantics.ElectronicData

namespace CnLaw.Organization
inductive FactStatus where
  | established
  | negated
  | undetermined
  deriving DecidableEq, Repr, Inhabited
end CnLaw.Organization

namespace CnLaw.Semantics.ElectronicService
open CnLaw.Organization

structure Consent where
  express : Bool := false
  priorAgreementOrPromise : Bool := false
  serviceAddressInPleading : Bool := false
  acceptedCompletedService : Bool := false
  expressRefusal : FactStatus := .undetermined
  finding : FactStatus := .undetermined
  capableOfConfirmingReceipt : Bool := false

/-- 第29条第二款各项是可认定的依据，第四项的接受事实不能由本次输出循环生成。 -/
def Consent.ground (c : Consent) : Bool :=
  c.express || c.priorAgreementOrPromise || c.serviceAddressInPleading ||
    (c.acceptedCompletedService && decide (c.expressRefusal = .negated))

def Consent.permits (c : Consent) : Bool :=
  c.ground && decide (c.finding = .established) && c.capableOfConfirmingReceipt

inductive Address where
  | supplied | confirmed | identifiedOnly | unverified
  deriving DecidableEq, Repr

inductive Circumstance where
  | systemError | notUsedByRecipient | readByAnother | other
  deriving DecidableEq, Repr

structure Evidence where
  acknowledged : Bool := false
  actedOnContent : Bool := false
  readFeedback : Bool := false
  otherReceiptProof : Bool := false
  /-- 只填足以证明未收悉的情形，单有疑点为 none，未列举的原因用 other。 -/
  provedNonreceipt : Option Circumstance := none

inductive Basis where
  | arrival | direct | presumed
  deriving DecidableEq, Repr

/-- 到达日另行查明。缺失日期不排除第31条第二款的收悉证据。 -/
def basis (c : Consent) (a : Address) (arrival : Option Nat) (e : Evidence) : Option Basis :=
  if !c.permits then none else
    match a with
    | .supplied | .confirmed => arrival.map fun _ => .arrival
    | .unverified => none
    | .identifiedOnly =>
      if e.acknowledged || e.actedOnContent then some .direct
      else if (e.readFeedback || e.otherReceiptProof) && e.provedNonreceipt.isNone then some .presumed
      else none

/-- 第90条第二款。无可认定的日期与未建立有效路径均不输出日期。 -/
def serviceDay (c : Consent) (a : Address) (arrival : Option Nat) (e : Evidence) : Option Nat :=
  (basis c a arrival e).bind fun _ => arrival

theorem rebuttal_changes_iff (c : Consent) (a : Address) (d : Option Nat)
    (e : Evidence) (reason : Circumstance) :
    let before := { e with provedNonreceipt := none }
    let after := { before with provedNonreceipt := some reason }
    basis c a d before ≠ basis c a d after ↔
      a = .identifiedOnly ∧ c.permits = true ∧
      e.acknowledged = false ∧ e.actedOnContent = false ∧
      (e.readFeedback = true ∨ e.otherReceiptProof = true) := by
  cases a <;> simp [basis]
  grind
end CnLaw.Semantics.ElectronicService

namespace Receipt
def receiptPresumesApparentInspection (noAgreedPeriod : Bool)
    (receiptListsQtyModelSpec : Bool) (contraryEvidenceRebuts : Bool) : Bool :=
  noAgreedPeriod && receiptListsQtyModelSpec && !contraryEvidenceRebuts
end Receipt

namespace CnLaw.Semantics.MarketDominance
inductive Scope where
  | belowThreshold
  | excluded
  | mayPresume
  deriving DecidableEq, Repr

open Scope

def reaches (total : Nat) (xs : List Nat) : Bool :=
  match xs.length with
  | 1 => decide (total ≤ 2 * xs.sum)
  | 2 => decide (2 * total ≤ 3 * xs.sum)
  | 3 => decide (3 * total ≤ 4 * xs.sum)
  | _ => false

def jointMember (t x : Nat) : Scope :=
  if 10 * x < t then excluded else mayPresume

def assess (verified : Bool) (total : Nat) (xs : List Nat) : Option (List Scope) :=
  if verified ∧ 0 < total ∧ xs.sum ≤ total ∧ 1 ≤ xs.length ∧ xs.length ≤ 3 then
    some (xs.map fun x =>
      if reaches total xs then
        if 2 ≤ xs.length then jointMember total x else mayPresume
      else belowThreshold)
  else none

def mustNotFind (scope : Scope) (applied proved : Bool) : Bool :=
  scope == mayPresume && applied && proved
end CnLaw.Semantics.MarketDominance

namespace CnLaw.Semantics.ElectronicData
-- Split external assessment into two threshold judgments.
def r : Counter → Bool
  | .absentOrInsufficient => false
  | _ => true
def t : Counter → Bool
  | .overturns => true
  | _ => false
def legal (low high : Bool) : Prop := high = true → low = true

theorem admissibleExactly (low high : Bool) :
    legal low high ↔ ∃ c : Counter, r c = low ∧ t c = high := by
  constructor
  · intro h
    cases low <;> cases high
    · exact ⟨.absentOrInsufficient, rfl, rfl⟩
    · cases h rfl
    · exact ⟨.rebutsOnly, rfl, rfl⟩
    · exact ⟨.overturns, rfl, rfl⟩
  · rintro ⟨c,rfl,rfl⟩
    cases c <;> unfold legal <;> decide

def projected (g n low high : Bool) : Effect :=
  if n && !high then .mustConfirm else if g && !low then .mayConfirm else .review

theorem projection (g : Grounds) (n : Bool) (c : Counter) :
    effect g n c = projected (ordinary g) n (r c) (t c) := by
  cases n <;> cases c <;> rfl

-- Projection of the explicit three-graded result to the question actually asked.
theorem pivotalLow (g : Grounds) (n : Bool) :
    effect g n .absentOrInsufficient ≠ effect g n .rebutsOnly ↔
      ordinary g = true ∧ n = false := by
  rw [projection, projection]
  cases h : ordinary g <;> cases n <;> decide

theorem pivotalHigh (g : Grounds) (n : Bool) :
    effect g n .rebutsOnly ≠ effect g n .overturns ↔ n = true := by
  rw [projection, projection]
  cases h : ordinary g <;> cases n <;> decide

theorem lossOfRouteIsReview (g : Grounds) (n : Bool) :
    effect g n .overturns = .review := by
  rw [projection]
  cases h : ordinary g <;> cases n <;> rfl

theorem noAutomaticFallback (g : Grounds) (h : ordinary g = true) :
    projected true true false true = .mayConfirm ∧
    ¬ ∃ c : Counter, effect g true c = .mayConfirm := by
  refine ⟨rfl, ?_⟩
  rintro ⟨c,hc⟩
  rw [projection,h] at hc
  cases c <;> contradiction

theorem highCounterMasksLow (g : Grounds) (c : Counter) :
    effect g true c = if t c then .review else .mustConfirm := by
  rw [projection]
  cases h : ordinary g <;> cases c <;> rfl

theorem ordinaryOnly (g : Grounds) (c : Counter) :
    effect g false c = if ordinary g && !r c then .mayConfirm else .review := by
  rw [projection]
  rfl
end CnLaw.Semantics.ElectronicData

namespace CnLaw.Semantics.ElectronicService
theorem noDateMasksChange (c : Consent) (e : Evidence) (r : Circumstance)
    (h : c.permits = true) (d : e.acknowledged = false) (f : e.actedOnContent = false)
    (g : e.readFeedback = true) :
    let b := { e with provedNonreceipt := none }
    let a := { e with provedNonreceipt := some r }
    basis c .identifiedOnly none b = some .presumed ∧
      basis c .identifiedOnly none a = none ∧
      serviceDay c .identifiedOnly none b = serviceDay c .identifiedOnly none a := by
  simp [basis, serviceDay, h, d, f, g]

theorem daySensitivity (c : Consent) (a : Address) (d : Option Nat)
    (e : Evidence) (reason : Circumstance) :
    let before := { e with provedNonreceipt := none }
    let after := { before with provedNonreceipt := some reason }
    serviceDay c a d before ≠ serviceDay c a d after ↔
      d ≠ none ∧ a = .identifiedOnly ∧ c.permits = true ∧
      e.acknowledged = false ∧ e.actedOnContent = false ∧
      (e.readFeedback = true ∨ e.otherReceiptProof = true) := by
  cases a <;> cases d <;> simp [serviceDay, basis]
  all_goals grind

theorem directPriority (c : Consent) (e : Evidence) (r : Circumstance)
    (d : Option Nat) (h : c.permits = true) (k : e.acknowledged = true) :
    basis c .identifiedOnly d {e with provedNonreceipt := some r} = some .direct := by
  simp [basis,h,k]
end CnLaw.Semantics.ElectronicService

namespace Receipt
theorem scopeChange (n l : Bool) :
    receiptPresumesApparentInspection n l false ≠
    receiptPresumesApparentInspection n l true ↔ n = true ∧ l = true := by
  cases n <;> cases l <;> decide

end Receipt

namespace CnLaw.Semantics.MarketDominance
theorem proofSensitivity (s : Scope) (applied : Bool) :
    mustNotFind s applied true ≠ mustNotFind s applied false ↔
    s = .mayPresume ∧ applied = true := by
  cases s <;> cases applied <;> decide
theorem restrictedToPerson :
    assess true 100 [35,31,9] = some [.mayPresume,.mayPresume,.excluded] ∧
    mustNotFind .mayPresume true true = true ∧
    mustNotFind .mayPresume false true = false ∧ mustNotFind .excluded true true = false := by
  decide
end CnLaw.Semantics.MarketDominance

-- Experimental three-argument graph, not an assertion of legal priority.
namespace Rebut
inductive Arg where | reason | objection | defence
  deriving DecidableEq, Repr
inductive Policy where | defenceWins | unresolved | objectionWins
  deriving DecidableEq, Repr
open Arg Policy

structure State where
  base : Bool
  counter : Bool
  rescue : Bool
  policy : Policy

def active (s : State) : Arg → Bool
  | reason => s.base
  | objection => s.counter
  | defence => s.rescue

def defeats (s : State) (x y : Arg) : Bool :=
  active s x && active s y &&
    match x,y with
    | objection,reason => true
    | defence,objection => s.policy != objectionWins
    | objection,defence => s.policy != defenceWins
    | _,_ => false

def allNodes := [reason,objection,defence]
def step (s : State) (e : Arg → Bool) (x : Arg) :=
  active s x && allNodes.all fun a =>
    !defeats s a x || allNodes.any fun b => e b && defeats s b a
def zero : Arg → Bool := fun _ => false
def grounded (s : State) := step s (step s zero)
def included (e f : Arg → Bool) := ∀ n, e n = true → f n = true

theorem stepSpec (s : State) (e : Arg → Bool) (x : Arg) :
    step s e x = true ↔ active s x = true ∧
      ∀ a ∈ allNodes, defeats s a x = true →
        ∃ b ∈ allNodes, e b = true ∧ defeats s b a = true := by
  simp only [step, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true]
  grind

theorem stepMono (s : State) (e f : Arg → Bool) (h : included e f) :
    included (step s e) (step s f) := by
  intro x hx
  obtain ⟨on,defends⟩ := (stepSpec s e x).mp hx
  apply (stepSpec s f x).mpr
  refine ⟨on,?_⟩
  intro a ha attack
  obtain ⟨b,hb,eb,ba⟩ := defends a ha attack
  exact ⟨b,hb,h b eb,ba⟩

theorem fixed (s : State) (x : Arg) :
    step s (grounded s) x = grounded s x := by
  rcases s with ⟨r,o,d,p⟩
  cases r <;> cases o <;> cases d <;> cases p <;> cases x <;> rfl

theorem least (s : State) (e : Arg → Bool) (h : included (step s e) e) :
    included (grounded s) e := by
  have sub : included zero e := by intro x bad; contradiction
  have sub' : included (step s zero) e := fun x hx => h x (stepMono s zero e sub x hx)
  exact fun x hx => h x (stepMono s _ e sub' x hx)

def out (s : State) (x : Arg) : Bool :=
  active s x && allNodes.any fun a => grounded s a && defeats s a x

def undecided (s : State) (x : Arg) : Bool :=
  active s x && !(grounded s x) && !(out s x)

theorem accepted (s : State) :
    grounded s reason = true ↔ s.base = true ∧
      (s.counter = false ∨ (s.rescue = true ∧ s.policy = defenceWins)) := by
  rcases s with ⟨r,o,d,p⟩
  cases r <;> cases o <;> cases d <;> cases p <;> decide

theorem rejected (s : State) :
    out s reason = true ↔ s.base = true ∧ s.counter = true ∧
      (s.rescue = false ∨ s.policy = objectionWins) := by
  rcases s with ⟨r,o,d,p⟩
  cases r <;> cases o <;> cases d <;> cases p <;> decide

theorem stalemate (s : State) :
    undecided s reason = true ↔ s.base = true ∧ s.counter = true ∧
      s.rescue = true ∧ s.policy = unresolved := by
  rcases s with ⟨r,o,d,p⟩
  cases r <;> cases o <;> cases d <;> cases p <;> decide

theorem restoration (s : State) :
    (grounded { s with rescue := false } reason = false ∧ grounded s reason = true) ↔
      s.base = true ∧ s.counter = true ∧ s.rescue = true ∧ s.policy = defenceWins := by
  rcases s with ⟨r,o,d,p⟩
  cases r <;> cases o <;> cases d <;> cases p <;> decide

theorem relevantPriority (r o d : Bool) :
    grounded ⟨r,o,d,defenceWins⟩ reason ≠ grounded ⟨r,o,d,objectionWins⟩ reason ↔
      r = true ∧ o = true ∧ d = true := by
  cases r <;> cases o <;> cases d <;> decide

theorem noOrderTieBreak :
    (∀ a, grounded ⟨true,true,true,unresolved⟩ a = false) ∧
    (∀ a, undecided ⟨true,true,true,unresolved⟩ a = true) := by
  constructor <;> intro a <;> cases a <;> rfl
end Rebut

-- Bridge to the pinned model. A counter attacks one route only. A second
-- defence strength is deliberately not inferred from the current input.
namespace Bridge
open CnLaw.Semantics.ElectronicData Rebut
def result (g : Grounds) (n : Bool) (k : Counter) (dLo dHi : Bool) (p : Policy) : Effect :=
  if grounded ⟨n,t k,dHi,p⟩ .reason then .mustConfirm
  else if grounded ⟨ordinary g,r k,dLo,p⟩ .reason then .mayConfirm
  else .review

theorem conservative (g : Grounds) (n : Bool) (k : Counter) (p : Policy) :
    result g n k false false p = effect g n k := by
  rw [projection]
  unfold result
  cases h : ordinary g <;> cases n <;> cases k <;> cases p <;> rfl

-- With both objection thresholds initially met, suppressing the ordinary
-- objection while retaining the stronger one violates the assumed nesting.
theorem residualAdmissible (lowRescue highRescue : Bool) :
    legal (!lowRescue) (!highRescue) ↔ (lowRescue = true → highRescue = true) := by
  cases lowRescue <;> cases highRescue <;> unfold legal <;> decide

theorem incoherentFallback (g : Grounds) (h : ordinary g = true) :
    result g true .overturns true false .defenceWins = .mayConfirm ∧
    ¬ ∃ k, effect g true k = .mayConfirm := by
  constructor
  · unfold result
    rw [h]
    rfl
  · exact (noAutomaticFallback g h).2

-- Apply the consistency condition to the surviving attacks, even when
-- priority is unsettled. This projection does not authorize silent acceptance.
def surviving (hit rescue : Bool) (p : Policy) : Bool :=
  hit && !(rescue && p == .defenceWins)

theorem coherentNoFallback (g : Grounds) (k : Counter) (l h : Bool) (p : Policy)
    (ok : legal (surviving (r k) l p) (surviving (t k) h p)) :
    result g true k l h p ≠ .mayConfirm := by
  unfold result
  cases e : ordinary g <;> cases k <;> cases l <;> cases h <;> cases p <;>
    first | exact fun bad => by contradiction | exact False.elim (Bool.false_ne_true (ok rfl))

-- A simple return status must not replace the record of an unresolved conflict.
theorem sameEffectDifferentArgument (g : Grounds) (h : ordinary g = true) :
    result g false .rebutsOnly true false .unresolved =
    result g false .rebutsOnly false false .unresolved ∧
    undecided ⟨true,true,true,.unresolved⟩ .reason = true ∧
    out ⟨true,true,false,.unresolved⟩ .reason = true := by
  unfold result
  rw [h]
  exact ⟨rfl,rfl,rfl⟩
end Bridge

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

-- Additional interpretation combinations are scoped, not a bypass for eligibility.
variable {C W : Type}
def FamilyAt (xs : W → List (Candidate C)) (allowed : W → Prop)
    (day : Nat) (facts : C) (outcome : Prop) : Prop :=
  (∃ w, allowed w) ∧ ∀ w, allowed w → ConclusionAt (xs w) day facts outcome

theorem familyExact (xs : W → List (Candidate C)) (allowed : W → Prop)
    (day : Nat) (facts : C) (outcome : Prop) :
    FamilyAt xs allowed day facts outcome ↔
      (∃ w, allowed w) ∧
      (∀ w, allowed w → ∃ a ∈ xs w, a.eligibleAt day facts) ∧
      (∀ w, allowed w → ∀ a ∈ xs w, a.eligibleAt day facts → (a.holds facts ↔ outcome)) := by
  constructor
  · intro h
    exact ⟨h.1,fun w hw => (h.2 w hw).1,fun w hw => (h.2 w hw).2⟩
  · rintro ⟨h,k,l⟩
    exact ⟨h,fun w hw => ⟨k w hw,l w hw⟩⟩

theorem lostCoverage (xs : W → List (Candidate C)) (allowed : W → Prop)
    (day : Nat) (facts : C) (outcome : Prop) (w : W) (hw : allowed w)
    (he : ∀ a ∈ xs w, ¬ a.eligibleAt day facts) :
    ¬ FamilyAt xs allowed day facts outcome := by
  intro valid
  obtain ⟨a,h,ha⟩ := (valid.2 w hw).1
  exact he a h ha

theorem addScenario (xs : W → List (Candidate C)) (allowed : W → Prop)
    (day : Nat) (facts : C) (outcome : Prop) (z : W)
    (old : FamilyAt xs allowed day facts outcome) :
    FamilyAt xs (fun w => allowed w ∨ w = z) day facts outcome ↔
      ConclusionAt (xs z) day facts outcome := by
  constructor
  · exact fun h => h.2 z (Or.inr rfl)
  · intro h
    refine ⟨⟨z, Or.inr rfl⟩, ?_⟩
    rintro w (h'|rfl)
    · exact old.2 w h'
    · exact h
end CnLaw.Interpretation

namespace Decisions
variable {W Q V Y : Type}
def answers (ask : W → Q → V) (qs : Q → Prop) (x y : W) :=
  ∀ q, qs q → ask x q = ask y q

-- Requires no independence between fields. A sufficient set separates all
-- pairs of admissible worlds that disagree on the chosen observable.
theorem sufficientIff (ok : W → Prop) (ask : W → Q → V) (qs : Q → Prop) (out : W → Y) :
    (∀ x y, ok x → ok y → answers ask qs x y → out x = out y) ↔
    (∀ x y, ok x → ok y → out x ≠ out y → ∃ q, qs q ∧ ask x q ≠ ask y q) := by
  classical
  constructor
  · intro h x y hx hy diff
    apply Classical.byContradiction
    intro no
    apply diff
    apply h x y hx hy
    intro q hq
    exact Classical.byContradiction (fun d => no ⟨q,hq,d⟩)
  · intro h x y hx hy same
    apply Classical.byContradiction
    intro diff
    obtain ⟨q,hq,d⟩ := h x y hx hy diff
    exact d (same q hq)

-- Identifying disagreement by one-coordinate flips fails when two bits are tied.
theorem dependentPair :
    (∀ r t r' t' : Bool, r = t → r' = t' → (r = r' ∨ t = t') → t = t') ∧
    (∃ r t r' t' : Bool, r = t ∧ r' = t' ∧ t ≠ t') := by decide
end Decisions

namespace Triage
open CnLaw.Semantics.ElectronicData
def branch (g n r t : Bool) : Effect × Nat :=
  if n then (if t then .review else .mustConfirm, 2)
  else if r then (.review, 2)
  else (if g then .mayConfirm else .review, 3)

theorem exactBranch (g n r t : Bool) (ok : t = true → r = true) :
    (branch g n r t).1 = projected g n r t ∧ (branch g n r t).2 ≤ 3 := by
  cases g <;> cases n <;> cases r <;> cases t <;>
    first | decide | exact False.elim (Bool.false_ne_true (ok rfl))

-- The two components are the result and the exact number of questions asked.
def domain := [false,true].flatMap fun g => [false,true].flatMap fun n =>
  [(g,n,false,false),(g,n,true,false),(g,n,true,true)]
theorem totalQuestions :
    domain.length = 12 ∧
    (domain.map (fun (g,n,r,t) => (branch g n r t).2)).sum = 26 := by decide

theorem connected (g : Grounds) (n : Bool) (k : Counter) :
    (branch (ordinary g) n (r k) (t k)).1 = effect g n k ∧
    (branch (ordinary g) n (r k) (t k)).2 ≤ 3 := by
  rw [projection]
  exact exactBranch _ _ _ _ ((admissibleExactly _ _).mpr ⟨k,rfl,rfl⟩)

inductive Field where | ground | notarized | rebuts | overturns
abbrev Row := Bool × Bool × Bool × Bool
def get (x : Row) : Field → Bool
  | .ground => x.1
  | .notarized => x.2.1
  | .rebuts => x.2.2.1
  | .overturns => x.2.2.2
def answer (x : Row) := projected x.1 x.2.1 x.2.2.1 x.2.2.2
def seed : Row := (true,false,false,false)
def neighbours : List Row :=
  [(false,false,false,false),(true,true,false,false),(true,false,true,false)]
theorem valid : seed ∈ domain ∧ ∀ z ∈ neighbours, z ∈ domain ∧ answer z ≠ answer seed := by
  simp only [neighbours,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · decide
  · rintro z (rfl|rfl|rfl) <;> decide

theorem obstruction (a b : Field) :
    neighbours.any (fun z => get z a == get seed a && get z b == get seed b) = true := by
  cases a <;> cases b <;> decide

-- No choice of a first question, second question depending on the first answer,
-- and final classifier can be correct on every admissible input.
theorem noTwoQuestions (a : Field) (b : Bool → Field) (finish : Bool → Bool → Effect) :
    ¬ ∀ z ∈ domain, finish (get z a) (get z (b (get z a))) = answer z := by
  intro works
  obtain ⟨z,hz,eq⟩ := List.any_eq_true.mp (obstruction a (b (get seed a)))
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  have v := valid.2 z hz
  have h := works z v.1
  rw [eq.1,eq.2,works seed valid.1] at h
  exact v.2 h.symm
end Triage

#print axioms CnLaw.Semantics.ElectronicService.rebuttal_changes_iff
#print axioms CnLaw.Semantics.ElectronicData.admissibleExactly
#print axioms CnLaw.Semantics.ElectronicData.projection
#print axioms CnLaw.Semantics.ElectronicData.pivotalLow
#print axioms CnLaw.Semantics.ElectronicData.pivotalHigh
#print axioms CnLaw.Semantics.ElectronicData.lossOfRouteIsReview
#print axioms CnLaw.Semantics.ElectronicData.noAutomaticFallback
#print axioms CnLaw.Semantics.ElectronicData.highCounterMasksLow
#print axioms CnLaw.Semantics.ElectronicData.ordinaryOnly
#print axioms CnLaw.Semantics.ElectronicService.noDateMasksChange
#print axioms CnLaw.Semantics.ElectronicService.daySensitivity
#print axioms CnLaw.Semantics.ElectronicService.directPriority
#print axioms Receipt.scopeChange
#print axioms CnLaw.Semantics.MarketDominance.proofSensitivity
#print axioms CnLaw.Semantics.MarketDominance.restrictedToPerson
#print axioms Rebut.stepSpec
#print axioms Rebut.stepMono
#print axioms Rebut.fixed
#print axioms Rebut.least
#print axioms Rebut.accepted
#print axioms Rebut.rejected
#print axioms Rebut.stalemate
#print axioms Rebut.restoration
#print axioms Rebut.relevantPriority
#print axioms Rebut.noOrderTieBreak
#print axioms Bridge.conservative
#print axioms Bridge.residualAdmissible
#print axioms Bridge.incoherentFallback
#print axioms Bridge.coherentNoFallback
#print axioms Bridge.sameEffectDifferentArgument
#print axioms CnLaw.Interpretation.familyExact
#print axioms CnLaw.Interpretation.lostCoverage
#print axioms CnLaw.Interpretation.addScenario
#print axioms Decisions.sufficientIff
#print axioms Decisions.dependentPair
#print axioms Triage.exactBranch
#print axioms Triage.totalQuestions
#print axioms Triage.connected
#print axioms Triage.valid
#print axioms Triage.obstruction
#print axioms Triage.noTwoQuestions
