import Init
/- Finite argumentation with an explicit eligible-node mask. Only effective
   defeats between live nodes matter. No acyclicity or irreflexivity assumed. -/
namespace Ground
structure Graph (n : Nat) where
  live : Fin n → Bool
  edge : Fin n → Fin n → Bool

abbrev Marks (n : Nat) := Vector Bool n
variable {n : Nat}
def has (s : Marks n) (x : Fin n) := s[x.val]
def sub (s t : Marks n) := ∀ x, has s x = true → has t x = true
def bottom (n : Nat) : Marks n := Vector.ofFn (fun _ => false)
def hit (g : Graph n) (a x : Fin n) : Bool := g.live a && g.live x && g.edge a x
def attacked (g : Graph n) (s : Marks n) : Marks n :=
  Vector.ofFn fun x => (List.finRange n).any fun a => has s a && hit g a x
def defended (g : Graph n) (blocked : Marks n) : Marks n :=
  Vector.ofFn fun x => g.live x &&
    (List.finRange n).all fun a => !(hit g a x) || has blocked a
def step (g : Graph n) (s : Marks n) := defended g (attacked g s)
def stage (g : Graph n) : Nat → Marks n
  | 0 => bottom n
  | k+1 => step g (stage g k)

theorem bottomEmpty (x : Fin n) : has (bottom n) x = false := by simp [has,bottom]
theorem hitSpec (g : Graph n) (s : Marks n) (x : Fin n) :
    has (attacked g s) x = true ↔ ∃ a, has s a = true ∧ hit g a x = true := by
  simp [has, attacked, List.any_eq_true]
theorem defSpec (g : Graph n) (s : Marks n) (x : Fin n) :
    has (defended g s) x = true ↔ g.live x = true ∧
      ∀ a, hit g a x = true → has s a = true := by
  simp [has, defended, List.all_eq_true]
  grind
theorem stepSpec (g : Graph n) (s : Marks n) (x : Fin n) :
    has (step g s) x = true ↔ g.live x = true ∧
      ∀ a, hit g a x = true → ∃ z, has s z = true ∧ hit g z a = true := by
  simp only [step, defSpec, hitSpec]

theorem hitMono (g : Graph n) {s t : Marks n} (h : sub s t) :
    sub (attacked g s) (attacked g t) := by
  intro x hx
  obtain ⟨a,ha,e⟩ := (hitSpec g s x).mp hx
  exact (hitSpec g t x).mpr ⟨a,h a ha,e⟩

theorem stepMono (g : Graph n) {s t : Marks n} (h : sub s t) :
    sub (step g s) (step g t) := by
  intro x hx
  obtain ⟨a,d⟩ := (defSpec g (attacked g s) x).mp hx
  exact (defSpec g (attacked g t) x).mpr ⟨a,fun z hz => hitMono g h z (d z hz)⟩

theorem ascending (g : Graph n) (k : Nat) : sub (stage g k) (stage g (k+1)) := by
  induction k with
  | zero =>
    intro x h
    simp [stage,bottomEmpty] at h
  | succ k ih => exact stepMono g ih

def free (g : Graph n) (s : Marks n) :=
  ∀ a x, has s a = true → has s x = true → hit g a x = true → False

theorem stepFree (g : Graph n) {s : Marks n} (h : free g s) : free g (step g s) := by
  intro a x ha hx e
  obtain ⟨z,hz,za⟩ := ((stepSpec g s x).mp hx).2 a e
  obtain ⟨w,hw,wz⟩ := ((stepSpec g s a).mp ha).2 z za
  exact h w z hw hz wz

theorem stageFree (g : Graph n) (k : Nat) : free g (stage g k) := by
  induction k with
  | zero =>
    intro a x h
    simp [stage,bottomEmpty] at h
  | succ k ih => exact stepFree g ih

def size (s : Marks n) := (List.finRange n).countP (has s)
theorem countMono {s t : Marks n} (h : sub s t) (xs : List (Fin n)) :
    xs.countP (has s) ≤ xs.countP (has t) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a
    simp only [List.countP_cons]
    split <;> split <;> first | omega | grind
theorem countStrict {s t : Marks n} (h : sub s t) (x : Fin n)
    (hs : has s x ≠ true) (ht : has t x = true)
    (xs : List (Fin n)) (hx : x ∈ xs) :
    xs.countP (has s) < xs.countP (has t) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with same|mem
    · subst a
      rw [ite_eq_right hs,ite_eq_left ht]
      have := countMono h xs
      omega
    · have hlt := ih mem
      have := h a
      split <;> split <;> first | omega | grind

theorem proper {s t : Marks n} (h : sub s t) (hne : s ≠ t) : size s < size t := by
  have witness : ∃ x, has s x ≠ true ∧ has t x = true := by
    apply Classical.byContradiction
    intro bad
    apply hne
    apply Vector.ext
    intro i hi
    let x : Fin n := ⟨i,hi⟩
    apply Bool.eq_iff_iff.mpr
    exact ⟨h x,fun ht => Classical.byContradiction fun hs => bad ⟨x,hs,ht⟩⟩
  obtain ⟨x,hs,ht⟩ := witness
  exact countStrict h x hs ht _ (List.mem_finRange x)

theorem disjointCount (g : Graph n) {s : Marks n} (h : free g s) (xs : List (Fin n)) :
    xs.countP (has s) + xs.countP (has (attacked g s)) ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have no : has s x = true → has (attacked g s) x = true → False := by
      intro hx hitx
      obtain ⟨a,ha,e⟩ := (hitSpec g s x).mp hitx
      exact h a x ha hx e
    simp only [List.countP_cons, List.length_cons]
    split <;> split <;> first | omega | grind
-- Every continuing round adds an IN. Except for the first one it also
-- requires an earlier strict increase in OUT. Both sets are disjoint.
theorem growth (g : Graph n) (k : Nat) (hne : stage g k ≠ stage g (k+1)) :
    k+1 ≤ size (stage g (k+1)) ∧ k ≤ size (attacked g (stage g k)) := by
  induction k with
  | zero =>
    have inc := proper (ascending g 0) hne
    exact ⟨by omega,Nat.zero_le _⟩
  | succ k ih =>
    have prev : stage g k ≠ stage g (k+1) := by
      intro eq
      exact hne (congrArg (step g) eq)
    have prevOut : attacked g (stage g k) ≠ attacked g (stage g (k+1)) := by
      intro eq
      exact hne (congrArg (defended g) eq)
    obtain ⟨in0,out0⟩ := ih prev
    have in1 := proper (ascending g (k+1)) hne
    have out1 := proper (hitMono g (ascending g k)) prevOut
    constructor <;> omega

theorem bounded (g : Graph n) (k : Nat) (big : n ≤ 2*k) :
    stage g k = stage g (k+1) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨inside,outside⟩ := growth g k ne
  have growOut : size (attacked g (stage g k)) ≤ size (attacked g (stage g (k+1))) :=
    countMono (hitMono g (ascending g k)) _
  have total : size (stage g (k+1)) + size (attacked g (stage g (k+1))) ≤ n := by
    simpa only [size,List.length_finRange] using
      disjointCount g (stageFree g (k+1)) (List.finRange n)
  omega

def solve (g : Graph n) := stage g ((n+1)/2)
theorem fixed (g : Graph n) : step g (solve g) = solve g := by
  exact (bounded g ((n+1)/2) (by omega)).symm

theorem steady (g : Graph n) (k d : Nat) (eq : stage g k = stage g (k+1)) :
    stage g (k+d) = stage g k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change step g (stage g (k+d)) = stage g k
    rw [ih]
    exact eq.symm

-- Specification over arbitrary predicates (no decidable-membership assumption).
def characteristic (g : Graph n) (P : Fin n → Prop) (x : Fin n) : Prop :=
  g.live x = true ∧ ∀ a, hit g a x = true → ∃ z, P z ∧ hit g z a = true
def accepted (g : Graph n) (x : Fin n) : Prop := has (solve g) x = true
def closed (g : Graph n) (P : Fin n → Prop) := ∀ x, characteristic g P x → P x
def fixedPoint (g : Graph n) (P : Fin n → Prop) := ∀ x, P x ↔ characteristic g P x
def grounded (g : Graph n) (P : Fin n → Prop) :=
  fixedPoint g P ∧ ∀ Q, fixedPoint g Q → ∀ x, P x → Q x

theorem semanticFixed (g : Graph n) : fixedPoint g (accepted g) := by
  intro x
  have h := stepSpec g (solve g) x
  rw [fixed] at h
  exact h

theorem belowClosed (g : Graph n) (P : Fin n → Prop) (h : closed g P)
    (k : Nat) (x : Fin n) (inside : has (stage g k) x = true) : P x := by
  induction k generalizing x with
  | zero => simp [stage,bottomEmpty] at inside
  | succ k ih =>
    obtain ⟨live,defends⟩ := (stepSpec g (stage g k) x).mp inside
    apply h
    refine ⟨live,?_⟩
    intro a e
    obtain ⟨z,hz,ze⟩ := defends a e
    exact ⟨z,ih z hz,ze⟩

theorem correct (g : Graph n) : grounded g (accepted g) := by
  refine ⟨semanticFixed g,?_⟩
  intro Q hQ x hx
  exact belowClosed g Q (fun y => (hQ y).2) _ x hx

theorem unique (g : Graph n) (P : Fin n → Prop) (h : grounded g P) (x : Fin n) :
    accepted g x ↔ P x := by
  exact ⟨(correct g).2 P h.1 x,h.2 _ (semanticFixed g) x⟩

theorem conflictFree (g : Graph n) : free g (solve g) := stageFree g _

inductive Label where | inactive | inside | outside | unresolved
  deriving DecidableEq, Repr

def label (g : Graph n) (x : Fin n) : Label :=
  if !g.live x then .inactive
  else if has (solve g) x then .inside
  else if has (attacked g (solve g)) x then .outside
  else .unresolved

theorem separated (g : Graph n) (x : Fin n) :
    ¬ (accepted g x ∧ has (attacked g (solve g)) x = true) := by
  rintro ⟨hx,ox⟩
  obtain ⟨a,ha,e⟩ := (hitSpec g _ _).mp ox
  exact conflictFree g a x ha hx e

theorem outLive (g : Graph n) (x : Fin n) (h : has (attacked g (solve g)) x = true) :
    g.live x = true := by
  obtain ⟨a,_,e⟩ := (hitSpec g _ _).mp h
  simp [hit] at e
  exact e.1.2

theorem labelsCorrect (g : Graph n) (x : Fin n) :
    (label g x = .inactive ↔ g.live x = false) ∧
    (label g x = .inside ↔ accepted g x) ∧
    (label g x = .outside ↔ ∃ z, accepted g z ∧ hit g z x = true) ∧
    (label g x = .unresolved ↔ g.live x = true ∧ ¬ accepted g x ∧
      ¬ ∃ z, accepted g z ∧ hit g z x = true) := by
  have dis := separated g x
  have al : accepted g x → g.live x = true := fun h => ((semanticFixed g x).mp h).1
  have ol := outLive g x
  unfold accepted at *
  rw [← hitSpec]
  unfold label
  grind

-- Every length, including the empty network. The bound is attained by a path.
def chain (n : Nat) : Graph n :=
  ⟨fun _ => true,fun a b => decide (a.val+1 = b.val)⟩
theorem pathHit (a b : Fin n) : hit (chain n) a b = true ↔ a.val+1 = b.val := by
  simp [hit,chain]

theorem pathStage (k : Nat) (x : Fin n) :
    has (stage (chain n) k) x = true ↔ x.val % 2 = 0 ∧ x.val < 2*k := by
  induction k generalizing x with
  | zero => simp [stage,bottomEmpty]
  | succ k ih =>
    rw [stage,stepSpec]
    constructor
    · rintro ⟨_,h⟩
      by_cases first : x.val = 0
      · omega
      let a : Fin n := ⟨x.val-1,by omega⟩
      have ha : a.val+1=x.val := by dsimp [a]; omega
      obtain ⟨z,hz,e⟩ := h a ((pathHit a x).mpr ha)
      have := (ih z).mp hz
      have := (pathHit z a).mp e
      omega
    · rintro ⟨even,small⟩
      refine ⟨rfl,?_⟩
      intro a ha
      have e := (pathHit a x).mp ha
      let z : Fin n := ⟨x.val-2, by omega⟩
      refine ⟨z,(ih z).mpr ?_,(pathHit z a).mpr ?_⟩ <;> dsimp [z] <;> omega

theorem sharp (k : Nat) (h : 2*k < n) :
    stage (chain n) k ≠ stage (chain n) (k+1) := by
  let x : Fin n := ⟨2*k,h⟩
  have yes := (pathStage (k+1) x).mpr (by dsimp [x];omega)
  intro eq
  rw [← eq] at yes
  have tooSmall := ((pathStage k x).mp yes).2
  exact Nat.lt_irrefl _ tooSmall

theorem exactWorstCase (n k : Nat) :
    (∀ g : Graph n, stage g k = stage g (k+1)) ↔ (n+1)/2 ≤ k := by
  constructor
  · intro h
    have le : ¬ 2*k < n := fun bad => sharp k bad (h _)
    omega
  · intro h g
    exact bounded g k (by omega)
end Ground

namespace Ground
variable {n : Nat}
-- Optional early stop. No dependency on acyclicity or hashing.
def run (g : Graph n) : Nat → Marks n → Marks n
  | 0, s => s
  | k+1, s =>
    let t := step g s
    if t = s then s else run g k t
def early (g : Graph n) := run g ((n+1)/2) (bottom n)

theorem runExact (g : Graph n) (fuel start : Nat) :
    run g fuel (stage g start) = stage g (start + fuel) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ k ih =>
    rw [run]
    split
    · next eq => exact (steady g start (k+1) eq.symm).symm
    · change run g k (stage g (start+1)) = _
      rw [ih,show start + 1 + k = start + (k+1) by omega]

theorem earlyCorrect (g : Graph n) : early g = solve g := by
  simpa only [Nat.zero_add,stage,early,solve] using runExact g ((n+1)/2) 0

-- Scope for safe reuse: same indexed universe, equal activation and all incoming
-- effective defeats on a subset closed under attackers. An absent edge from a
-- deactivated vertex is immaterial. New nodes can occupy previously inactive slots.
def preserves (g h : Graph n) (region : Fin n → Prop) : Prop :=
  ∀ x, region x → g.live x = h.live x ∧
    (∀ a, hit g a x = hit h a x) ∧ (∀ a, hit g a x = true → region a)

theorem attackedLocal (g h : Graph n) (region : Fin n → Prop)
    (same : preserves g h region) (s t : Marks n)
    (ih : ∀ a, region a → has s a = has t a) (x : Fin n) (hx : region x) :
    has (attacked g s) x = has (attacked h t) x := by
  obtain ⟨_,edge,closed⟩ := same x hx
  apply Bool.eq_iff_iff.mpr
  rw [hitSpec,hitSpec]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,(ih a (closed a e)).symm.trans ha,(edge a).symm.trans e⟩
  · rintro ⟨a,ha,e⟩
    have e' := (edge a).trans e
    exact ⟨a,(ih a (closed a e')).trans ha,e'⟩

theorem stageLocal (g h : Graph n) (region : Fin n → Prop)
    (same : preserves g h region) (k : Nat) (x : Fin n) (hx : region x) :
    has (stage g k) x = has (stage h k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    obtain ⟨live,edge,pr⟩ := same x hx
    apply Bool.eq_iff_iff.mpr
    simp only [stage,step,defSpec]
    have aux := attackedLocal g h region same _ _ ih
    rw [live]
    constructor
    · rintro ⟨l,d⟩
      refine ⟨l,?_⟩
      intro a e
      have e' := (edge a).trans e
      exact (aux a (pr a e')).symm.trans (d a e')
    · rintro ⟨l,d⟩
      refine ⟨l,?_⟩
      intro a e
      exact (aux a (pr a e)).trans (d a ((edge a).symm.trans e))

theorem safeReuse (g h : Graph n) (region : Fin n → Prop)
    (same : preserves g h region) (x : Fin n) (hx : region x) :
    label g x = label h x := by
  have inside : ∀ a, region a → has (solve g) a = has (solve h) a :=
    stageLocal g h region same ((n+1)/2)
  have outside := attackedLocal g h region same _ _ inside x hx
  unfold label
  rw [(same x hx).1,inside x hx,outside]

-- Checking just the incoming edges of the target would miss a new attack
-- on its attacker. Same target and immediate edge, different grounded status.
def withoutDefence : Graph 3 :=
  ⟨fun _ => true,fun a b => (a.val == 1 && b.val == 2)⟩
theorem oneHopInsufficient :
    (∀ a, hit withoutDefence a 2 = hit (chain 3) a 2) ∧
    label withoutDefence 2 = .outside ∧ label (chain 3) 2 = .inside := by
  constructor
  · intro a
    apply Bool.eq_iff_iff.mpr
    rw [pathHit]
    change ((true && true && ((a.val == 1) && (2 == (2:Nat)))) = true ↔ a.val + 1 = 2)
    simp
  · decide

def duel : Graph 2 := ⟨fun _ => true,fun a b => a != b⟩
theorem cycleDoesNotChoose :
    label duel 0 = .unresolved ∧ label duel 1 = .unresolved ∧
    step duel (Vector.ofFn (fun x => x.val == 0)) = Vector.ofFn (fun x => x.val == 0) ∧
    step duel (Vector.ofFn (fun x => x.val == 1)) = Vector.ofFn (fun x => x.val == 1) := by
  decide
end Ground

-- Reproduction at lean-cn-law/lean-cn-law d47bb806b528e1f6d481365c3e7cfaa6d91db9a2.
-- Only selected computational definitions. See provenance in the report.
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
namespace Adapt
open Ground
-- Node 0 is the default route, 1 has priority over 0, 2 defeats 0, 3 defeats 1.
-- This is a compilation of local routing priorities, not a claim of legal hierarchy.
def routes (low high blockLow blockHigh : Bool) : Graph 4 where
  live i := match i.val with
    | 0 => low
    | 1 => high
    | 2 => blockLow
    | _ => blockHigh
  edge a b := (a.val == 1 && b.val == 0) || (a.val == 2 && b.val == 0) ||
    (a.val == 3 && b.val == 1)

def pairResult (low high bl bh : Bool) : Bool × Bool :=
  let res := solve (routes low high bl bh)
  (has res 0,has res 1)

theorem priorityTruth (low high bl bh : Bool) :
    pairResult low high bl bh = (low && !bl && !(high && !bh),high && !bh) := by
  cases low <;> cases high <;> cases bl <;> cases bh <;> decide

open CnLaw.Semantics.ElectronicData
def dataGraph (g : Grounds) (n : Bool) (k : Counter) : Effect :=
  let res := pairResult (ordinary g) n (k != .absentOrInsufficient) (k == .overturns)
  if res.2 then .mustConfirm else if res.1 then .mayConfirm else .review

theorem dataExact (g : Grounds) (n : Bool) (k : Counter) :
    dataGraph g n k = effect g n k := by
  unfold dataGraph effect
  rw [priorityTruth]
  cases h : ordinary g <;> cases n <;> cases k <;> rfl

open CnLaw.Semantics.ElectronicService
def serviceGraph (c : Consent) (a : Address) (d : Option Nat) (e : Evidence) : Option Basis :=
  if !c.permits then none else
    match a with
    | .supplied | .confirmed => d.map fun _ => .arrival
    | .unverified => none
    | .identifiedOnly =>
      let res := pairResult (e.readFeedback || e.otherReceiptProof)
        (e.acknowledged || e.actedOnContent) (!e.provedNonreceipt.isNone) false
      if res.2 then some .direct else if res.1 then some .presumed else none

theorem serviceExact (c : Consent) (a : Address) (d : Option Nat) (e : Evidence) :
    serviceGraph c a d e = basis c a d e := by
  cases a <;> simp only [serviceGraph,basis] <;> try rfl
  rw [priorityTruth]
  cases h : (e.acknowledged || e.actedOnContent) <;>
    cases j : (e.readFeedback || e.otherReceiptProof) <;>
    cases k : e.provedNonreceipt.isNone <;> rfl

theorem serviceDayExact (c : Consent) (a : Address) (d : Option Nat) (e : Evidence) :
    ((serviceGraph c a d e).bind fun _ => d) = serviceDay c a d e := by
  rw [serviceExact]
  rfl

-- Two-node graph. The observable is chosen separately in each legal adapter.
def challenge (base counter : Bool) : Graph 2 where
  live x := if x.val == 0 then base else counter
  edge a b := (a.val == 1 && b.val == 0)

def receiptGraph (noPeriod lists proof : Bool) :=
  has (solve (challenge (noPeriod && lists) proof)) 0

theorem receiptExact (n l p : Bool) :
    receiptGraph n l p = Receipt.receiptPresumesApparentInspection n l p := by
  cases n <;> cases l <;> cases p <;> decide

open CnLaw.Semantics.MarketDominance
def marketGraph (s : Scope) (applied proved : Bool) :=
  decide (label (challenge (s == .mayPresume && applied) proved) 0 = .outside)

theorem marketExact (s : Scope) (applied proved : Bool) :
    marketGraph s applied proved = mustNotFind s applied proved := by
  cases s <;> cases applied <;> cases proved <;> decide

theorem sameShapeDifferentConsequences :
    receiptGraph true true true = false ∧ marketGraph .mayPresume true true = true := by
  decide
end Adapt

#print axioms Ground.bottomEmpty
#print axioms Ground.hitSpec
#print axioms Ground.defSpec
#print axioms Ground.stepSpec
#print axioms Ground.hitMono
#print axioms Ground.stepMono
#print axioms Ground.ascending
#print axioms Ground.stepFree
#print axioms Ground.stageFree
#print axioms Ground.countMono
#print axioms Ground.countStrict
#print axioms Ground.proper
#print axioms Ground.disjointCount
#print axioms Ground.growth
#print axioms Ground.bounded
#print axioms Ground.fixed
#print axioms Ground.steady
#print axioms Ground.semanticFixed
#print axioms Ground.belowClosed
#print axioms Ground.correct
#print axioms Ground.unique
#print axioms Ground.conflictFree
#print axioms Ground.separated
#print axioms Ground.outLive
#print axioms Ground.labelsCorrect
#print axioms Ground.pathHit
#print axioms Ground.pathStage
#print axioms Ground.sharp
#print axioms Ground.exactWorstCase
#print axioms Ground.runExact
#print axioms Ground.earlyCorrect
#print axioms Ground.attackedLocal
#print axioms Ground.stageLocal
#print axioms Ground.safeReuse
#print axioms Ground.oneHopInsufficient
#print axioms Ground.cycleDoesNotChoose
#print axioms Adapt.priorityTruth
#print axioms Adapt.dataExact
#print axioms Adapt.serviceExact
#print axioms Adapt.serviceDayExact
#print axioms Adapt.receiptExact
#print axioms Adapt.marketExact
#print axioms Adapt.sameShapeDifferentConsequences
