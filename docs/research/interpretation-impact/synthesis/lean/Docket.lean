import CasesS3

/- Read the five coordinates of the conditional Article 32 comparison.
   Four shapes are defined by what is KNOWN, not by a docket ID. The
   original case, the justification for each known fact, and entrance to
   the rule are external. Keep consequence separate from disposition. -/
namespace S3Docket
open RuleGauge.Contest S2Route S2Future

inductive Shape where
  | signedShort | namedImpact | namedEnough | afterAwardShort
  deriving DecidableEq, Repr
structure State where
  phase : Phase
  impact : Impact
  meets : Bool
  alt : Bool
  loss : Bool
  deriving DecidableEq, Repr

def domain (m : Shape) (x : State) : Prop :=
  match m with
  | .signedShort => x.phase = .signed ∧ x.impact = .established ∧ x.meets = false
  | .namedImpact => x.phase = .named ∧ x.impact = .established
  | .namedEnough => x.phase = .named ∧ x.meets = true
  | .afterAwardShort => x.phase ≠ .beforeAward ∧ x.meets = false

inductive Direct where
  | proceed | restart | voidAward | rescind | damages | noLoss | cancel | remainder
  deriving DecidableEq, Repr
inductive Next where
  | proceed | restart | select | noMeasure | unresolved
  deriving DecidableEq, Repr

def decode : Outcome → Direct × Next
  | .continueProcess => (.proceed,.proceed)
  | .restart => (.restart,.restart)
  | .invalidateRestart => (.voidAward,.restart)
  | .invalidateReplace => (.voidAward,.select)
  | .rescindRestart => (.rescind,.restart)
  | .rescindReplace => (.rescind,.select)
  | .damagesRoute => (.damages,.unresolved)
  | .performedNoLoss => (.noLoss,.noMeasure)
  | .cancelInvalid => (.cancel,.unresolved)
  | .assessRemainder => (.remainder,.unresolved)

theorem lossless (x y : Outcome) : decode x = decode y ↔ x = y := by
  cases x <;> cases y <;> decide

def pair (x : State) : Outcome :=
  if x.impact = .none then .continueProcess
  else outcome x.phase (x.meets && x.alt) x.loss

def agreesWith (x : State) (a : Alternatives) :=
  x.meets = a.meets ∧ x.alt = !a.pool.isEmpty

theorem dispatch (e : Evidence) (s : Subject) (x : State) (a : Alternatives)
    (openGate : clearFor e) (entry : s = .procedure ∨ s = .result)
    (ok : agreesWith x a) :
    dispose e s x.phase x.impact a x.loss = .upheld (pair x) := by
  apply (gate_iff ..).mpr
  refine ⟨openGate,?_⟩
  have rep : a.replace = (a.meets && !a.pool.isEmpty) := rfl
  rcases entry with rfl | rfl <;> simp [resolve,pair,ok.1,ok.2,rep]

-- Realizable by the upstream function does not mean realized in a case.
theorem reachable (x : State) (e : Evidence) (g : clearFor e) (s : Subject)
    (h : s = .procedure ∨ s = .result) :
    ∃ a : Alternatives, agreesWith x a ∧
      dispose e s x.phase x.impact a x.loss = .upheld (pair x) := by
  let v : Bits := fun i => if i then x.alt else x.meets
  have ok : agreesWith x (realize v) :=
    ⟨(congrFun (represented v) false).symm,(congrFun (represented v) true).symm⟩
  exact ⟨_,ok,dispatch _ _ _ _ g h ok⟩

-- A downstream user requests either the direct step or the full pair.
def output (joint : Bool) (x : State) : Direct × Option Next :=
  ((decode (pair x)).1, if joint then some (decode (pair x)).2 else none)

structure Mask where
  timing : Bool := false
  effect : Bool := false
  count : Bool := false
  candidate : Bool := false
  damage : Bool := false
  deriving Repr, DecidableEq

def minimum (joint : Bool) : Shape → Mask
  | .signedShort => {}
  | .namedImpact => {count := joint, candidate := joint}
  | .namedEnough => {effect := true, candidate := joint}
  | .afterAwardShort => {timing := true, effect := true, damage := true}

def includes (q k : Mask) :=
  (k.timing = true → q.timing = true) ∧ (k.effect = true → q.effect = true) ∧
  (k.count = true → q.count = true) ∧ (k.candidate = true → q.candidate = true) ∧
  (k.damage = true → q.damage = true)
def agree (q : Mask) (x y : State) :=
  (q.timing = true → x.phase = y.phase) ∧ (q.effect = true → x.impact = y.impact) ∧
  (q.count = true → x.meets = y.meets) ∧ (q.candidate = true → x.alt = y.alt) ∧
  (q.damage = true → x.loss = y.loss)
def sufficient (joint : Bool) (m : Shape) (q : Mask) :=
  ∀ x y, domain m x → domain m y → agree q x y → output joint x = output joint y

theorem upper (b : Bool) (m : Shape) (q : Mask)
    (h : includes q (minimum b m)) : sufficient b m q := by
  intro x y a c same
  obtain ⟨hp,hi,hk,ha,hl⟩ := h
  obtain ⟨tp,ti,tk,ta,tl⟩ := same
  cases m with
  | signedShort =>
    simp [output,pair,a.1,a.2.1,a.2.2,c.1,c.2.1,c.2.2,outcome]
  | namedImpact =>
    cases b with
    | true => simp [output,pair,a.1,a.2,c.1,c.2,tk (hk rfl),ta (ha rfl),outcome]
    | false =>
      cases i : x.meets && x.alt <;> cases j : y.meets && y.alt <;>
        simp [output,pair,a.1,a.2,c.1,c.2,outcome,i,j,decode]
  | namedEnough =>
    cases b with
    | true => simp [output,pair,a.1,a.2,c.1,c.2,ti (hi rfl),ta (ha rfl),outcome]
    | false =>
      cases i : x.alt <;> cases j : y.alt <;> cases u : y.impact <;>
        simp [output,pair,a.1,a.2,c.1,c.2,ti (hi rfl),outcome,i,j,u,decode]
  | afterAwardShort =>
    simp [output,pair,a.2,c.2,tp (hp rfl),ti (hi rfl),tl (hl rfl)]

-- An adverse pair single-handedly proves a necessary query, even when
-- other coordinates are read for free. No independence assumption here.
theorem separate (b : Bool) (m : Shape) (q : Mask) (h : sufficient b m q)
    (x y : State) (a : domain m x) (c : domain m y)
    (neq : output b x ≠ output b y) : ¬agree q x y :=
  fun same => neq (h x y a c same)

def t : State := ⟨.named,.established,true,true,false⟩
def u : State := ⟨.named,.established,false,true,false⟩
def p : State := ⟨.performed,.established,false,true,false⟩

theorem lower (b : Bool) (m : Shape) (q : Mask)
    (h : sufficient b m q) : includes q (minimum b m) := by
  cases m with
  | signedShort => simp [includes, minimum]
  | namedImpact =>
    cases b with
    | false => simp [includes, minimum]
    | true =>
      have c := separate _ _ _ h t u ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by decide)
      have a := separate _ _ _ h t {t with alt := false} ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by decide)
      simp [includes,minimum,agree,t,u] at c a ⊢
      exact ⟨c,a⟩
  | namedEnough =>
    have i := separate _ _ _ h t {t with impact := .none} ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
       (by cases b <;> decide)
    simp [agree,t] at i
    cases b with
    | false => simp [includes,minimum,i]
    | true =>
      have a := separate _ _ _ h t {t with alt := false} ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by decide)
      simp [includes,minimum,i,agree,t] at a ⊢
      exact a
  | afterAwardShort =>
    have timing := separate _ _ _ h u {u with phase := .signed}
       ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ (by cases b <;> decide)
    have effect := separate _ _ _ h u {u with impact := .none}
       ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ (by cases b <;> decide)
    have damage := separate _ _ _ h p {p with loss := true}
       ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ (by cases b <;> decide)
    simp [includes,minimum,agree,u,p] at timing effect damage ⊢
    exact ⟨timing,effect,damage⟩

theorem exact (b : Bool) (m : Shape) (q : Mask) :
    sufficient b m q ↔ includes q (minimum b m) :=
  ⟨lower b m q,upper b m q⟩

theorem witness (m : Shape) : ∃ x, domain m x := by
  cases m with
  | signedShort => exact ⟨{u with phase := .signed},rfl,rfl,rfl⟩
  | namedImpact => exact ⟨t,rfl,rfl⟩
  | namedEnough => exact ⟨t,rfl,rfl⟩
  | afterAwardShort => exact ⟨u,by decide,rfl⟩

-- Conditional statement ONLY about an admitted act by the original
-- successful supplier. Do not recover any of those inputs from a later
-- instruction to replace. Preserve both projections, including disagreement.
def exposure (acts : List SupplierAct) :=
  (supplier acts {} 0 false false).invalid

theorem independent_invalidity (acts : List SupplierAct)
    (found : SupplierAct.falseBid true ∈ acts) :
    exposure acts = true := by
  apply (invalidity_iff ..).mpr
  exact Or.inl ⟨_,found,rfl⟩

theorem double_read :
    let a : State := {t with impact := .none}
    let b : State := {t with alt := false}
    domain .namedEnough a ∧ domain .namedEnough b ∧ domain .namedEnough t ∧
    exposure [.falseBid true] = true ∧
    pair a = .continueProcess ∧ pair b = .invalidateRestart ∧
    pair t = .invalidateReplace ∧
    output false b = output false t ∧ output true b ≠ output true t := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,by decide⟩
end S3Docket
