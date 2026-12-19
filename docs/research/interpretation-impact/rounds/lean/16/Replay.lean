namespace CnLaw.Semantics.LiquidatedDamagesAdjustment

/-- 当事人对违约金提出的调整请求类型（《民法典》第 585 条第 2 款）。 -/
inductive AdjustmentRequest where
  | none : AdjustmentRequest
  | increase : AdjustmentRequest
  | decrease : AdjustmentRequest
  deriving Repr, DecidableEq

/-- 守约方在第 588 条下择一主张的救济路径。 -/
inductive RemedyChoice where
  | depositClause : RemedyChoice
  | liquidatedDamages : RemedyChoice
  deriving Repr, DecidableEq

/-- 违约金调整核验输入参数（金额单位：分）。
- `agreedLdFen : Option Nat`：合同约定的违约金数额；`none` 表示未约定违约金条款；
- `actualLossFen : Nat`：经认定的违约造成实际损失（第 584 条基础）；
- `request : AdjustmentRequest`：当事人提出的增减请求；
- `noAdjustmentClause : Bool`：合同中是否写有“不得对违约金进行调整”的排除条款（解释第 64 条第 3 款）；
- `maliciousBreach : Bool`：违约方是否构成恶意违约（解释第 65 条第 3 款）。
-/
structure LdAdjustmentInput where
  agreedLdFen : Option Nat
  actualLossFen : Nat
  request : AdjustmentRequest
  noAdjustmentClause : Bool
  maliciousBreach : Bool
  /-- Amount fixed by the court or arbitral body, in fen, when adjustment was requested. -/
  awardFen : Option Nat
  deriving Repr, DecidableEq

/-- 精确整数判定约定的违约金是否“超过造成损失的百分之三十”（无浮点/整除截断误差）。

法条原文（`corpus/civil_code_contract_general_interp.md` 第六十五条第二款）：
“约定的违约金超过造成损失的百分之三十的，人民法院一般可以认定为过分高于造成的损失。”

建模前提：
- 以交叉乘法 `10 * agreedFen > 13 * actualLossFen` 精确判定“严格超过 130%”；
- 恰好等于 130%（`10 * agreedFen = 13 * actualLossFen`）未超过本款的一般判断基准。
-/
def isExcessiveLd (agreedFen actualLossFen : Nat) : Bool :=
  10 * agreedFen > 13 * actualLossFen

/-- 130% 参考线的整数分表示（整分向下取整，满足 `10 * baseline ≤ 13 * actualLossFen`）。 -/
def baselineCap130Fen (actualLossFen : Nat) : Nat :=
  (13 * actualLossFen) / 10

/-- Art. 585(2). The adjudicated award is an external input. Check the
    direction against the request; the unadjusted amount can be upheld.
    With no request the agreed amount stands. Missing disputed outcomes
    remain unknown. Art. 64(3) bars relying solely on an exclusion clause. -/
def adjustedLdReferenceFen (inp : LdAdjustmentInput) : Option Nat := do
  let agreed ← inp.agreedLdFen
  match inp.request with
  | .none => return agreed
  | .increase =>
    let award ← inp.awardFen
    if agreed ≤ award then some award else none
  | .decrease =>
    let award ← inp.awardFen
    if award ≤ agreed then some award else none

/-- The malicious-breach circumstance in Art. 65(3) indicates the ordinary
    response to a reduction request. It does not fix the adjudicated award. -/
def ordinarilyDenyReduction (inp : LdAdjustmentInput) : Bool :=
  inp.request == .decrease && inp.maliciousBreach

theorem art64_exclusion_alone_does_not_change_award (inp : LdAdjustmentInput) :
    adjustedLdReferenceFen {inp with noAdjustmentClause := true} =
    adjustedLdReferenceFen {inp with noAdjustmentClause := false} := rfl

theorem art65_high_reference_iff (agreed loss : Nat) :
    isExcessiveLd agreed loss = true ↔ 13 * loss < 10 * agreed := by
  simp [isExcessiveLd]

theorem art65_reference_floor (loss : Nat) :
    10 * baselineCap130Fen loss ≤ 13 * loss ∧
    13 * loss < 10 * (baselineCap130Fen loss + 1) := by
  unfold baselineCap130Fen
  omega

theorem art585_decrease_award_iff (agreed loss award result : Nat) (excluded malicious : Bool) :
    adjustedLdReferenceFen ⟨some agreed, loss, .decrease, excluded, malicious, some award⟩ =
      some result ↔ award ≤ agreed ∧ result = award := by
  by_cases h : award ≤ agreed <;> simp [adjustedLdReferenceFen, h, eq_comm]

end CnLaw.Semantics.LiquidatedDamagesAdjustment
/-! 同一可见输入对应两个不同答案时，无法仅从该输入还原全部答案。 -/

namespace CnLaw.Examples.GuidingCases

/-- Two indistinguishable states with different answers refute every deterministic
    exact classifier using just that observation. No assumption on implementation. -/
theorem observation_limit {X O Y : Type} (observe : X → O) (target : X → Y)
    (x y : X) (same : observe x = observe y) (diff : target x ≠ target y) :
    ¬ ∃ predict : O → Y, ∀ s, predict (observe s) = target s := by
  rintro ⟨predict, correct⟩
  apply diff
  rw [← correct x, ← correct y, same]

end CnLaw.Examples.GuidingCases

/-! 民法典第585条及合同编通则解释第65条的对照。金额单位为分，不倒推原案。 -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/-- Current upstream direction check. Loss and exclusion clause are arbitrary
    parameters, not reconstructed historical findings. -/
def reduction (amount loss : Nat) (excluded malicious : Bool) (award : Option Nat) :
    LdAdjustmentInput := ⟨some amount, loss, .decrease, excluded, malicious, award⟩

theorem upstream_direction_only (amount loss award : Nat) (excluded bad : Bool) :
    adjustedLdReferenceFen (reduction amount loss excluded bad (some award)) = some award ↔
      award ≤ amount := by
  simpa [reduction] using art585_decrease_award_iff amount loss award award excluded bad

theorem upstream_no_award (a l : Nat) (x b : Bool) :
    adjustedLdReferenceFen (reduction a l x b none) = none := by rfl

theorem ordinary_is_not_a_computed_award (loss : Nat) (x : Bool) :
    ordinarilyDenyReduction (reduction 80000000 loss x true none) = true ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true none) = none ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true (some 80000000)) = some 80000000 ∧
    adjustedLdReferenceFen (reduction 80000000 loss x true (some 79000000)) = some 79000000 := by
  exact ⟨rfl, rfl, (upstream_direction_only ..).2 (by decide),
    (upstream_direction_only ..).2 (by decide)⟩

end CnLaw.Examples.GuidingCases

/-! 指导案例90号，横道上的停步与明确示意。只检验停车让行这一项。
https://www.court.gov.cn/fabu/xiangqing/74122.html -/

namespace CnLaw.Examples.GuidingCases

/- GC90. Vehicle approaching an unsignalised crossing, pedestrian on the
   crossing. Only the stop-and-yield trigger, not all road safety duties.
   'signal' means an established explicit invitation to pass first. -/
inductive Motion where
  | walking | haltedByCar | waiting
  deriving DecidableEq, Repr
structure Encounter where
  motion : Motion
  signal : Bool
  deriving DecidableEq, Repr

def moving (e : Encounter) : Bool := decide (e.motion = .walking)
def stopDuty (e : Encounter) : Bool :=
  match e.motion with
  | .walking | .haltedByCar | .waiting => !e.signal

def gc90 : Encounter := ⟨.haltedByCar, false⟩
def invited : Encounter := ⟨.waiting, true⟩
def stoppedByApproach (e : Encounter) := {e with motion := .haltedByCar}

theorem case90 : moving gc90 = false ∧ stopDuty gc90 = true ∧
    stopDuty invited = false ∧ stopDuty ⟨.waiting, false⟩ = true := by decide

/-- Hold location and the exception fixed. No inference of intent. -/
theorem forced_stop_preserves_duty (e : Encounter) :
    stopDuty (stoppedByApproach e) = stopDuty e := by
  rcases e with ⟨m, s⟩
  cases m <;> cases s <;> decide

theorem motion_only_impossible :
    ¬ ∃ f : Bool → Bool, ∀ e, f (moving e) = stopDuty e :=
  observation_limit moving stopDuty gc90 invited (by decide) (by decide)

/-- The general criterion for any proposed feature set: no loss of information
    about the exception. We only require correctness on reachable observations. -/
theorem signal_necessary_sufficient {O : Type} (obs : Encounter → O) :
    (∃ f : O → Bool, ∀ e, f (obs e) = stopDuty e) ↔
    (∃ g : O → Bool, ∀ e, g (obs e) = e.signal) := by
  have law (e : Encounter) : stopDuty e = !e.signal := by
    rcases e with ⟨m, s⟩
    cases m <;> rfl
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun x => !(f x), fun e => by simp [hf, law]⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun x => !(g x), fun e => by simp [hg, law]⟩

/-- none = exception status unverified. Distinguish from verified absence. -/
def assess90 (s : Option Bool) : Option Bool := s.map (!·)
def matches90 (s : Option Bool) (e : Encounter) : Prop :=
  s = none ∨ s = some e.signal

theorem evidence90_exact (s : Option Bool) (b : Bool) :
    assess90 s = some b ↔ (∀ e, matches90 s e → stopDuty e = b) := by
  constructor
  · intro h e he
    rcases e with ⟨m, signal⟩
    rcases he with h0 | h1
    · simp [h0, assess90] at h
    · rw [h1] at h
      cases m <;> simpa [assess90, stopDuty] using h
  · intro all
    cases s with
    | none =>
      have t := all gc90 (Or.inl rfl)
      have f := all invited (Or.inl rfl)
      exact False.elim ((by decide : stopDuty gc90 ≠ stopDuty invited) (t.trans f.symm))
    | some v =>
      have h := all ⟨.waiting, v⟩ (Or.inr rfl)
      simp [assess90, ← h, stopDuty]

/-- Even a whole sequence of moving/still readings can be identical. The
    two endings share the same stationary posture; only one has a signal.
    The prefix denotes earlier readings in the same encounter. -/
def motionStream (h : List Bool × Encounter) := h.1 ++ [moving h.2]
theorem whole_motion_history_insufficient (history : List Bool) :
    ¬ ∃ f : List Bool → Bool, ∀ e : Encounter,
      f (motionStream (history, e)) = stopDuty e := by
  rintro ⟨predict, correct⟩
  have a := correct gc90
  have b := correct invited
  have eq : motionStream (history, gc90) = motionStream (history, invited) := rfl
  rw [eq, b] at a
  exact (by decide : stopDuty invited ≠ stopDuty gc90) a

/- GC90. Each entry is one relevant pedestrian on this crossing.
   Unknown invitation cannot negate an established duty to another person. -/
def group90 (crossing : Option Bool) (signals : List (Option Bool)) : Option Bool :=
  if crossing != some true || signals.isEmpty then none
  else if some false ∈ signals then some true
  else if none ∈ signals then none else some false

theorem one90 (s : Option Bool) : group90 (some true) [s] = assess90 s := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

theorem any90 (xs : List (Option Bool)) (h : some false ∈ xs) :
    group90 (some true) xs = some true := by
  cases xs with
  | nil => simp at h
  | cons a xs => simp only [group90, h]; rfl

theorem controls90 :
    group90 (some true) [some true, some false] = some true ∧
    group90 (some true) [some true, none] = none ∧
    group90 (some true) [some true, some true] = some false ∧
    group90 none [some false] = none ∧ group90 (some true) [] = none := by decide

end CnLaw.Examples.GuidingCases

/-! 指导案例166号，区分违背诚信的认定与违约金数额核对。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/331171.html -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/- GC166: valid debt settlement specifying release and penalty, other party
   obtained release as agreed, debtor did not perform in breach of good faith,
   reduction requested in the settlement penalty litigation.
   None means this precedent alone gives no disposition. -/
structure Settlement where
  scopedAgreement : Bool
  releaseObtained : Bool
  nonperformance : Bool
  badFaithFound : Bool
  reductionRequested : Bool
  deriving DecidableEq

def fits166 (s : Settlement) : Bool :=
  s.scopedAgreement && s.releaseObtained && s.nonperformance &&
    s.badFaithFound && s.reductionRequested

def unchanged166 (s : Settlement) (amount : Nat) : Option Nat :=
  if fits166 s then some amount else none
def gc166 : Settlement := ⟨true, true, true, true, true⟩

theorem scope166_exact (s : Settlement) (amount result : Nat) :
    unchanged166 s amount = some result ↔
    s.scopedAgreement ∧ s.releaseObtained ∧ s.nonperformance ∧
    s.badFaithFound ∧ s.reductionRequested ∧ amount = result := by
  simp [unchanged166, fits166, and_assoc]

theorem case166 : unchanged166 gc166 80000000 = some 80000000 ∧
    unchanged166 {gc166 with badFaithFound := false} 80000000 = none ∧
    unchanged166 {gc166 with releaseObtained := false} 80000000 = none := by decide

/-- Can't infer applicability from contract, release, breach and request alone. -/
def visible166 (s : Settlement) :=
  (s.scopedAgreement, s.releaseObtained, s.nonperformance, s.reductionRequested)
theorem no_automatic_bad_faith :
    ¬ ∃ f : (Bool × Bool × Bool × Bool) → Bool, ∀ s, f (visible166 s) = fits166 s :=
  observation_limit visible166 fits166 gc166 {gc166 with badFaithFound := false}
    (by decide) (by decide)

/- GC166. Confirmation of a matching stipulated amount, never an award. -/
structure Link166 where
  facts : Settlement
  validSettlement : Option Bool
  releaseByAgreedApplication : Option Bool
  breachTriggersClause : Option Bool
  clauseFen : Option Nat
  claimedFen : Option Nat

def confirmed166 (r : Link166) (proposed : Nat) : Option Nat :=
  if r.validSettlement = some true ∧ r.releaseByAgreedApplication = some true ∧
     r.breachTriggersClause = some true ∧ r.clauseFen = some proposed ∧
     r.claimedFen = some proposed then unchanged166 r.facts proposed else none

theorem amount_bound (r : Link166) (p v : Nat) (h : confirmed166 r p = some v) :
    r.clauseFen = some v ∧ r.claimedFen = some v ∧ fits166 r.facts = true := by
  unfold confirmed166 unchanged166 at h
  split at h
  · rename_i ok
    split at h
    · simp only [Option.some.injEq] at h
      subst v
      exact ⟨ok.2.2.2.1, ok.2.2.2.2, by assumption⟩
    · contradiction
  · contradiction

def linked166 : Link166 := ⟨gc166, some true, some true, some true, some 80000000, some 80000000⟩
theorem controls166 :
    confirmed166 linked166 80000000 = some 80000000 ∧
    confirmed166 linked166 80000001 = none ∧
    confirmed166 {linked166 with releaseByAgreedApplication := none} 80000000 = none ∧
    confirmed166 {linked166 with breachTriggersClause := some false} 80000000 = none ∧
    confirmed166 {linked166 with claimedFen := some 79999999} 80000000 = none := by decide

/-- 在原案金额上接入现行模型，区分通常方向和外部认定的金额。 -/
theorem linked_direction166 (loss : Nat) (excluded : Bool) :
    confirmed166 linked166 80000000 = some 80000000 ∧
    ordinarilyDenyReduction (reduction 80000000 loss excluded linked166.facts.badFaithFound none) = true ∧
    adjustedLdReferenceFen (reduction 80000000 loss excluded linked166.facts.badFaithFound none) = none :=
  ⟨controls166.1, rfl, rfl⟩

end CnLaw.Examples.GuidingCases

/-! 指导案例178号，先区分行为类别和责任，再检验海域使用管理法第42条的通常倍数。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/334741.html -/

namespace CnLaw.Examples.GuidingCases

/- GC178. The statutory numerical range is for an established act of illegal
   enclosure/reclamation here. Hold other special regimes outside the test.
   No multiplier or monetary choice is predicted by the model. -/
def band (base fine : Nat) : Prop := 10 * base ≤ fine ∧ fine ≤ 20 * base
instance (base fine : Nat) : Decidable (band base fine) := by unfold band; infer_instance

def fine178 : Nat := 256770000
def base178 : Nat := 17118000

theorem recover_base178 (base : Nat) :
    15 * base = fine178 ↔ base = base178 := by unfold fine178 base178; omega

theorem case178 :
    band base178 fine178 ∧ 10 * base178 = 171180000 ∧
    20 * base178 = 342360000 ∧ 15 * base178 = fine178 ∧
    band base178 (fine178 - 1) ∧ band base178 (fine178 + 1) := by decide

theorem reclamation_boundaries (base : Nat) (positive : 0 < base) :
    ¬ band base (10 * base - 1) ∧ band base (10 * base) ∧
    band base (20 * base) ∧ ¬ band base (20 * base + 1) := by
  unfold band
  omega

/-- One complete enumeration by index, no claim that all amounts are legally
    selectable. Zero base is a degenerate arithmetic case. -/
theorem band_index (base fine : Nat) :
    band base fine ↔ ∃ k : Nat, k ≤ 10 * base ∧ fine = 10 * base + k := by
  unfold band
  constructor
  · intro h
    exact ⟨fine - 10 * base, by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    omega

theorem band_nonunique_iff (base : Nat) :
    (∃ x y, band base x ∧ band base y ∧ x ≠ y) ↔ 0 < base := by
  unfold band
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    omega
  · intro pos
    exact ⟨10 * base, 20 * base, by omega, by omega, by omega⟩

/-- If only lower/upper bounds on a positive assessment base are available,
    the range test robustly succeeds precisely on this intersection. -/
theorem robust_band (lo hi fine : Nat) (valid : lo ≤ hi) :
    (∀ b, lo ≤ b → b ≤ hi → band b fine) ↔
    10 * hi ≤ fine ∧ fine ≤ 20 * lo := by
  unfold band
  constructor
  · intro h
    exact ⟨(h hi valid (by omega)).1, (h lo (by omega) valid).2⟩
  · intro h b l r
    omega

theorem common_amount_exists (lo hi : Nat) (valid : lo ≤ hi) :
    (∃ fine, ∀ b, lo ≤ b → b ≤ hi → band b fine) ↔ hi ≤ 2 * lo := by
  constructor
  · rintro ⟨fine, h⟩
    have inter := (robust_band lo hi fine valid).mp h
    omega
  · intro h
    exact ⟨10 * hi, (robust_band lo hi _ valid).mpr (by omega)⟩

theorem inverse178 (base : Nat) :
    band base fine178 ↔ 12838500 ≤ base ∧ base ≤ 25677000 := by
  unfold band fine178
  omega

/-- Independent acts as found by the court. No inference of joint liability
    from failure of this test. Earlier activity is not a mitigation ground.
    This checks a recorded response to required mitigation, not its adequacy. -/
structure Record178 where
  base : Nat
  fine : Nat
  earlierActivity : Bool
  noJointIntent : Bool
  separateActs : Bool
  distinctHarm : Bool
  ownReliefGround : Option Bool
  reliefAddressed : Option Bool
  deriving DecidableEq

def gc178 : Record178 :=
  ⟨base178, fine178, true, true, true, true, some false, none⟩

/- All fields represent established facts unless explicitly unknown.
   No inference from mere lack of evidence. Money is in fen. -/
inductive Permit where
  | absent | fraudulent | authorized | unknown
  deriving DecidableEq, Repr
inductive Activity where
  | ordinaryIllegalOccupation | enclosureOrReclamation | other | unknown
  deriving DecidableEq, Repr
inductive Check where
  | missing | outsideScope | reliefOmitted | separateReview | inRange | outOfRange
  deriving DecidableEq, Repr

def range42 (a : Activity) (base fine : Nat) : Check :=
  match a with
  | .unknown => .missing
  | .other => .outsideScope
  | .ordinaryIllegalOccupation =>
    if 5 * base ≤ fine ∧ fine ≤ 15 * base then .inRange else .outOfRange
  | .enclosureOrReclamation => if band base fine then .inRange else .outOfRange

/-- Only use the prior-actor reasoning from GC178 for enclosure/reclamation.
    Ordinary occupation needs its own independent attribution. -/
def check178 (p : Permit) (a : Activity) (attributed liable : Option Bool)
    (r : Record178) : Check :=
  match p, a with
  | .authorized, _ | _, .other => .outsideScope
  | .unknown, _ | _, .unknown => .missing
  | _, _ =>
    match attributed, liable, r.ownReliefGround with
    | some false, _, _ | _, some false, _ => .outsideScope
    | some true, some true, some true =>
      match r.reliefAddressed with
      | none => .missing
      | some false => .reliefOmitted
      | some true => .separateReview
    | some true, some true, some false =>
      if r.base = 0 then .missing
      else if r.earlierActivity && (a == .ordinaryIllegalOccupation ||
              !(r.noJointIntent && r.separateActs && r.distinctHarm))
        then .separateReview
        else range42 a r.base r.fine
    | _, _, _ => .missing

/-- 对照输入，固定未经批准、主体归责及其他可罚前提均已核实。 -/
def screened (a : Activity) (r : Record178) :=
  check178 .absent a (some true) (some true) r

theorem kinds_differ (r : Record178) (pos : 0 < r.base)
    (single : r.earlierActivity = false) (normal : r.ownReliefGround = some false)
    (lo : 15 * r.base < r.fine) (hi : r.fine ≤ 20 * r.base) :
    screened .ordinaryIllegalOccupation r = .outOfRange ∧
    screened .enclosureOrReclamation r = .inRange := by
  simp [screened, check178, single, normal, Nat.ne_of_gt pos, range42, band, hi,
    Nat.not_le_of_lt lo, show 10 * r.base ≤ r.fine by omega]

theorem exact_ordinary (b f : Nat) :
    range42 .ordinaryIllegalOccupation b f = .inRange ↔ 5 * b ≤ f ∧ f ≤ 15 * b := by
  simp [range42]

theorem exact_special (b f : Nat) :
    range42 .enclosureOrReclamation b f = .inRange ↔ band b f := by
  simp [range42]

theorem unknown_kind (r : Record178) :
    screened .unknown r = .missing := by rfl

def single16 := {gc178 with earlierActivity := false, fine := 16 * base178}
theorem controls178 :
    band single16.base single16.fine ∧
    screened .ordinaryIllegalOccupation single16 = .outOfRange ∧
    screened .enclosureOrReclamation single16 = .inRange ∧
    screened .enclosureOrReclamation gc178 = .inRange ∧
    check178 .fraudulent .enclosureOrReclamation (some true) (some true) gc178 = .inRange ∧
    check178 .authorized .enclosureOrReclamation (some true) (some true) gc178 = .outsideScope ∧
    check178 .absent .enclosureOrReclamation (some true) none gc178 = .missing ∧
    screened .enclosureOrReclamation {gc178 with base := 0, fine := 0} = .missing ∧
    screened .enclosureOrReclamation {gc178 with separateActs := false} = .separateReview ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true} = .missing ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true, reliefAddressed := some false} = .reliefOmitted ∧
    screened .enclosureOrReclamation {gc178 with ownReliefGround := some true, reliefAddressed := some true} = .separateReview ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 5 * base178} = .inRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 5 * base178 - 1} = .outOfRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 15 * base178} = .inRange ∧
    screened .ordinaryIllegalOccupation {single16 with fine := 15 * base178 + 1} = .outOfRange := by decide

/-- 在围填海分支，先行者的存在不会改变已认定相互独立的后行者的筛查结果。 -/
theorem independent_prior_actor (r : Record178)
    (hi : r.noJointIntent) (ha : r.separateActs) (hd : r.distinctHarm) :
    screened .enclosureOrReclamation {r with earlierActivity := true} =
    screened .enclosureOrReclamation {r with earlierActivity := false} := by
  simp [screened, check178, hi, ha, hd]

theorem passes178_iff (r : Record178) :
    screened .enclosureOrReclamation r = .inRange ↔
    r.ownReliefGround = some false ∧ r.base ≠ 0 ∧
    (r.earlierActivity = false ∨ (r.noJointIntent ∧ r.separateActs ∧ r.distinctHarm)) ∧
    band r.base r.fine := by
  cases h : r.ownReliefGround with
  | none => simp [screened, check178, h]
  | some present =>
    cases present with
    | true => rcases k : r.reliefAddressed with _ | (_ | _) <;> simp [screened, check178, h, k]
    | false =>
      by_cases z : r.base = 0
      · simp [screened, check178, h, z]
      cases prior : r.earlierActivity <;>
        simp [screened, check178, h, z, prior, range42, and_assoc]
      split <;> simp_all [and_assoc]
      intro hi ha hd
      simp_all

theorem amount_only_impossible :
    ¬ ∃ f : Nat × Nat → Check, ∀ r : Record178,
      f (r.base, r.fine) = screened .enclosureOrReclamation r :=
  observation_limit (fun r : Record178 => (r.base, r.fine))
    (screened .enclosureOrReclamation) gc178
    {gc178 with ownReliefGround := some true, reliefAddressed := some false}
    (by decide) (by decide)

end CnLaw.Examples.GuidingCases

/-! 指导案例189号，排他约定与获益参考的适用范围。金额单位为分。
https://www.court.gov.cn/fabu/xiangqing/382481.html -/

namespace CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment

/- GC189. Current-law diagnostic, not a retroactive application. A bounded
   loss interval is optional evidence, not supplied by the actual judgment. -/
def checkRange (a lo hi : Nat) : Option Bool :=
  if lo > hi then none
  else if isExcessiveLd a hi then some true
  else if isExcessiveLd a lo then none else some false

theorem range_exact (a lo hi : Nat) (b : Bool) :
    checkRange a lo hi = some b ↔
      lo ≤ hi ∧ ∀ l, lo ≤ l → l ≤ hi → isExcessiveLd a l = b := by
  constructor
  · intro h
    unfold checkRange at h
    split at h
    · contradiction
    · rename_i valid
      refine ⟨by omega, ?_⟩
      intro l low high
      split at h
      · rename_i hh
        have hh' := (art65_high_reference_iff a hi).mp hh
        have eq := Option.some.inj h
        rw [← eq, art65_high_reference_iff]
        omega
      · split at h
        · contradiction
        · rename_i hl
          rw [art65_high_reference_iff] at hl
          have eq := Option.some.inj h
          rw [← eq, Bool.eq_false_iff]
          intro hBad
          have := (art65_high_reference_iff a l).mp hBad
          omega
  · rintro ⟨valid, h⟩
    have low := h lo (by omega) valid
    have high := h hi valid (by omega)
    cases b <;> simp [checkRange, Nat.not_lt_of_le valid, low, high]

theorem unknown_straddles (a lo hi : Nat) (valid : lo ≤ hi) :
    checkRange a lo hi = none ↔ 13 * lo < 10 * a ∧ 10 * a ≤ 13 * hi := by
  unfold checkRange
  rw [ite_eq_right (Nat.not_lt_of_le valid)]
  simp only [art65_high_reference_iff]
  split
  · simp; omega
  · split <;> simp <;> omega

/-- At every (even zero) loss the first whole fen above 130% changes
    the general reference test. It is not a mandatory award cap. -/
theorem one_fen (l : Nat) :
    isExcessiveLd (baselineCap130Fen l) l = false ∧
    isExcessiveLd (baselineCap130Fen l + 1) l = true := by
  rw [Bool.eq_false_iff, art65_high_reference_iff]
  unfold Ne
  rw [art65_high_reference_iff]
  unfold baselineCap130Fen
  omega

/-- Fixed part of the clause alone: 50 million yuan. The total contains
    additional components. The final claim (3 million) is not the clause. -/
def fixed189 : Nat := 5000000000
def claim189 : Nat := 300000000
def award189 : Nat := 260000000
def fees189 : Nat := 111166100

theorem substituted_fee_error :
    baselineCap130Fen fees189 = 144515930 ∧
    award189 - baselineCap130Fen fees189 = 115484070 ∧
    award189 < claim189 ∧ claim189 < fixed189 := by decide

/-- Two hypothetical completions of the missing loss, same visible fee and
    same contractual amount. They differ even by one fen of the loss. -/
def seen189 (p : Nat × Nat × Nat) := (p.1, p.2.1)
def ref189 (p : Nat × Nat × Nat) := isExcessiveLd p.2.1 p.2.2
theorem fee_and_clause_do_not_identify_threshold :
    ¬ ∃ f : Nat × Nat → Bool, ∀ p, f (seen189 p) = ref189 p :=
  observation_limit seen189 ref189 (fees189, 5200000000, 3999999999)
    (fees189, 5200000000, 4000000000) (by decide) (by decide)

/-- Diagnostic interval only. Not a finding on the amount of the actual loss. -/
theorem interval_controls :
    checkRange 5200000000 3999999999 4000000000 = none ∧
    checkRange 5200000000 0 3999999999 = some true ∧
    checkRange 5200000000 4000000000 4100000000 = some false ∧
    checkRange 5200000000 2 1 = none := by decide

/-- The extra claim check is an experiment on this claim, not part of the
    upstream function. Passing both screens is not a ruling of lawfulness. -/
def passes189 (agreed loss candidate : Nat) (x b : Bool) : Prop :=
  candidate ≤ claim189 ∧
  adjustedLdReferenceFen (reduction agreed loss x b (some candidate)) = some candidate

theorem screening189_exact (a l c : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    passes189 a l c x b ↔ c ≤ claim189 := by
  rw [passes189, upstream_direction_only]
  unfold fixed189 at ha
  unfold claim189
  omega

theorem nonunique189 (a l : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    passes189 a l award189 x b ∧ passes189 a l (award189 - 1) x b ∧
    award189 ≠ award189 - 1 ∧ ¬ passes189 a l (claim189 + 1) x b := by
  simp only [screening189_exact _ _ _ _ _ ha]
  decide

/- GC189. Separate breach from permission to consider actual benefit.
   No calculation of loss or award. -/
structure Stream189 where
  activeExclusive : Option Bool
  similarElsewhere : Option Bool
  consent : Option Bool
  reductionRequested : Option Bool
  lossHardToDetermine : Option Bool
  benefitEstablished : Option Bool

inductive Route189 where
  | missing | outside | breachOnly | benefitEvidenceNeeded | mayConsiderBenefit
  deriving DecidableEq, Repr

def route189 (r : Stream189) : Route189 :=
  match r.activeExclusive, r.similarElsewhere, r.consent with
  | some false, _, _ | _, some false, _ | _, _, some true => .outside
  | some true, some true, some false =>
    match r.reductionRequested, r.lossHardToDetermine with
    | some false, _ | _, some false => .breachOnly
    | some true, some true =>
      if r.benefitEstablished = some true then .mayConsiderBenefit else .benefitEvidenceNeeded
    | _, _ => .missing
  | _, _, _ => .missing

theorem benefit_scope (r : Stream189) :
    route189 r = .mayConsiderBenefit ↔
    r.activeExclusive = some true ∧ r.similarElsewhere = some true ∧
    r.consent = some false ∧ r.reductionRequested = some true ∧
    r.lossHardToDetermine = some true ∧ r.benefitEstablished = some true := by
  unfold route189
  split <;> simp_all
  all_goals split <;> simp_all

def sample189 : Stream189 := ⟨some true, some true, some false, some true, some true, some true⟩
theorem controls189 :
    route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with consent := some true} = .outside ∧
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with lossHardToDetermine := some false} = .breachOnly ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

/-- Only the benefit-reference experiment. Loss is a hypothetical input. -/
def guarded189 (r : Stream189) (a l c : Nat) (x b : Bool) : Prop :=
  route189 r = .mayConsiderBenefit ∧ passes189 a l c x b

theorem consent_blocks189 (r : Stream189) (a l c : Nat) (x b : Bool) :
    ¬ guarded189 {r with consent := some true} a l c x b := by
  intro h
  have hc := (benefit_scope _).mp h.1
  cases hc.2.2.1

theorem linked_screen189 (a l c : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    guarded189 sample189 a l c x b ↔ c ≤ claim189 := by
  rw [guarded189, screening189_exact a l c x b ha]
  exact and_iff_right (by decide)

/-- 同一组可参考获益的假设条件，即使加入诉请上限也不能唯一还原判额。 -/
theorem guarded_nonunique189 (a l : Nat) (x b : Bool) (ha : fixed189 ≤ a) :
    guarded189 sample189 a l award189 x b ∧
    guarded189 sample189 a l (award189 - 1) x b ∧
    award189 ≠ award189 - 1 ∧ ¬ guarded189 sample189 a l (claim189 + 1) x b := by
  simp only [linked_screen189 _ _ _ _ _ ha]
  decide

end CnLaw.Examples.GuidingCases

#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art64_exclusion_alone_does_not_change_award
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art65_high_reference_iff
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art65_reference_floor
#print axioms CnLaw.Semantics.LiquidatedDamagesAdjustment.art585_decrease_award_iff
#print axioms CnLaw.Examples.GuidingCases.observation_limit
#print axioms CnLaw.Examples.GuidingCases.upstream_direction_only
#print axioms CnLaw.Examples.GuidingCases.upstream_no_award
#print axioms CnLaw.Examples.GuidingCases.ordinary_is_not_a_computed_award
#print axioms CnLaw.Examples.GuidingCases.case90
#print axioms CnLaw.Examples.GuidingCases.forced_stop_preserves_duty
#print axioms CnLaw.Examples.GuidingCases.motion_only_impossible
#print axioms CnLaw.Examples.GuidingCases.signal_necessary_sufficient
#print axioms CnLaw.Examples.GuidingCases.evidence90_exact
#print axioms CnLaw.Examples.GuidingCases.whole_motion_history_insufficient
#print axioms CnLaw.Examples.GuidingCases.one90
#print axioms CnLaw.Examples.GuidingCases.any90
#print axioms CnLaw.Examples.GuidingCases.controls90
#print axioms CnLaw.Examples.GuidingCases.scope166_exact
#print axioms CnLaw.Examples.GuidingCases.case166
#print axioms CnLaw.Examples.GuidingCases.no_automatic_bad_faith
#print axioms CnLaw.Examples.GuidingCases.amount_bound
#print axioms CnLaw.Examples.GuidingCases.controls166
#print axioms CnLaw.Examples.GuidingCases.linked_direction166
#print axioms CnLaw.Examples.GuidingCases.recover_base178
#print axioms CnLaw.Examples.GuidingCases.case178
#print axioms CnLaw.Examples.GuidingCases.reclamation_boundaries
#print axioms CnLaw.Examples.GuidingCases.band_index
#print axioms CnLaw.Examples.GuidingCases.band_nonunique_iff
#print axioms CnLaw.Examples.GuidingCases.robust_band
#print axioms CnLaw.Examples.GuidingCases.common_amount_exists
#print axioms CnLaw.Examples.GuidingCases.inverse178
#print axioms CnLaw.Examples.GuidingCases.kinds_differ
#print axioms CnLaw.Examples.GuidingCases.exact_ordinary
#print axioms CnLaw.Examples.GuidingCases.exact_special
#print axioms CnLaw.Examples.GuidingCases.unknown_kind
#print axioms CnLaw.Examples.GuidingCases.controls178
#print axioms CnLaw.Examples.GuidingCases.independent_prior_actor
#print axioms CnLaw.Examples.GuidingCases.passes178_iff
#print axioms CnLaw.Examples.GuidingCases.amount_only_impossible
#print axioms CnLaw.Examples.GuidingCases.range_exact
#print axioms CnLaw.Examples.GuidingCases.unknown_straddles
#print axioms CnLaw.Examples.GuidingCases.one_fen
#print axioms CnLaw.Examples.GuidingCases.substituted_fee_error
#print axioms CnLaw.Examples.GuidingCases.fee_and_clause_do_not_identify_threshold
#print axioms CnLaw.Examples.GuidingCases.interval_controls
#print axioms CnLaw.Examples.GuidingCases.screening189_exact
#print axioms CnLaw.Examples.GuidingCases.nonunique189
#print axioms CnLaw.Examples.GuidingCases.benefit_scope
#print axioms CnLaw.Examples.GuidingCases.controls189
#print axioms CnLaw.Examples.GuidingCases.consent_blocks189
#print axioms CnLaw.Examples.GuidingCases.linked_screen189
#print axioms CnLaw.Examples.GuidingCases.guarded_nonunique189
