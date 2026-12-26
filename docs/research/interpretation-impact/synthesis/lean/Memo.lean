import Release

/- Reconstructed from engineering engine.py, coarse(), SHA-256
   86f3125a4253e1eae51e2951eb03b0c11e1a0864cf5a5a4d906458d1ffc9b7c1.
   The 17-key observation is (family, immediate remedy), AFTER gating.
   It is not the ten-class future update problem or the identity of a matter.
   The Python implementation is checked separately by finite comparison. -/
namespace S2Memo
open RuleGauge RuleGauge.Contest S2Route
inductive Side where
  | file | nonfile | cancel
  deriving DecidableEq, Repr
def side : Subject → Side
  | .documents => .file
  | .cancellation => .cancel
  | _ => .nonfile

inductive Shape where
  | cancel | none | before | named (swap : Bool) | signed (swap : Bool)
  | partialDone | done (loss : Bool)
  deriving DecidableEq, Repr

-- Exact fields read by coarse, with the absent document swap coded as false.
def immediate (s : Subject) (p : Phase) (i : Impact) (alt loss : Bool) : Shape :=
  if s = .cancellation then .cancel
  else if i = .none then .none
  else match p with
    | .beforeAward => .before
    | .named => .named (decide (s ≠ .documents) && alt)
    | .signed => .signed (decide (s ≠ .documents) && alt)
    | .partialPerformance => .partialDone
    | .performed => .done loss

def encode : Outcome → Shape
  | .cancelInvalid => .cancel
  | .continueProcess => .none
  | .restart => .before
  | .invalidateReplace => .named true
  | .invalidateRestart => .named false
  | .rescindReplace => .signed true
  | .rescindRestart => .signed false
  | .assessRemainder => .partialDone
  | .performedNoLoss => .done false
  | .damagesRoute => .done true

theorem encode_iff (x y : Outcome) : encode x = encode y ↔ x = y := by
  cases x <;> cases y <;> simp [encode]

theorem agrees (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (b : Bool) :
    immediate s p i a.replace b = encode (resolve s p i a b) := by
  by_cases h : s = .cancellation
  · simp [resolve,immediate,h,encode]
  by_cases hi : i = .none
  · simp [resolve,immediate,h,hi,encode]
  simp only [resolve,immediate,ite_eq_right h,ite_eq_right hi]
  cases p <;> cases bit : (decide (s ≠ .documents) && a.replace) <;> cases b <;> rfl

structure Input where
  subject : Subject
  phase : Phase
  impact : Impact
  alternatives : Alternatives
  loss : Bool

def key (x : Input) :=
  (side x.subject, immediate x.subject x.phase x.impact x.alternatives.replace x.loss)
def value (x : Input) :=
  resolve x.subject x.phase x.impact x.alternatives x.loss
def finalAt (e : Evidence) (x : Input) :=
  dispose e x.subject x.phase x.impact x.alternatives x.loss

theorem same_key (x y : Input) :
    key x = key y ↔ side x.subject = side y.subject ∧ value x = value y := by
  unfold key value
  rw [Prod.mk.injEq, agrees, agrees, encode_iff]

theorem gated (e f : Evidence) (x y : Input) (he : clearFor e) (hf : clearFor f) :
    key x = key y ↔ side x.subject = side y.subject ∧ finalAt e x = finalAt f y := by
  have left : finalAt e x = .upheld (value x) := (gate_iff ..).mpr ⟨he,rfl⟩
  have right : finalAt f y = .upheld (value y) := (gate_iff ..).mpr ⟨hf,rfl⟩
  rw [same_key,left,right,Disposal.upheld.injEq]

-- State the condition once for an arbitrary number of cache consumers.
theorem batch {I : Type} (e : Evidence) (base : Input) (x : I → Input)
    (same : ∀ i, key base = key (x i)) (report : I → Disposal)
    (check : I → Disposal → Prop) :
    (∀ i, U2147.Pass (finalAt e base) (report i) (check i)) ↔
    (∀ i, U2147.Pass (finalAt e (x i)) (report i) (check i)) := by
  have fact : U2147.Factors key (finalAt e) := by
    intro u v eq
    have h := ((same_key ..).mp eq).2
    unfold value at h
    unfold finalAt dispose
    rw [h]
  exact U2147.share key (finalAt e) fact base x same report check

-- The keys deliberately keep seven same-valued cross-family distinctions.
def allKeys : List (Side × Shape) :=
  [(.cancel,.cancel),
   (.file,.none),(.file,.before),(.file,.named false),(.file,.signed false),
   (.file,.partialDone),(.file,.done false),(.file,.done true),
   (.nonfile,.none),(.nonfile,.before),(.nonfile,.named false),(.nonfile,.named true),
   (.nonfile,.signed false),(.nonfile,.signed true),(.nonfile,.partialDone),
   (.nonfile,.done false),(.nonfile,.done true)]

theorem distinct : allKeys.length = 17 ∧ allKeys.Nodup := by decide

private def alt (b : Bool) := if b then can else few
private def fromShape (s : Side) (c : Shape) : Input :=
  let subject : Subject := match s with
    | .file => .documents | .nonfile => .result | .cancel => .cancellation
  match c with
    | .none => ⟨subject,.named,.none,few,false⟩
    | .before => ⟨subject,.beforeAward,.possible,few,false⟩
    | .named b => ⟨subject,.named,.possible,alt b,false⟩
    | .signed b => ⟨subject,.signed,.possible,alt b,false⟩
    | .partialDone => ⟨subject,.partialPerformance,.possible,few,false⟩
    | .done b => ⟨subject,.performed,.possible,few,b⟩
    | .cancel => ⟨subject,.named,.possible,few,false⟩

theorem reachable (k : Side × Shape) (h : k ∈ allKeys) :
    ∃ x : Input, key x = k := by
  have all : ∀ q ∈ allKeys, key (fromShape q.1 q.2) = q := by decide
  exact ⟨_,all _ h⟩

theorem covers (x : Input) : key x ∈ allKeys := by
  have all : ∀ s ∈ [Subject.documents,.procedure,.result,.cancellation],
    ∀ p ∈ [Phase.beforeAward,.named,.signed,.partialPerformance,.performed],
    ∀ i ∈ [Impact.none,.possible,.established],
    ∀ a ∈ [false,true], ∀ b ∈ [false,true], (side s, immediate s p i a b) ∈ allKeys := by
    decide
  obtain ⟨s,p,i,a,b⟩ := x
  exact all s (by cases s <;> simp) p (by cases p <;> simp) i (by cases i <;> simp)
    a.replace (by cases a.replace <;> simp) b (by cases b <;> simp)

theorem do_not_switch_gate :
    let x : Input := ⟨.result,.named,.established,can,false⟩
    finalAt JMOutcome.clear x ≠ finalAt S2Case.rejected x := by decide

theorem same_value_not_same_family :
    let x : Input := ⟨.documents,.named,.possible,few,false⟩
    let y : Input := ⟨.result,.named,.possible,few,false⟩
    value x = value y ∧ key x ≠ key y := by decide
end S2Memo
