import Bridge
import Carry

namespace Review29
open Live29
variable {I A Meta Key : Type}

inductive Action where
  | hold | copy | call
  deriving DecidableEq, Repr

-- "addressed" is both identity and a feasible scope for this question.
-- "permitted" concerns the old *value* alone, never an old human approval.
def choose (addressed permitted invariant : Bool) : Action :=
  if !addressed then .hold else if permitted && invariant then .copy else .call

def evaluate (a : Action) (old current : A) (header : Meta) : Option (A × Meta) :=
  match a with
  | .hold => none
  | .copy => some (old,header)
  | .call => some (current,header)

def full (addressed : Bool) (current : A) (header : Meta) :=
  if addressed then some (current,header) else none

def Legal (addressed permit : Bool) (old new : A) (a : Action) :=
  (a = .hold ↔ addressed = false) ∧ (a = .copy → permit = true ∧ old = new)

theorem agrees {addressed permit : Bool} {old new : A} {a : Action}
    (h : Legal addressed permit old new a) (header : Meta) :
    evaluate a old new header = full addressed new header := by
  cases a <;> cases addressed <;> simp [Legal,evaluate,full] at h ⊢
  exact h.2

-- Pointwise least calls. A freshly proven algebraic answer by another method
-- would enlarge this instruction set and requires a separate cost model.
theorem best {addressed permit inv : Bool} {old new : A} (h : inv = true ↔ old = new) :
    Legal addressed permit old new (choose addressed permit inv) ∧
    ∀ a, Legal addressed permit old new a → choose addressed permit inv = .call → a = .call := by
  constructor
  · unfold Legal
    rw [← h]
    cases addressed <;> cases permit <;> cases inv <;> decide
  · intro a
    unfold Legal
    rw [← h]
    cases a <;> cases addressed <;> cases permit <;> cases inv <;> decide

theorem sumBound (xs : List I) (charge : I → Nat) (a b : I → Action)
    (le : ∀ i, a i = .call → b i = .call) :
    ((xs.map (fun i => if a i = .call then charge i else 0)).sum ≤
     (xs.map (fun i => if b i = .call then charge i else 0)).sum) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    by_cases h : a i = .call
    · simp [h,le i h]
    · simp [h]

-- Include both the fixed price of finding a plan and any receipt overhead.
-- There is no inference of speedup from cardinality alone.
theorem netSaving (fixedFull fixedDelta callsFull callsDelta : Nat) :
    fixedDelta + callsDelta < fixedFull + callsFull ↔
      (fixedDelta : Int) - fixedFull < (callsFull : Int) - callsDelta := by omega

-- A complete receipt carries a fresh header. Even when the value is reusable,
-- a different header forbids lifting a whole old receipt by equality.
theorem staleHeader (old new : A) {m n : Meta} (ne : m ≠ n) :
    some (old,m) ≠ full true new n := by simp [full,ne]

structure Event (Key : Type) where
  subject : Key
  stamp : Nat
  enabled : Bool
  deriving DecidableEq, Repr

-- Exact receiver-side subject, including version, provenance, slot and old value.
-- A trusted expected log is an EXTERNAL input. There is no assumed signature.
def eligible [DecidableEq Key] (expected presented : List (Event Key))
    (endEvent : Event Key) (submitted : Option (Event Key)) :=
  decide (expected = presented) && decide (expected.getLast? = some endEvent) &&
  endEvent.enabled && decide (submitted = some endEvent)

theorem receipt [DecidableEq Key] (expected presented : List (Event Key))
    (endEvent : Event Key) (submitted : Option (Event Key)) :
    eligible expected presented endEvent submitted = true ↔
      expected = presented ∧ expected.getLast? = some endEvent ∧
      endEvent.enabled = true ∧ submitted = some endEvent := by
  simp [eligible,and_assoc]

theorem noRollback [DecidableEq Key] (expected presented : List (Event Key))
    (latest old : Event Key) (x : old.stamp ≠ latest.stamp) :
    eligible expected presented latest (some old) = false := by
  cases ok : eligible expected presented latest (some old) with
  | false => rfl
  | true =>
    have e := Option.some.inj ((receipt _ _ _ _).mp ok).2.2.2
    exact False.elim (x (congrArg Event.stamp e))

theorem onceWithdrawn (i : I) (held keep fresh : I → Prop)
    (tail : List ((I → Prop) × (I → Prop)))
    (cancel : ¬ keep i) (notNew : ¬ fresh i) (stay : ∀ a ∈ tail, ¬ a.2 i) :
    ¬ Carry.replay i (Carry.next held keep fresh i) tail :=
  Carry.once_lost i _ tail (fun claim => notNew ((Carry.one_step held keep fresh i cancel).mp claim)) stay

theorem insufficientSelfReport :
    let a : Event Nat := ⟨7,1,true⟩
    let b : Event Nat := ⟨7,2,false⟩
    eligible [a] [a] a (some a) = true ∧
    eligible [a,b] [a] b (some a) = false ∧
    (∀ checker : List (Event Nat) → Bool, ¬ (checker [a] = true ∧ checker [a] = false)) := by
  dsimp
  refine ⟨by decide,by decide,?_⟩
  rintro checker ⟨i,j⟩
  exact Bool.noConfusion (i.symm.trans j)

-- The native predicates are used only for the proof, not to pick the action.
open Native29 CnLaw CnLaw.Organization CnLaw.Findings.NationalAudit

def assessor (d e : FactStatus) (id ok : Bool) :=
  choose id ok (decide (code e ≤ code d))
def month (h m : Nat) (id ok : Bool) :=
  choose id ok (decide (m ≠ h+1))

theorem actual30 (d e : FactStatus) (n : Nat) (id ok : Bool) (hdr : Meta) :
    evaluate (assessor d e id ok) (old30 d n e) (new30 d n e) hdr =
       full id (new30 d n e) hdr ∧
    ∀ a, Legal id ok (old30 d n e) (new30 d n e) a →
      assessor d e id ok = .call → a = .call := by
  have b := best (addressed := id) (permit := ok) (decide_eq_true_iff.trans (jointGate d n e))
  exact ⟨agrees b.1 hdr,b.2⟩

theorem actual82 (h m : Nat) (id ok : Bool) (hdr : Meta) :
    evaluate (month h m id ok) (Social.inArt82DoubleWageWindow h m)
      (SocialTight.inArt82DoubleWageWindow h m) hdr =
      full id (SocialTight.inArt82DoubleWageWindow h m) hdr ∧
    ∀ a, Legal id ok (Social.inArt82DoubleWageWindow h m)
      (SocialTight.inArt82DoubleWageWindow h m) a → month h m id ok = .call → a = .call := by
  have h' : decide (m ≠ h+1) = true ↔
      Social.inArt82DoubleWageWindow h m = SocialTight.inArt82DoubleWageWindow h m := by
    rw [decide_eq_true_eq, windowGate]
    exact ⟨propext,fun eq => eq ▸ Iff.rfl⟩
  have b := best (addressed := id) (permit := ok) h'
  exact ⟨agrees b.1 hdr,b.2⟩

end Review29
