import Receipt

namespace Batch29
open Review29 Native29 Live29
open CnLaw CnLaw.Organization CnLaw.Findings.NationalAudit

inductive Query where
 | allowance (d : FactStatus) (n : Nat) (e : FactStatus)
 | interval (h m : Nat)

abbrev Value := Sum (FactStatus × FactStatus) Prop

def before : Query → Value
 | .allowance d n e => .inl (old30 d n e)
 | .interval h m => .inr (Social.inArt82DoubleWageWindow h m)

def after : Query → Value
 | .allowance d n e => .inl (new30 d n e)
 | .interval h m => .inr (SocialTight.inArt82DoubleWageWindow h m)

-- This is the only semantic decision passed to the scheduler. No new evaluation
-- or previous whole report is an input.
def invariant : Query → Bool
 | .allowance d _ e => decide (code e ≤ code d)
 | .interval h m => decide (m ≠ h+1)

theorem precise (q : Query) : invariant q = true ↔ before q = after q := by
  cases q with
  | allowance d n e =>
    simp only [invariant,before,after,decide_eq_true_eq,Sum.inl.injEq]
    exact jointGate d n e
  | interval h m =>
    simp only [invariant,before,after,decide_eq_true_eq,Sum.inr.injEq,windowGate]
    exact ⟨propext,fun eq => eq ▸ Iff.rfl⟩

-- A verified cache is only required for a copy. Invalid old records on holds or
-- calls are deliberately unconstrained.
variable {I K M : Type}
structure Admission (K : Type) where
  idOk : Bool
  inhabited : Bool
  expected : List (Event K)
  presented : List (Event K)
  latest : Event K
  ticket : Option (Event K)
  binding : Bool

def addressed (a : Admission K) := a.idOk && a.inhabited
def valid [DecidableEq K] (a : Admission K) :=
  eligible a.expected a.presented a.latest a.ticket && a.binding

def plan [DecidableEq K] (q : Query) (a : Admission K) :=
  choose (addressed a) (valid a) (invariant q)

theorem exactly [DecidableEq K] (a : Admission K) (q : Query) :
    plan q a = .copy ↔
    (a.idOk = true ∧ a.inhabited = true) ∧
    ((a.expected = a.presented ∧ a.expected.getLast? = some a.latest ∧
      a.latest.enabled = true ∧ a.ticket = some a.latest) ∧ a.binding = true) ∧
    before q = after q := by
  have act (i p k : Bool) : choose i p k = .copy ↔ i = true ∧ p = true ∧ k = true := by
    cases i <;> cases p <;> cases k <;> decide
  rw [plan,act,precise,valid,Bool.and_eq_true,receipt,addressed,Bool.and_eq_true]

-- Use one address for an entire descriptor. Pointwise equality of the resulting
-- function implies equality of every deterministic delivery made from it.
theorem batch [DecidableEq K] (xs : List I) (price : I → Nat)
    (query : I → Query) (reg : I → Admission K) (cache : I → Value) (header : I → M)
    (auth : ∀ i, valid (reg i) = true → cache i = before (query i))
    (other : I → Action)
    (lawful : ∀ i, Legal (addressed (reg i)) (valid (reg i))
                         (before (query i)) (after (query i)) (other i)) :
    let a := fun i => plan (query i) (reg i)
    (fun i => evaluate (a i) (cache i) (after (query i)) (header i)) =
       (fun i => full (addressed (reg i)) (after (query i)) (header i)) ∧
    (xs.map (fun i => if a i = .call then price i else 0)).sum ≤
      (xs.map (fun i => if other i = .call then price i else 0)).sum := by
  have top (i : I) := best (addressed := addressed (reg i)) (permit := valid (reg i))
    (precise (query i))
  refine ⟨?_, sumBound _ _ _ _ (fun i => (top i).2 _ (lawful i))⟩
  funext i
  apply agrees
  refine ⟨(top i).1.1,fun cp => ?_⟩
  have h := (top i).1.2 cp
  exact ⟨h.1,(auth i h.1).trans h.2⟩

-- Bridge between the executable graph checker and the fast, specialized rule
-- used by the engineering consumer. Agreement does not grant authorization.
theorem specializes (d e : FactStatus) (n : Nat) (p old : Slot → Bool)
    (dirty : List Slot) (rank : Slot → Nat) :
    reopen ids dirty (pairRules d e) old rank p .pair = true ↔
      choose true (p .pair) (invariant (.allowance d n e)) = .call := by
  have a : decideFlags ids dirty (pairRules d e) old rank .pair = invariant (.allowance d n e) := by
    apply Bool.eq_iff_iff.mpr
    rw [fullAgreement _ _ cover,pairGround,invariant,decide_eq_true_eq]
    simp
  unfold reopen
  rw [a]
  cases p .pair <;> cases invariant (.allowance d n e) <;> decide

theorem specializesMonth (h m : Nat) (p old : Bool) (dirty : List Unit) :
    reopen [()] dirty (flat (fun _ => decide (m ≠ h+1))) (fun _ => old)
        (fun _ => 0) (fun _ => p) () = true ↔
      choose true p (invariant (.interval h m)) = .call := by
  have a : decideFlags [()] dirty (flat (fun _ => decide (m ≠ h+1))) (fun _ => old)
      (fun _ => 0) () = invariant (.interval h m) := by
    apply Bool.eq_iff_iff.mpr
    rw [fullAgreement _ _ (by simp),atLeaf]; rfl
  unfold reopen
  rw [a]
  cases p <;> cases invariant (.interval h m) <;> decide

-- A truthful representation of the old value is an indispensable obligation.
theorem badCache :
    let q := Query.interval 24000 24002
    let bad : Value := .inr False
    choose true true (invariant q) = .copy ∧
    evaluate .copy bad (after q) () ≠ full true (after q) () := by
  dsimp only
  constructor
  · decide
  · intro eq
    have e : False = SocialTight.inArt82DoubleWageWindow 24000 24002 :=
      Sum.inr.inj (congrArg Prod.fst (Option.some.inj eq))
    have h : SocialTight.inArt82DoubleWageWindow 24000 24002 := by
      unfold SocialTight.inArt82DoubleWageWindow; decide
    exact Eq.mpr e h

end Batch29
