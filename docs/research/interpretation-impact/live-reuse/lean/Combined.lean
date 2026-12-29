import Residual

/- The second permission is checked separately. Both permissions, the same
   target address and the old record's validity are required for an update.
   The payload has new header data even on the reuse path; audit events
   are allowed to differ. No trust in the old sign-off is inferred. -/
namespace Combined29
open Review29 Batch29 Trace29 Native29 Residual29
open CnLaw CnLaw.Organization
variable {K I M A : Type}

inductive Route where
  | hold | keep | derive | request
  deriving DecidableEq, Repr

def select (id active same extra : Bool) : Route :=
  match choose id active same with
  | .hold => .hold
  | .copy => .keep
  | .call => if active && extra then .derive else .request

def Allowed (id active extra : Bool) (old current : A) (how : Route) :=
  (how = .hold ↔ id = false) ∧
  (how = .keep → active = true ∧ old = current) ∧
  (how = .derive → active = true ∧ extra = true)

-- The operational contract has no other means of acquiring a new value.
theorem enough (id active extra same : Bool) {old current : A}
    (prec : same = true ↔ old = current) :
    Allowed id active extra old current (select id active same extra) ∧
    ∀ x, Allowed id active extra old current x →
      select id active same extra = .request → x = .request := by
  unfold Allowed
  rw [← prec]
  constructor
  · cases id <;> cases active <;> cases same <;> cases extra <;> decide
  · intro x
    cases x <;> cases id <;> cases active <;> cases same <;> cases extra <;> decide

def exec (path : Route) (patch : A → A) (cache current : A) (info : M) :=
  match path with
  | .hold => none
  | .keep => some (cache,info)
  | .derive => some (patch cache,info)
  | .request => some (current,info)

theorem correct {id active extra : Bool} {old current cache : A} {how : Route}
    (law : Allowed id active extra old current how)
    (auth : active = true → cache = old)
    (repair : A → A) (checked : active = true → extra = true → repair old = current)
    (info : M) :
    exec how repair cache current info = full id current info := by
  cases how <;> cases id <;> simp [Allowed] at law
  · rfl
  · rw [auth law.1,law.2]; rfl
  · rw [auth law.1]
    simp [exec,full,checked law.1 law.2]
  · rfl

-- The cost inequality compares invocations only. It does not charge repairs.
def costFlag : Route → Action
  | .hold => .hold
  | .keep => .copy
  | .derive => .copy
  | .request => .call

def route [DecidableEq K] (q : Query) (a : Admission K) (newUse : Bool) :=
  select (addressed a) (valid a) (invariant q) newUse

theorem batch [DecidableEq K] {G : Type} (xs : List I) (groups : List G)
    (membership : I → G → Bool) (fee : G → Nat) (q : I → Query)
    (ad : I → Admission K) (newUse : I → Bool) (cache : I → Value) (info : I → M)
    (auth : ∀ i, valid (ad i) = true → cache i = before (q i))
    (other : I → Route) (law : ∀ i, Allowed (addressed (ad i)) (valid (ad i))
       (newUse i) (before (q i)) (after (q i)) (other i)) :
    let a := fun i => route (q i) (ad i) (newUse i)
    (fun i => exec (a i) (patch (q i)) (cache i) (after (q i)) (info i)) =
      (fun i => full (addressed (ad i)) (after (q i)) (info i)) ∧
    Carry.bill fee (called xs membership (fun i => costFlag (a i))) groups ≤
      Carry.bill fee (called xs membership (fun i => costFlag (other i))) groups := by
  have v (i : I) := enough (addressed (ad i)) (valid (ad i)) (newUse i) _ (precise (q i))
  refine ⟨funext (fun i => correct (v i).1 (auth i) (patch (q i))
      (fun _ _ => patchOK (q i)) (info i)),sharedMinimum _ _ _ _ _ _ ?_⟩
  intro i h
  have eq (x : Route) : costFlag x = .call ↔ x = .request := by cases x <;> decide
  exact (eq _).mpr ((v i).2 _ (law i) ((eq _).mp h))

-- No separate repair right: same decisions as before, including on errors.
theorem legacy [DecidableEq K] (q : Query) (a : Admission K) :
    costFlag (route q a false) = plan q a ∧ route q a false ≠ .derive := by
  unfold route plan select
  cases choose (addressed a) (valid a) (invariant q) <;> simp [costFlag]

theorem stale [DecidableEq K] (q : Query) (a : Admission K)
    (id : addressed a = true) (bad : valid a = false) (p : Bool) :
    route q a p = .request := by simp [route,select,id,bad,choose]

theorem noBatches (g : Bool) :
    called roster group (fun q => costFlag (select true true (invariant q) true)) g = false := by
  cases g <;> decide

def count (p : Bool) (how : Route) :=
  (roster.filter fun q => select true true (invariant q) p == how).length
theorem counts :
    count false .keep = 31 ∧ count false .request = 10 ∧
    count true .keep = 31 ∧ count true .derive = 10 ∧ count true .request = 0 := by decide

-- A complete joint query includes the current expense observation. If this
-- exact stability flag has already been checked independently, a SINGLE
-- additional bit suffices. That assumption matters: the flag uses e too.
def augment (v : FactStatus × FactStatus) (stable yes : Bool) :=
  if stable then v else (v.1,if yes then FactStatus.established else .undetermined)

theorem upperBit (d e : FactStatus) (n : Nat) :
    augment (old30 d n e) (invariant (.allowance d n e)) (decide (e = .established)) =
      new30 d n e := by
  rw [← repair30OK,old_status]
  unfold augment invariant repair30
  cases d <;> cases e <;> rfl

theorem oneBit :
    (¬ ∃ f : (FactStatus × FactStatus) → Bool → (FactStatus × FactStatus),
      ∀ d e n, f (old30 d n e) (invariant (.allowance d n e)) = new30 d n e) ∧
    ∃ f : (FactStatus × FactStatus) → Bool → Bool → (FactStatus × FactStatus),
      ∀ d e n, f (old30 d n e) (invariant (.allowance d n e))
        (decide (e = .established)) = new30 d n e :=
  ⟨noDecoder,augment,upperBit⟩
end Combined29
