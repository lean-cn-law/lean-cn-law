import Combined

/- Acceptance of a plan at the last trusted read. A plan cached during
   scheduling carries no authority at execution. The caller must bind the
   current question, domain and subject to the payload at the commit point. -/
namespace Guard29
open Review29 Combined29 Batch29 Trace29 Residual29
variable {A M K : Type}

def ready (id active same extra : Bool) : Route → Bool
  | .hold => !id
  | .keep => id && active && same
  | .derive => id && active && extra
  | .request => id

-- Equality of old and fresh is a semantic property. "same" may be supplied by
-- a theorem that depends on the inputs alone (Batch29.precise).
theorem criterion (id active same extra : Bool) {old current : A}
    (h : same = true ↔ old = current) (a : Route) :
    ready id active same extra a = true ↔ Allowed id active extra old current a := by
  unfold Allowed
  rw [← h]
  cases a <;> cases id <;> cases active <;> cases same <;> cases extra <;> decide

-- Refit invalid actions only. A request kept after restoration can be more
-- costly than a new plan. Minimize new calls by running select again.
def recheck (cache : Route) (id active same extra : Bool) :=
  if ready id active same extra cache then cache else select id active same extra

theorem accept (cache : Route) (id active same extra : Bool) {old current : A}
    (h : same = true ↔ old = current) :
    Allowed id active extra old current (recheck cache id active same extra) := by
  unfold recheck
  split
  next ok => exact (criterion id active same extra h cache).mp ok
  next => exact (enough id active extra same h).1

theorem revoked (a : Route) (same extra : Bool) :
    recheck a true false same extra = .request := by
  cases a <;> cases same <;> cases extra <;> decide

theorem detached (a : Route) (active same extra : Bool) :
    recheck a false active same extra = .hold := by
  cases a <;> cases active <;> cases same <;> cases extra <;> decide

-- New header always. No equality of material, prior approval or human intent.
theorem atUse [DecidableEq K] (a : Route) (q : Query) (reg : Admission K)
    (extra : Bool) (value : Value) (header : M)
    (ok : valid reg = true → value = before q) :
    exec (recheck a (addressed reg) (valid reg) (invariant q) extra)
      (patch q) value (after q) header = full (addressed reg) (after q) header :=
  correct (accept a _ _ _ _ (precise q)) ok _ (fun _ _ => patchOK q) header

-- Old before/copy, current after/request: invalidating the old witness while
-- retaining an extra permission can never revive it.
theorem withdrawTrace (a : Route) (q : Query) (i : Nat) (extra : Bool) :
    let w := scope .withdrawn i
    recheck a (addressed w) (valid w) (invariant q) extra = .request := by
  have act : addressed (scope .withdrawn i) = true := rfl
  have base : valid (scope .withdrawn i) = false := by simp [scope,valid,eligible]
  dsimp only
  rw [act,base,revoked]

-- Exact decision table from the first experimental adapter, with an explicit
-- address guard added to allow a like-for-like comparison on technical rows.
def prior (id active same extra : Bool) : Route :=
  if !id then .hold else if active && same then .keep else if extra then .derive else .request

theorem failingCell (id active same extra : Bool) :
    prior id active same extra ≠ select id active same extra ↔
      id = true ∧ active = false ∧ extra = true := by
  cases id <;> cases active <;> cases same <;> cases extra <;> decide

theorem exactFix (id active same extra : Bool) :
    recheck (prior id active same extra) id active same extra =
      select id active same extra := by
  cases id <;> cases active <;> cases same <;> cases extra <;> decide

-- Same numeric result and same fresh header cannot prove legitimate use.
theorem valueNotAuthority (q : Query) (header : M) :
    let a := prior true false (invariant q) true
    exec a (patch q) (before q) (after q) header = full true (after q) header ∧
    ¬ Allowed true false true (before q) (after q) a := by
  simp [prior,exec,patchOK,full,Allowed]

theorem afterRestoration :
    recheck .request true true true true = .request ∧
    select true true true true = .keep := by decide

def mark : Route → String
  | .hold => "H"
  | .keep => "K"
  | .derive => "D"
  | .request => "C"

def rows : IO Unit := do
  for i in [false,true] do
    for b in [false,true] do
      for s in [false,true] do
        for p in [false,true] do
          for a in [Route.hold,.keep,.derive,.request] do
            IO.println s!"V|{i.toNat}|{b.toNat}|{s.toNat}|{p.toNat}|{mark a}|{(ready i b s p a).toNat}|{mark (recheck a i b s p)}|{mark (prior i b s p)}|{mark (select i b s p)}"

#eval rows

end Guard29
