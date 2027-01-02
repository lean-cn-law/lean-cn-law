import Reduct58
import Pairs58
namespace Action58
open Question58 Reduct58 Decide58 Local58

-- The two consequences have equal trigger values but distinct legal force.
-- This is a question about information compression, not the authority of a text.
inductive Duty where
  | required | allowed | barred
  deriving DecidableEq, Repr

def issued (d : Duty) (enabled : Bool) : Option Duty := if enabled then some d else none

theorem labelLoss (d e : Duty) (ne : d ≠ e) :
    (∀ x, (issued d x).isSome = (issued e x).isSome) ∧ issued d true ≠ issued e true := by
  constructor
  · intro x
    cases x <;> rfl
  · exact fun h => ne (Option.some.inj h)

-- A complete database check is fixed here. "Listed" is not a missing value.
def notify (hit difficult stays special unfit : Bool) :=
  ((!hit) && difficult && stays) || (hit && special && unfit)

theorem staysIff (h d s u : Bool) :
    notify h d false s u ≠ notify h d true s u ↔ h = false ∧ d = true := by
  cases h <;> cases d <;> simp [notify]

theorem sameDecisionDifferentBasis :
    notify false true true false false = notify true false false true true ∧
    ((!false) && true && true) ≠ ((!true) && false && false) := by
  decide

-- Declared-source query typed as an ordinary formula. The two environments
-- only disagree on the identity of the purportedly "same" open question.
inductive Index where
  | absent | opaque | retain
  deriving DecidableEq
def item : Q Index := .join (.join (.basic .absent) (.basic .opaque)) (.basic .retain)
def field (same x : Bool) : Index → Cell Bool
  | .absent => .known true
  | .opaque => .ask (if same then false else x)
  | .retain => .known true
def check (same : Bool) :=
  merge (fun _ _ => true) (foot (field same) item) (ask (field same) item) false true

theorem mustShare : check true = true ∧ check false = false := by decide

-- Applied to syntax trees generated outside Lean. Output the full truth vector
-- and the unique least coordinate set for that *product* semantics.
def emit (name : String) (fs : List String) (p : Q String) : IO Unit := do
  let bits := (tables fs).map fun w => if answer w p then '1' else '0'
  IO.println (String.intercalate "\t"
    ["guard", name, String.intercalate "," (support p), String.intercalate "," (fromGuard p), String.ofList bits])

end Action58
#print axioms Action58.labelLoss
#print axioms Action58.staysIff
#print axioms Action58.sameDecisionDifferentBasis
#print axioms Action58.mustShare
