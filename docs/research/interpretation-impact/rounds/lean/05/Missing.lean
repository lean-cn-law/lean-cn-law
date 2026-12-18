-- Append to the fourth-round base and fifth-round Complete.lean.
-- Original definitions from CnLaw/Kernel/Organization.lean, lines 51-75.
namespace CnLaw.Organization
namespace FactStatus

def ofBool : Bool → FactStatus
  | true => .established
  | false => .negated

/-- Strong Kleene conjunction: `negated` dominates `undetermined`. -/
def and : FactStatus → FactStatus → FactStatus
  | .negated, _ => .negated
  | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

/-- Strong Kleene disjunction: `established` dominates `undetermined`. -/
def or : FactStatus → FactStatus → FactStatus
  | .established, _ => .established
  | _, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

/-- Strong Kleene negation. -/
def not : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined
end FactStatus
end CnLaw.Organization

namespace Missing
open Ground Complete CnLaw.Organization
open CnLaw.Organization.FactStatus
-- Boolean switch: false represents an unknown x by a loop, true by a duel.
-- Vertices 0=x, 1=not x, 2=NOR(x,not x), 3=not 2, 4=input blocker.
def network (duelMode : Bool) (x : FactStatus) : Graph 5 where
  live i := i.val != 4 || x == .negated || (duelMode && x == .undetermined)
  edge a b :=
    [(0,1),(0,2),(1,2),(2,3),(4,0)].contains (a.val,b.val) ||
    (x == .undetermined && a.val == 0 && b.val == (if duelMode then 4 else 0))

def readBack (l : Label) : Option FactStatus :=
  match l with
  | .inside => some .established
  | .outside => some .negated
  | .unresolved => some .undetermined
  | .inactive => none

def eitherWay (x : FactStatus) := x.or x.not

theorem recovers (mode : Bool) (x : FactStatus) :
    readBack (label (network mode x) 0) = some x ∧
    readBack (label (network mode x) 1) = some x.not ∧
    readBack (label (network mode x) 3) = some (eitherWay x) := by
  cases mode <;> cases x <;> decide

theorem sameVisible (x : FactStatus) :
    ∀ i : Fin 4, label (network false x) i.castSucc = label (network true x) i.castSucc := by
  cases x <;> decide

theorem unequalPossibilities :
    classify (network false .undetermined) 3 = .never ∧
    classify (network true .undetermined) 3 = .sometimes ∧
    (Cached.family (network false .undetermined)).length = 1 ∧
    (Cached.family (network true .undetermined)).length = 3 := by decide

theorem bothFactualResolutions (mode b : Bool) :
    eitherWay (ofBool b) = .established ∧
    classify (network mode (ofBool b)) 3 = .always := by
  cases mode <;> cases b <;> decide

theorem observedLabelInsufficient :
    ¬ ∃ decode : Label → Verdict, ∀ m : Bool,
      decode (label (network m .undetermined) 3) = classify (network m .undetermined) 3 := by
  rintro ⟨decode,h⟩
  have eq : label (network false .undetermined) 3 = label (network true .undetermined) 3 :=
    sameVisible .undetermined 3
  have bad := (h false).symm.trans ((congrArg decode eq).trans (h true))
  rw [unequalPossibilities.1, unequalPossibilities.2.1] at bad
  contradiction

-- Synthetic stress test using exactly the upstream logical connectives.
-- Two different ways to group the same four positive premises.
def first (a b c d : FactStatus) := (a.and b).or (c.and d)
def second (a b c d : FactStatus) := (a.and c).or (b.and d)
abbrev u := FactStatus.undetermined

theorem firstStepInvisible (v : FactStatus) :
    first v u u u = second v u u u ∧ first u v u u = second u v u u ∧
    first u u v u = second u u v u ∧ first u u u v = second u u u v := by
  cases v <;> decide

theorem secondStepVisible :
    first .established .established u u = .established ∧
    second .established .established u u = .undetermined ∧
    first .negated .negated u u = .undetermined ∧
    second .negated .negated u u = .negated := by decide
end Missing

#print axioms Missing.recovers
#print axioms Missing.sameVisible
#print axioms Missing.unequalPossibilities
#print axioms Missing.bothFactualResolutions
#print axioms Missing.observedLabelInsufficient
#print axioms Missing.firstStepInvisible
#print axioms Missing.secondStepVisible
