import CnLaw.Kernel.Logic.FactStatus

/-! Applicability and consequences of two rules for one established case.
The caller supplies the effect relation and any legally established priority. -/
namespace CnLaw.RulePair

structure Rule (Facts Effect : Type) (Status : Type := Bool) where
  applies : Facts → Status
  blocked : Facts → Status
  effect : Effect

def Rule.active (r : Rule Facts Effect) (f : Facts) : Bool :=
  r.applies f && !r.blocked f

/-- AI：只有适用条件成立、例外被明确排除时才推出规范结论；
结论的类型由规则确定，不在内核写死为禁止、嘉奖或处罚。 -/
def Rule.activeStatus (r : Rule Facts Effect CnLaw.Organization.FactStatus) (facts : Facts) :
    CnLaw.Organization.FactStatus :=
  (r.applies facts).and (r.blocked facts).not

/-- AI：保留未知和不适用的区别；推出一个规范结论也不是执行该结论。 -/
def Rule.conclusion (r : Rule Facts Effect CnLaw.Organization.FactStatus) (facts : Facts) :
    Except CnLaw.Organization.FactStatus Effect :=
  match r.activeStatus facts with
  | .established => .ok r.effect
  | status => .error status

inductive Priority where | neither | left | right
  deriving DecidableEq, Repr

inductive Result where | noEffect | onlyLeft | onlyRight | compatible | conflict
  deriving DecidableEq, Repr

def assess (left right : Rule Facts Effect) (facts : Facts)
    (exclusive : Effect → Effect → Bool) (priority : Priority) : Result :=
  match left.active facts, right.active facts with
  | false, false => .noEffect
  | true, false => .onlyLeft
  | false, true => .onlyRight
  | true, true =>
    if exclusive left.effect right.effect then
      match priority with
      | .left => .onlyLeft
      | .right => .onlyRight
      | .neither => .conflict
    else .compatible

theorem conflict_iff (l r : Rule Facts Effect) (f : Facts)
    (ex : Effect → Effect → Bool) (p : Priority) :
    assess l r f ex p = .conflict ↔ l.active f = true ∧ r.active f = true ∧
      ex l.effect r.effect = true ∧ p = .neither := by
  cases hl : l.active f <;> cases hr : r.active f <;>
    cases he : ex l.effect r.effect <;> cases p <;> simp [assess, hl, hr, he]

theorem blocked_has_no_effect (r : Rule Facts Effect) (f : Facts)
    (blocked : r.blocked f = true) : r.active f = false := by
  simp [Rule.active, blocked]

end CnLaw.RulePair
