import Scope60
import Policy60

theorem r60_hidden_pair (a b c : Bool) :
    ((a && !(b && !c)) != (a && !(b || c))) = (a && c) := by
  let v : Nat → Bool := fun i => if i=0 then a else if i=1 then b else c
  exact Scope60.flatten_gap v (.atom 0) (.atom 1) (.atom 2)

theorem r60_pivot (g n e : Bool) :
    ((g && !n) != (g && !(n && e))) = (g && n && !e) := by
  change ((Policy60.out g n e .lane).2.1 != (Policy60.out g n e .both).2.1) = _
  cases g <;> cases n <;> cases e <;> decide

#print axioms r60_hidden_pair
#print axioms r60_pivot
