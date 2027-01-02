import Std
-- Intentionally valid but changed problem. An unannounced added hypothesis makes the theorem easier.
theorem r60_hidden_pair (a b c : Bool) :
    ((a && !(b && !c)) != (a && !(b || c))) = (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem r60_pivot (g n e : Bool) (_h : e = true) :
    ((g && !n) != (g && !(n && e))) = (g && n && !e) := by
  subst e
  cases g <;> cases n <;> rfl
#print axioms r60_hidden_pair
#print axioms r60_pivot
