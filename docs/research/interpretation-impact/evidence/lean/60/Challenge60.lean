import Std

theorem r60_hidden_pair (a b c : Bool) :
    ((a && !(b && !c)) != (a && !(b || c))) = (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem r60_pivot (g n e : Bool) :
    ((g && !n) != (g && !(n && e))) = (g && n && !e) := by
  cases g <;> cases n <;> cases e <;> rfl
