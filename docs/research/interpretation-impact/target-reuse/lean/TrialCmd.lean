import Trial
def main (args : List String) : IO Unit := do
  let [phase] := args | throw (IO.userError "one phase required")
  unless ["plan","ref","inc"].contains phase do throw (IO.userError "unknown phase")
  Trial.age phase
  Trial.foodGrid phase
  Trial.adminGrid phase
  Trial.workGrid phase
