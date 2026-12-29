import CnLaw.Kernel.Syntax.Reference.Interpretations

/-! Regression for the deprecated author expression dependency reader still used by legacy callers. -/
open Lean Elab Command CnLaw.Syntax
namespace DependencyFixture
@[formalized_node_payload] def a : Nat := 1
@[formalized_node_payload] def b : Nat := 1
def nested := a
def nestedAgain := nested
def direct := a
def throughAlias := let result := nestedAgain; result
def shadowed := let a := b; a
def unused := let _unused := a; b
private def dependencies (id : Name) : CommandElabM NameSet := do
  let env ← getEnv
  let info ← getConstInfo id
  let some body := info.value? | throwError "expected a definition"
  liftTermElabM <| resolvedValueInputs body id (formalizedNodePayloadTag.hasTag env)
run_cmd do
  for id in [``direct, ``throughAlias] do
    unless (← dependencies id).toList == [``a] do throwError "lost resolved source"
  for id in [``shadowed, ``unused] do
    unless (← dependencies id).toList == [``b] do throwError "bound the wrong source"
end DependencyFixture
