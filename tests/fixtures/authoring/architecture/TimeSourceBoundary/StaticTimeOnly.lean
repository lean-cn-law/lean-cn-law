import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open Lean Elab Command CnLaw CnLaw.TemporalValidity

-- Actual source author/edition import must not silently pull the heavy
-- authoritative validity resolver merely to represent a declared window.
run_cmd do
  let env ← getEnv
  for absent in [`CnLaw.TemporalValidity.resolveProvisionWith,
      `CnLaw.TemporalValidity.resolveProvisionWith_determined_sound,
      `CnLaw.TemporalValidity.BoundaryException,
      `CnLaw.TextPosition.resolveValidityWith] do
    if env.contains absent then throwError "unexpected heavy validity declaration {absent}"
  for present in [`CnLaw.TemporalValidity.ProvisionWindow,
      `CnLaw.TemporalValidity.RecordedWindow,
      `CnLaw.TextPosition, `CnLaw.Edition.Family,
      `CnLaw.Edition.PreparedWindowLookup] do
    unless env.contains present do throwError "missing canonical source data {present}"

private def sourceWindow : ProvisionWindow := ⟨.corpus "fixture-source", 1, some (3, .expired)⟩
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 0) == some .notYetInForce
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 1) == some .inForce
#guard (RecordedWindow.fromDay sourceWindow).statusAtBoundary? (.date 3) == some .expired

example (p : TextPosition) : p.addr.path = p.path := rfl
example (w : ProvisionWindow) (d : Day) :
    w.statusAt d = .inForce ↔
      w.begins ≤ d ∧ ∀ stop reason, w.ending = some (stop, reason) → d < stop :=
  ProvisionWindow.statusAt_inForce_iff w d
