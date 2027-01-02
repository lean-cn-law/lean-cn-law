import CnLaw.Kernel.Normative.ConductScope

/-! Synthetic scope rules only; no legislation or extraterritorial authority is asserted. -/
namespace CnLaw.ConductScopeChecks

open CnLaw.Organization CnLaw.RulePair CnLaw.Objects

private def event : Occurrence Nat Unit Unit Nat Nat :=
  ⟨7, fun _ => some (), 1, fun instant => instant = 12 ∨ instant = 13⟩

private def locations (instant id : Nat) (place : Bool) : FactStatus :=
  if id = 7 ∧ instant = 12 then
    if place then .negated else .established
  else .undetermined

example : event.locationStatusAt locations 12 false = .established := rfl
example : event.locationStatusAt locations 13 true = .undetermined := rfl

private structure Case where
  dateInForce : FactStatus
  national : FactStatus
  locallyRegistered : FactStatus
  place : FactStatus
  additionalConnection : FactStatus

-- No nationality, local registration or domestic place; a separate legal
-- connection is allowed by one synthetic provision, not by the other.
private def linked : Case := ⟨.established, .negated, .negated, .negated, .established⟩

private def limitedScope : ProvisionScope Case :=
  ⟨Case.dateInForce, connectionFromAny [Case.place, Case.national, Case.locallyRegistered, Case.additionalConnection]⟩

private def territorialScope : ProvisionScope Case :=
  ⟨Case.dateInForce, Case.place⟩

private def rule (effect : String) : Rule Case String FactStatus :=
  ⟨fun _ => .established, fun _ => .negated, effect⟩

example : ((rule "prohibition").withProvisionScope limitedScope).conclusion linked =
    .ok "prohibition" := rfl
example : ((rule "commendation eligibility").withProvisionScope territorialScope).conclusion linked =
    .error .negated := rfl
example : ((rule "commendation eligibility").withProvisionScope limitedScope).conclusion linked =
    .ok "commendation eligibility" := rfl
example : ((rule "commendation eligibility").withProvisionScope limitedScope).conclusion
    { linked with additionalConnection := .undetermined } = .error .undetermined := rfl
example : ((rule "prohibition").withProvisionScope limitedScope).conclusion
    { linked with dateInForce := .negated } = .error .negated := rfl
example : ((rule "prohibition").withProvisionScope limitedScope).conclusion
    { linked with additionalConnection := .negated, place := .undetermined } = .error .undetermined := rfl

end CnLaw.ConductScopeChecks
