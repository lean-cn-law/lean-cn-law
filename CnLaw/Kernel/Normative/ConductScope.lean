import CnLaw.Kernel.Entity.Objects
import CnLaw.Kernel.Normative.RulePair

/-! # Provision-specific scope for conduct

Where an event happened is a fact about the event; whether that place or
an actor relationship brings it within a provision is an interpretation.
Neither nationality, registration nor location is a universal gate.
-/

namespace CnLaw.Objects

open CnLaw.Organization

/-- Query a dated event–place relation. Several places may be established
for one event; a missing location is not evidence that it happened elsewhere. -/
def Occurrence.locationStatusAt (event : Occurrence Instant Role Identity EventId ActionId)
    (locates : Instant → EventId → Place → FactStatus) (instant : Instant) (place : Place) :
    FactStatus :=
  locates instant event.id place

end CnLaw.Objects

namespace CnLaw.RulePair

open CnLaw.Organization

/-- One provision's scope, under the interpretation used for this query.
The connection criterion may combine actor, place, and other relations
and need not be the same for different conclusions about the same conduct. -/
structure ProvisionScope (Facts : Type) where
  inForce : Facts → FactStatus
  connects : Facts → FactStatus

def ProvisionScope.status (scope : ProvisionScope Facts) (facts : Facts) : FactStatus :=
  (scope.inForce facts).and (scope.connects facts)

/-- Disjoin the grounds *expressly admitted by the selected interpretation*.
A positive ground suffices; an unknown ground is not a negative finding.
An empty list does not establish any ground. -/
def connectionFromAny {Facts : Type} (grounds : List (Facts → FactStatus)) (facts : Facts) : FactStatus :=
  grounds.foldr (fun ground rest => (ground facts).or rest) .negated

/-- Applicability is an additional gate, not a consequence or an execution
authorization. The original rule's conditions and exceptions still apply. -/
def Rule.withProvisionScope {Facts Effect : Type}
    (rule : Rule Facts Effect FactStatus) (scope : ProvisionScope Facts) :
    Rule Facts Effect FactStatus :=
  { rule with applies := fun facts => (scope.status facts).and (rule.applies facts) }

end CnLaw.RulePair
