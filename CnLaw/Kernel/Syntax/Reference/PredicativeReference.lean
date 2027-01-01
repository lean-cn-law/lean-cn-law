import Linglib.Data.UD.DepRel.Basic

namespace CnLaw

/-- The actual predicative attachment provides a nominal's independently
interpreted content, rather than an ordinary qualification. -/
inductive PredicativeNominalContent where
  | conduct
  /-- The actual event constrains the time of the governing predication. -/
  | duringEvent
  /-- The governing predication precedes this actual event. -/
  | beforeEvent
  /-- The event sets an endpoint for an ongoing predication. -/
  | untilEvent
  /-- A nominal figure is described under the context of an actual
  scene predication. The relation is not a temporal boundary, a
  numerical spatial coordinate, a factual observation or a duty. -/
  | underEventContext
  deriving DecidableEq, Repr, Inhabited

namespace Syntax

/-- A referential relation is anchored to actual source occurrences, not
to the spelling or arity of a word. Role-based readings remain in the
governing clause; a settled explicit antecedent names its source endpoint. -/
inductive ReferentConstraint where
  | distinctFromDependency (role : UD.DepRel)
  | sameFromDependency (role : UD.DepRel)
  | sameFromSource (antecedent : Lean.Name)
  /-- The referent is in the base class but outside an actual preceding
  qualified class, not merely distinct from a named concrete object. -/
  | complementFromSource (antecedent : Lean.Name)
  /-- The source demonstrative refers to its own selected legal instrument,
  not to a concrete object or some independently selected edition. -/
  | currentInstrument
  /-- The immediately preceding authenticated printed sentence supplies
  a discourse reference. No individual event or timestamp is selected. -/
  | precedingSentence
  /-- The temporal pro-form is located relative to a discourse perspective.
  The anchor itself is not supplied as an event, calendar date or edition time. -/
  | discoursePerspective
  deriving DecidableEq, BEq, Repr

end Syntax
end CnLaw
