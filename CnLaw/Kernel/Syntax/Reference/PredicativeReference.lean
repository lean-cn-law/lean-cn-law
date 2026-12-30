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
  deriving DecidableEq, Repr, Inhabited

namespace Syntax

/-- A referential relation is anchored to actual source occurrences, not
to the spelling or arity of a word. Role-based readings remain in the
governing clause; a settled explicit antecedent names its source endpoint. -/
inductive ReferentConstraint where
  | distinctFromDependency (role : UD.DepRel)
  | sameFromDependency (role : UD.DepRel)
  | sameFromSource (antecedent : Lean.Name)
  deriving DecidableEq, BEq, Repr

end Syntax
end CnLaw
