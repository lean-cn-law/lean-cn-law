import Linglib.Data.UD.DepRel

namespace CnLaw

/-- The actual predicative attachment provides a nominal's independently
interpreted content, rather than an ordinary qualification. -/
inductive PredicativeNominalContent where
  | conduct
  /-- The actual event constrains the time of the governing predication. -/
  | duringEvent
  deriving DecidableEq, Repr, Inhabited

namespace Syntax

/-- A referential distinction is anchored to an actual grammatical role
in the selected governing occurrence, not to the spelling of a person. -/
inductive ReferentConstraint where
  | distinctFromDependency (role : UD.DepRel)
  deriving BEq, Repr

end Syntax
end CnLaw
