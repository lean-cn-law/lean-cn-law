import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Normative.Norm

namespace CnLaw.LegalModel

/-- A tree-local declaration that this sentence is to be compared as one
unconditional subject–predicate norm. Sentences with other shapes need a
different projection; a generic `NKind` value does not opt in. -/
structure SimpleNormEffect where
  kind : NKind

/-- A predicate whose participants or scope must be checked before its
surface wording can be compared. It cannot use simplePredication. -/
structure RelationalNormEffect where
  kind : NKind
  distribution : Option ScopeQuantifier

end CnLaw.LegalModel
