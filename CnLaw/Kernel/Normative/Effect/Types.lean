import CnLaw.Kernel.Logic.Quantifier
import CnLaw.Kernel.Normative.Kind
import CnLaw.Kernel.Entity.ObjectId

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

/-- The explicitly named legal position itself, when its stable legal
identity and normative modality are both independently stated at one
source occurrence. It is neither a case observation nor a tuple of
syntactic operands. -/
structure NamedNormativePosition where
  identity : CnLaw.Objects.ObjectId
  kind : NKind
  deriving Repr

end CnLaw.LegalModel
