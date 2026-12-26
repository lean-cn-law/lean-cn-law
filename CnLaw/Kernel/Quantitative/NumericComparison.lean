import Init

namespace CnLaw
/-- The indices restrict the available constructors without a runtime check.
Lower bounds admit only ≥ and >. A single cut admits either direction.
Equality needs the unrestricted domain because it has two boundaries. -/
inductive NumericComparison : Bool → Bool → Type where
  | ge : NumericComparison upper equality
  | gt : NumericComparison upper equality
  | lt : NumericComparison true equality
  | le : NumericComparison true equality
  | eq : NumericComparison true true
  deriving DecidableEq, Repr

@[simp] abbrev NumericComparison.test (op : NumericComparison upper equality) (x bound : Nat) : Bool :=
  match op with
  | .ge => decide (bound ≤ x)
  | .gt => decide (bound < x)
  | .lt => decide (x < bound)
  | .le => decide (x ≤ bound)
  | .eq => x == bound

end CnLaw
