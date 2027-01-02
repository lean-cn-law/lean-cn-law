import CnLaw.Kernel.Quantitative.NumericComparison
import CnLaw.Kernel.Metadata.StaticTags

/-! Shared, typed comparison data. No dependency on generated Norms or parsers. -/
namespace CnLaw.Quantitative

@[legal_auxiliary "通用计量单位，不决定具体法条采用何种单位"] inductive Unit where
  | calendarDay | workingDay | calendarMonth | calendarYear | completedYear | count | yuan
  | calendarCentury
  deriving DecidableEq, BEq, Repr

/-- An ordinal identifies a positive position in an ordered domain.
It is not a counted magnitude or a time duration. Source decoders and
ordinal readers reject zero; this wrapper carries no calendar epoch. -/
structure OrdinalIndex where
  value : Nat
  deriving DecidableEq, BEq, Repr

def Unit.isCalendar : Unit → Bool
  | .calendarDay | .calendarMonth | .calendarYear | .calendarCentury => true
  | _ => false

abbrev Comparison := CnLaw.NumericComparison true true

/-- A caller-supplied identity for the quantity or the period's clock.
Equal identifiers are an explicit test assumption, not a conclusion of parsing. -/
@[legal_auxiliary "通用计数基准标识，不自动认定法律含义"] structure Basis where
  subject : String
  countingConvention : String
  deriving DecidableEq, BEq, Repr

@[legal_auxiliary "通用数量比较数据，具体法律界值由调用方绑定法源"] structure Bound where
  op : Comparison
  value : Nat
  unit : Unit
  basis : Basis
  deriving DecidableEq, Repr

instance : BEq Bound := ⟨fun a b => decide (a = b)⟩

@[legal_auxiliary "纯数值比较，既不决定法定单位也不认定事实"] def Bound.holds (b : Bound) (x : Nat) : Bool :=
  b.op.test x b.value

/-- No arbitrary identifier or finding is synthesized from a missing calendar. -/
@[legal_auxiliary "纯比较工具，计量基准不一致时拒绝比较"] def Bound.disagreesAt (a b : Bound) (x : Nat) : Option Bool :=
  if a.unit != b.unit || a.basis != b.basis then none else some (a.holds x != b.holds x)

end CnLaw.Quantitative
