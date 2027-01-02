import CnLaw.Impact.Rule
import CnLaw.Impact.C19External
namespace ImpactAge
open CnLaw.Semantics.CriminalApplicability
def direct19 (y : Nat) (f : AgeFacts) (detained : Bool) := via19 detained (current y f)
end ImpactAge
