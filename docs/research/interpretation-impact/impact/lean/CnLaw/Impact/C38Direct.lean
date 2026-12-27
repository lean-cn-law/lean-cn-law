import CnLaw.Impact.Rule
import CnLaw.Impact.C38External
namespace ImpactAge
open CnLaw.Semantics.CriminalApplicability
def direct38 (y : Nat) (f : AgeFacts) (bridge : Bool) := via38 y bridge (current y f)
end ImpactAge
