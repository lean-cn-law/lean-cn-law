namespace ImpactAge
-- Historical Article 38. The causal bridge is an explicit assumption.
def via38 (years : Nat) (causalBridge ageObstacle : Bool) : Bool :=
  decide (years < 16) && causalBridge && ageObstacle
end ImpactAge
