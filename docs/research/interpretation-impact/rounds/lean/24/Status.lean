namespace Status24
open CnLaw.Semantics.PropertyOvercharge CnLaw.Interpretation.NodeObservation
def rank : Evidence → Nat
 | .no => 0
 | .unknown => 1
 | .yes => 2
def view : Evidence → Option Bool
 | .no => some false
 | .unknown => none
 | .yes => some true
def gate (x : ChargeFacts) := both (negate (breach x)) x.otherAdjustmentRequirements
def fee (y u v w : Evidence) := negate (both y (both (either u v) w))

theorem through (y u v w : Evidence) :
    negate (both y (both u w)) ≠ fee y u v w ↔
      rank u < rank v ∧ rank u < rank (both y w) := by
  cases y <;> cases u <;> cases v <;> cases w <;> decide

theorem change (x : ChargeFacts) :
    illegalCharge .strict x ≠ illegalCharge .existingTerm x ↔
    x.kind = .rateIncrease ∧
    rank x.collectiveDecision < rank x.existingTermImplementation ∧
    rank x.collectiveDecision < rank (gate x) := by
  cases k : x.kind <;> simp only [illegalCharge,k] <;> try simp
  exact through _ _ _ _

theorem known (y u v w : Evidence) :
    compareKnown (view (negate (both y (both u w)))) (view (fee y u v w)) = .distinguished ↔
      u = .no ∧ v = .yes ∧ both y w = .yes := by
  cases y <;> cases u <;> cases v <;> cases w <;> decide

theorem visible (x : ChargeFacts) :
    compareKnown (view (illegalCharge .strict x)) (view (illegalCharge .existingTerm x)) =
      .distinguished ↔ x.kind = .rateIncrease ∧ x.collectiveDecision = .no ∧
      x.existingTermImplementation = .yes ∧ gate x = .yes := by
  have eq : ∀ t : Evidence, compareKnown (view t) (view t) ≠ .distinguished := by
    intro t
    cases t <;> decide
  cases k : x.kind <;> simp [illegalCharge,k,eq]
  exact known _ _ _ _

theorem partition (u v : Evidence) :
    u ≠ v ↔ compareKnown (view u) (view v) = .distinguished ∨
      (u = .unknown ∧ v ≠ .unknown) ∨ (u ≠ .unknown ∧ v = .unknown) := by
  cases u <;> cases v <;> decide

theorem strictWhenKnown (x : ChargeFacts)
    (h : compareKnown (view (illegalCharge .strict x)) (view (illegalCharge .existingTerm x)) =
      .distinguished) :
    illegalCharge .strict x ≠ illegalCharge .existingTerm x := (partition _ _).mpr (.inl h)

def witness : ChargeFacts := { Fee.witness with existingTermImplementation := .unknown }
theorem missed :
    illegalCharge .strict witness = .yes ∧ illegalCharge .existingTerm witness = .unknown ∧
    compareKnown (view (illegalCharge .strict witness)) (view (illegalCharge .existingTerm witness))
      = .unresolved := by decide
end Status24

#print axioms Status24.through
#print axioms Status24.change
#print axioms Status24.known
#print axioms Status24.visible
#print axioms Status24.partition
#print axioms Status24.strictWhenKnown
#print axioms Status24.missed
