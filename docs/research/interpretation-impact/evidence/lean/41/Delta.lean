import Trial
namespace Delta41
open Stream41 Partial41 CnLaw.Examples.GuidingCases Trial41
def fullObs (r : Stream189) : Option Gate → Option Bool
  | none => r.benefitEstablished
  | some i => obs r i
def fullNeed : Option Gate → Bool
  | none => true
  | some i => need i
def five (r : Stream189) := ∃ x, agrees (obs r) x ∧ allOf need x
def sixG (r : Stream189) := ∃ x, agrees (fullObs r) x ∧ allOf fullNeed x
theorem sixMay (r : Stream189) : sixG r ↔ five r ∧ r.benefitEstablished ≠ some false := by
  unfold sixG five
  rw [possible,possible]
  exact ⟨fun h => ⟨fun k => h (some k),h none⟩,
    fun h k => by cases k with
                   | none => exact h.2
                   | some i => exact h.1 i⟩
theorem lost (r : Stream189) : five r ∧ ¬sixG r ↔ five r ∧ r.benefitEstablished = some false := by
  rw [sixMay]
  by_cases h : five r <;> simp [h]
theorem sixMust (r : Stream189) :
    (∀ x, agrees (fullObs r) x → allOf fullNeed x) ↔ route189 r = .mayConsiderBenefit := by
  rw [forced,(structureOfRoute r).2,←(structureOfRoute r).1,certainEntry,forced]
  exact ⟨fun h => ⟨fun k => h (some k),h none⟩,
    fun h k => by cases k with
                   | none => exact h.2
                   | some i => exact h.1 i⟩

def gates (r : Stream189) := decide (r.activeExclusive ≠ some false ∧ r.similarElsewhere ≠ some false ∧
  r.consent ≠ some true ∧ r.reductionRequested ≠ some false ∧ r.lossHardToDetermine ≠ some false)
def mark (r : Stream189) :=
  if gates r then (if r.benefitEstablished = some false then '5' else '6') else '0'
theorem gateSpec (r : Stream189) :
    (mark r = '6' ↔ sixG r) ∧ (mark r = '5' ↔ five r ∧ ¬sixG r) ∧
    (mark r = '0' ↔ ¬five r) := by
  have g : gates r = true ↔ five r := by
    unfold five gates
    rw [decide_eq_true_eq,possibleEntry]
  rw [lost,sixMay,←g]
  unfold mark
  cases gates r <;> by_cases b : r.benefitEstablished = some false <;> simp [b]
#eval IO.println ("gates=" ++ String.ofList ((List.range 729).map fun i => mark (input i)))
end Delta41

#print axioms Delta41.sixMay
#print axioms Delta41.lost
#print axioms Delta41.sixMust
#print axioms Delta41.gateSpec
