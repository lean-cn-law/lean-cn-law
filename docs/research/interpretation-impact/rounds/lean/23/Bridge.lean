namespace Bridge23
open CnLaw.LegalModel
open CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases
variable {X Y : Type}
def same (s : StructuredFields X) (x y : X) :=
  s.matching x y = s.fields.map ProjectionField.name

theorem fieldsAgree (s : StructuredFields X) (x y : X) :
    same s x y ↔ ∀ f ∈ s.fields, f.agrees x y = true := by
  unfold same StructuredFields.matching
  generalize s.fields = fs
  induction fs with
  | nil => simp
  | cons f fs ih =>
    cases h : f.agrees x y with
    | true => simp [h,ih]
    | false =>
      have q : (List.filter (fun a : ProjectionField X => a.agrees x y) fs).length ≤ fs.length :=
        List.length_filter_le _ _
      constructor
      · intro e
        have k := congrArg List.length e
        simp [h] at k
        omega
      · intro e
        have k := e f (by simp)
        simp [h] at k

def reusable (s : StructuredFields X) (v : X → Y) :=
  ∀ x y, same s x y → v x = v y

theorem separates (s : StructuredFields X) (v : X → Y) :
    reusable s v ↔ ∀ x y, v x ≠ v y → ∃ f ∈ s.fields, f.agrees x y = false := by
  constructor
  · intro reuse x y ne
    apply Classical.byContradiction
    intro k
    exact ne (reuse x y ((fieldsAgree s x y).mpr (by
      intro f m
      cases h : f.agrees x y with
      | false => exact False.elim (k ⟨f,m,h⟩)
      | true => rfl)))
  · intro separates' x y h
    apply Classical.byContradiction
    intro ne
    obtain ⟨f,m,l⟩ := separates' x y ne
    have k := (fieldsAgree s x y).mp h f m
    simp [l] at k

def signal : ProjectionField Encounter := ProjectionField.on `sig Encounter.signal
def motion : ProjectionField Encounter := ProjectionField.on `mode Encounter.motion
def road : StructuredFields Encounter := { fields := [signal] }
def wrong : StructuredFields Encounter := { fields := [motion] }
theorem roadOK : reusable road stopDuty := by
  intro x y h
  have eq := (fieldsAgree _ _ _).mp h signal (by simp [road])
  simp [signal,ProjectionField.on] at eq
  cases x with
  | mk m a =>
    cases y with
    | mk n b =>
      change a = b at eq
      subst b
      cases m <;> cases n <;> rfl
theorem roadBad : ¬ reusable wrong stopDuty := by
  intro h
  have k := h gc90 ⟨.haltedByCar,true⟩ rfl
  contradiction

def collective : ProjectionField ChargeFacts := ProjectionField.on `collective ChargeFacts.collectiveDecision
def existing : ProjectionField ChargeFacts := ProjectionField.on `existing ChargeFacts.existingTermImplementation
def fee : StructuredFields ChargeFacts := { fields := [collective,existing] }
theorem feeOK (r : AdjustmentReading) : reusable fee (adjustmentAuthority r) := by
  intro x y h
  have a := (fieldsAgree _ _ _).mp h collective (by simp [fee])
  have b := (fieldsAgree _ _ _).mp h existing (by simp [fee])
  simp [collective,existing,ProjectionField.on] at a b
  cases r <;> simp [adjustmentAuthority,a,b]
theorem feeBad : ¬ reusable fee (illegalCharge .strict) := by
  intro h
  have k := h lawfulIncrease {lawfulIncrease with contractBreach := .yes} rfl
  contradiction
theorem readingMatters :
    same fee Fee.witness Fee.witness ∧
    adjustmentAuthority .strict Fee.witness ≠ adjustmentAuthority .existingTerm Fee.witness := by
  exact ⟨rfl,by decide⟩
end Bridge23

#print axioms Bridge23.fieldsAgree
#print axioms Bridge23.separates
#print axioms Bridge23.roadOK
#print axioms Bridge23.roadBad
#print axioms Bridge23.feeOK
#print axioms Bridge23.feeBad
#print axioms Bridge23.readingMatters
