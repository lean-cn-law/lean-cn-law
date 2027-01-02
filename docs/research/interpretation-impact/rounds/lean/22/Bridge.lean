namespace Bridge22
open Raw22 CnLaw.Semantics.GiftRevocation CnLaw.Examples.GuidingCases Std.Time
open Ground

inductive Start where | actual | constructive
  deriving DecidableEq

def grounds : String → List Ground
  | "self" => [seriousInjuryToDonorRights]
  | "kin" => [seriousInjuryToCloseRelativeRights]
  | "duty" => [unmetSupportDutyToDonor]
  | "contract" => [unmetGiftContractDuty]
  | _ => []
def starts : String → List Start
  | "actual" => [.actual]
  | "constructive" => [.constructive]
  | _ => []
def pair (t : List String) : List (Ground × Start) :=
  if t.contains "year" && t.contains "someReason" &&
      t.contains "nonperformance" && t.contains "and" &&
      t.contains "severe" && t.contains "rights" then
    (t.flatMap grounds).flatMap (fun g => (t.flatMap starts).map (fun b => (g,b)))
  else []

theorem reasonCount : (labels663.flatMap pair).length = 8 := by
  rw [raw663]
  decide

theorem annual (h : Holder) (g : Ground) (b : Start) :
    (h = .donor ∧ (g,b) ∈ labels663.flatMap pair) ↔ term h g = some .oneYear := by
  rw [raw663]
  cases h <;> cases g <;> cases b <;> decide

theorem earlier (a b : PlainDate) :
    anchor (some a) (some b) =
      some (if a.toEpochDay.val ≤ b.toEpochDay.val then a else b) := by rfl

theorem startsMatter (a b : PlainDate) (e : b.toEpochDay.val < a.toEpochDay.val) :
    anchor (some a) (some b) = some b ∧ anchor (some a) (some b) ≠ some a := by
  have n : ¬ a.toEpochDay.val ≤ b.toEpochDay.val := by omega
  have ne : b ≠ a := by
    intro w
    subst b
    omega
  simp [earlier,n,ne]

theorem missingStart : anchor none none = none := rfl

-- Conditional abstraction: one common nondecreasing timeliness test on the start order
-- in the direction "earlier passes -> later passes".
theorem passEarlier (a b : Nat) (ok : Nat → Bool)
    (mono : ∀ i j, i ≤ j → ok i = true → ok j = true) :
    ok (min a b) = (ok a && ok b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]
    have q := mono a b h
    cases ea : ok a <;> cases eb : ok b <;> simp_all
  · have j : b ≤ a := by omega
    rw [Nat.min_eq_right j]
    have q := mono b a j
    cases ea : ok a <;> cases eb : ok b <;> simp_all

def block (t : List String) (g : Gift) :=
  (t.contains "notary" && g.notarized) || (t.contains "protected" && g.protectedPurpose)
def grant (t : List String) (g : Gift) (h : Holder) :=
  t.contains "donor" && h == .donor && t.contains "beforeTransfer" && !g.rightsTransferred &&
    t.contains "exclude" && !block t g

theorem from658 (g : Gift) (h : Holder) :
    labels658.any (fun t => grant t g h) = atWill g h := by
  rw [raw658]
  rcases g with ⟨d,r,n,p⟩
  cases h <;> cases r <;> cases n <;> cases p <;> rfl

def rule90 (t : List String) (m : Motion) (signal : Bool) :=
  if t.contains "exceptBoth" then !signal else (m == .walking || !signal)
theorem two90 (m : Motion) (s : Bool) :
    labels90.map (fun t => rule90 t m s) =
      [stopDuty ⟨m,s⟩, m == .walking || !s] := by
  rw [raw90]
  cases m <;> cases s <;> rfl

theorem gap90 (m : Motion) (s : Bool) :
    stopDuty ⟨m,s⟩ ≠ (m == .walking || !s) ↔ m = .walking ∧ s = true := by
  cases m <;> cases s <;> decide

def outcome (b : Option Bool) := route189 {sample189 with benefitEstablished := b}
def bind (t : List String) (a b : Option Bool) :=
  outcome (if t.contains "fromOriginal" then a else b)
theorem two189 (a b : Option Bool) :
    labels189.map (fun t => bind t a b) = [outcome a, outcome b] := by
  rw [raw189]
  rfl

theorem gap189 (a b : Option Bool) :
    outcome a ≠ outcome b ↔ ¬ (a = some true ↔ b = some true) := by
  cases a with
  | none => cases b with
    | none => decide
    | some y => cases y <;> decide
  | some x =>
    cases b with
    | none => cases x <;> decide
    | some y => cases x <;> cases y <;> decide

theorem identical189 :
    outcome none = outcome (some false) ∧ (none : Option Bool) ≠ some false ∧
    outcome (some true) ≠ outcome none := by decide
end Bridge22

#print axioms Bridge22.reasonCount
#print axioms Bridge22.annual
#print axioms Bridge22.earlier
#print axioms Bridge22.startsMatter
#print axioms Bridge22.missingStart
#print axioms Bridge22.passEarlier
#print axioms Bridge22.from658
#print axioms Bridge22.two90
#print axioms Bridge22.gap90
#print axioms Bridge22.two189
#print axioms Bridge22.gap189
#print axioms Bridge22.identical189
