namespace Extract23
open CnLaw.Semantics.GiftRevocation CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases

open Bound23 Kernel23 Box23
namespace gift
abbrev Row := (Holder) × (Bool) × (Bool) × (Bool) × (Bool)
abbrev Target := Bool
def source (row : Row) : Target :=
  let (a, b, c, d, e) := row
  atWill ⟨b,c,d,e⟩ a
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2.1 y.2.1 z.2.1 && (allowed x.2.2.1 y.2.2.1 z.2.2.1 && (allowed x.2.2.2.1 y.2.2.2.1 z.2.2.2.1 && (allowed x.2.2.2.2 y.2.2.2.2 z.2.2.2.2))))
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.1)
def s2 := field mix (fun r => r.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.1)
def s3 := field mix (fun r => r.2.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.1)
def s4 := field mix (fun r => r.2.2.2.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.2)
def paths : List (Region mix × Target) :=
  [ (conj (s0 [.heir, .legalRepresentative, .other]) (anyRow mix), false),
    (conj (s2 [true]) (anyRow mix), false),
    (conj (s3 [true]) (anyRow mix), false),
    (conj (s4 [true]) (anyRow mix), false),
    (conj (s4 [false]) (conj (s3 [false]) (conj (s2 [false]) (conj (s0 [.donor]) (anyRow mix)))), true)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([.donor,.heir,.legalRepresentative,.other] : List (Holder)).all (fun a => ([false,true] : List (Bool)).all (fun b => ([false,true] : List (Bool)).all (fun c => ([false,true] : List (Bool)).all (fun d => ([false,true] : List (Bool)).all (fun e => ok (a, b, c, d, e)))))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b,c,d,e⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  have v3 := List.all_eq_true.mp v2 c (by cases c <;> decide)
  have v4 := List.all_eq_true.mp v3 d (by cases d <;> decide)
  have v5 := List.all_eq_true.mp v4 e (by cases e <;> decide)
  exact v5
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(.donor, false, false, false, true), (.donor, false, false, true, false), (.donor, false, true, false, false), (.heir, false, false, false, false), (.donor, false, false, false, false)]
def blockers : List Row := [(.donor, false, false, false, false)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 5 := rfl
end gift
#print axioms gift.passed
#print axioms gift.allOK
#print axioms gift.upper
#print axioms gift.exactAnswer
#print axioms gift.incompatible
#print axioms gift.minimum
#print axioms gift.size
namespace period
abbrev Row := (Holder) × (Ground)
abbrev Target := Option Term
def source (row : Row) : Target :=
  let (a, b) := row
  term a b
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2 y.2 z.2)
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2)
def paths : List (Region mix × Target) :=
  [ (conj (s1 [.unlawfulDeathOfDonor, .unlawfulLossOfCivilCapacity, .noneEstablished]) (conj (s0 [.donor, .other]) (anyRow mix)), none),
    (conj (s1 [.seriousInjuryToDonorRights, .seriousInjuryToCloseRelativeRights, .unmetSupportDutyToDonor, .unmetGiftContractDuty, .unlawfulLossOfCivilCapacity, .noneEstablished]) (conj (s0 [.heir, .other]) (anyRow mix)), none),
    (conj (s1 [.seriousInjuryToDonorRights, .seriousInjuryToCloseRelativeRights, .unmetSupportDutyToDonor, .unmetGiftContractDuty, .unlawfulDeathOfDonor, .noneEstablished]) (conj (s0 [.legalRepresentative, .other]) (anyRow mix)), none),
    (conj (s1 [.seriousInjuryToDonorRights, .seriousInjuryToCloseRelativeRights, .unmetSupportDutyToDonor, .unmetGiftContractDuty]) (conj (s0 [.donor]) (anyRow mix)), some .oneYear),
    (conj (s1 [.unlawfulDeathOfDonor]) (conj (s0 [.heir]) (anyRow mix)), some .sixMonths),
    (conj (s1 [.unlawfulLossOfCivilCapacity]) (conj (s0 [.legalRepresentative]) (anyRow mix)), some .sixMonths)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([.donor,.heir,.legalRepresentative,.other] : List (Holder)).all (fun a => ([.seriousInjuryToDonorRights,.seriousInjuryToCloseRelativeRights,.unmetSupportDutyToDonor,.unmetGiftContractDuty,.unlawfulDeathOfDonor,.unlawfulLossOfCivilCapacity,.noneEstablished] : List (Ground)).all (fun b => ok (a, b))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  exact v2
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(.donor, .unlawfulDeathOfDonor), (.heir, .unlawfulLossOfCivilCapacity), (.legalRepresentative, .seriousInjuryToDonorRights), (.donor, .seriousInjuryToDonorRights), (.heir, .unlawfulDeathOfDonor), (.legalRepresentative, .unlawfulLossOfCivilCapacity)]
def blockers : List Row := [(.heir, .unlawfulDeathOfDonor), (.donor, .seriousInjuryToDonorRights), (.legalRepresentative, .unlawfulLossOfCivilCapacity), (.heir, .unlawfulLossOfCivilCapacity)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 6 := rfl
end period
#print axioms period.passed
#print axioms period.allOK
#print axioms period.upper
#print axioms period.exactAnswer
#print axioms period.incompatible
#print axioms period.minimum
#print axioms period.size
namespace risk
abbrev Row := (Bool) × (Bool) × (Bool) × (Bool) × (Bool)
abbrev Target := LiabilityOutcome
def source (row : Row) : Target :=
  let (a, b, c, d, e) := row
  selfRiskParticipantOutcome a b c d e
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2.1 y.2.1 z.2.1 && (allowed x.2.2.1 y.2.2.1 z.2.2.1 && (allowed x.2.2.2.1 y.2.2.2.1 z.2.2.2.1 && (allowed x.2.2.2.2 y.2.2.2.2 z.2.2.2.2))))
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.1)
def s2 := field mix (fun r => r.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.1)
def s3 := field mix (fun r => r.2.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.1)
def s4 := field mix (fun r => r.2.2.2.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.2)
def paths : List (Region mix × Target) :=
  [ (conj (s4 [false]) (conj (s3 [false]) (conj (s2 [true]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix))))), .noLiability),
    (conj (s3 [true]) (conj (s2 [true]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix)))), .ordinaryLiability),
    (conj (s4 [true]) (conj (s2 [true]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix)))), .ordinaryLiability),
    (conj (s0 [false]) (anyRow mix), .otherLawApplies),
    (conj (s1 [false]) (anyRow mix), .otherLawApplies),
    (conj (s2 [false]) (anyRow mix), .otherLawApplies)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([false,true] : List (Bool)).all (fun a => ([false,true] : List (Bool)).all (fun b => ([false,true] : List (Bool)).all (fun c => ([false,true] : List (Bool)).all (fun d => ([false,true] : List (Bool)).all (fun e => ok (a, b, c, d, e)))))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b,c,d,e⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  have v3 := List.all_eq_true.mp v2 c (by cases c <;> decide)
  have v4 := List.all_eq_true.mp v3 d (by cases d <;> decide)
  have v5 := List.all_eq_true.mp v4 e (by cases e <;> decide)
  exact v5
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(true, true, true, false, false), (true, true, true, false, true), (true, true, true, true, false), (false, true, true, false, false), (true, false, true, false, false), (true, true, false, false, false)]
def blockers : List Row := [(true, true, true, false, false)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 6 := rfl
end risk
#print axioms risk.passed
#print axioms risk.allOK
#print axioms risk.upper
#print axioms risk.exactAnswer
#print axioms risk.incompatible
#print axioms risk.minimum
#print axioms risk.size
namespace safety
abbrev Row := (Bool) × (Bool) × (Bool) × (Bool) × (Bool)
abbrev Target := LiabilityOutcome
def source (row : Row) : Target :=
  let (a, b, c, d, e) := row
  safetyObligationOutcome a b c d e
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2.1 y.2.1 z.2.1 && (allowed x.2.2.1 y.2.2.1 z.2.2.1 && (allowed x.2.2.2.1 y.2.2.2.1 z.2.2.2.1 && (allowed x.2.2.2.2 y.2.2.2.2 z.2.2.2.2))))
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.1)
def s2 := field mix (fun r => r.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.1)
def s3 := field mix (fun r => r.2.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.1)
def s4 := field mix (fun r => r.2.2.2.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.2)
def paths : List (Region mix × Target) :=
  [ (conj (s3 [true]) (conj (s2 [false]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix)))), .noLiability),
    (conj (s4 [false]) (conj (s3 [true]) (conj (s2 [true]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix))))), .ordinaryLiability),
    (conj (s4 [true]) (conj (s3 [true]) (conj (s2 [true]) (conj (s1 [true]) (conj (s0 [true]) (anyRow mix))))), .supplementaryLiability),
    (conj (s0 [false]) (anyRow mix), .otherLawApplies),
    (conj (s1 [false]) (anyRow mix), .otherLawApplies),
    (conj (s3 [false]) (anyRow mix), .otherLawApplies)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([false,true] : List (Bool)).all (fun a => ([false,true] : List (Bool)).all (fun b => ([false,true] : List (Bool)).all (fun c => ([false,true] : List (Bool)).all (fun d => ([false,true] : List (Bool)).all (fun e => ok (a, b, c, d, e)))))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b,c,d,e⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  have v3 := List.all_eq_true.mp v2 c (by cases c <;> decide)
  have v4 := List.all_eq_true.mp v3 d (by cases d <;> decide)
  have v5 := List.all_eq_true.mp v4 e (by cases e <;> decide)
  exact v5
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(true, true, false, true, false), (true, true, true, true, false), (true, true, true, true, true), (false, true, false, true, false), (true, false, false, true, false), (true, true, false, false, false)]
def blockers : List Row := [(true, true, false, true, false)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 6 := rfl
end safety
#print axioms safety.passed
#print axioms safety.allOK
#print axioms safety.upper
#print axioms safety.exactAnswer
#print axioms safety.incompatible
#print axioms safety.minimum
#print axioms safety.size
namespace fee
abbrev Row := (AdjustmentReading) × (Evidence) × (Evidence)
abbrev Target := Evidence
def source (row : Row) : Target :=
  let (a, b, c) := row
  adjustmentAuthority a {Fee.witness with collectiveDecision := b, existingTermImplementation := c}
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2.1 y.2.1 z.2.1 && (allowed x.2.2 y.2.2 z.2.2))
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.1)
def s2 := field mix (fun r => r.2.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2)
def paths : List (Region mix × Target) :=
  [ (conj (s1 [.no]) (conj (s0 [.strict]) (anyRow mix)), .no),
    (conj (s2 [.no]) (conj (s1 [.no]) (anyRow mix)), .no),
    (conj (s1 [.unknown]) (conj (s0 [.strict]) (anyRow mix)), .unknown),
    (conj (s2 [.unknown]) (conj (s1 [.no, .unknown]) (conj (s0 [.existingTerm]) (anyRow mix))), .unknown),
    (conj (s2 [.no, .unknown]) (conj (s1 [.unknown]) (anyRow mix)), .unknown),
    (conj (s2 [.yes]) (conj (s0 [.existingTerm]) (anyRow mix)), .yes),
    (conj (s1 [.yes]) (anyRow mix), .yes)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([.strict,.existingTerm] : List (AdjustmentReading)).all (fun a => ([.no,.unknown,.yes] : List (Evidence)).all (fun b => ([.no,.unknown,.yes] : List (Evidence)).all (fun c => ok (a, b, c)))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b,c⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  have v3 := List.all_eq_true.mp v2 c (by cases c <;> decide)
  exact v3
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(.strict, .no, .unknown), (.existingTerm, .no, .no), (.strict, .unknown, .yes), (.existingTerm, .no, .unknown), (.existingTerm, .unknown, .no), (.strict, .yes, .no), (.existingTerm, .no, .yes)]
def blockers : List Row := [(.existingTerm, .no, .unknown), (.strict, .no, .unknown), (.existingTerm, .unknown, .yes), (.existingTerm, .no, .no), (.strict, .no, .no)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 7 := rfl
end fee
#print axioms fee.passed
#print axioms fee.allOK
#print axioms fee.upper
#print axioms fee.exactAnswer
#print axioms fee.incompatible
#print axioms fee.minimum
#print axioms fee.size
namespace road
abbrev Row := (Motion) × (Bool)
abbrev Target := Bool
def source (row : Row) : Target :=
  let (a, b) := row
  stopDuty ⟨a,b⟩
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2 y.2 z.2)
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2)
def paths : List (Region mix × Target) :=
  [ (conj (s1 [true]) (anyRow mix), false),
    (conj (s1 [false]) (anyRow mix), true)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([.walking,.haltedByCar,.waiting] : List (Motion)).all (fun a => ([false,true] : List (Bool)).all (fun b => ok (a, b))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by cases a <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by cases b <;> decide)
  exact v2
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(.walking, true), (.walking, false)]
def blockers : List Row := []
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 2 := rfl
end road
#print axioms road.passed
#print axioms road.allOK
#print axioms road.upper
#print axioms road.exactAnswer
#print axioms road.incompatible
#print axioms road.minimum
#print axioms road.size
end Extract23
