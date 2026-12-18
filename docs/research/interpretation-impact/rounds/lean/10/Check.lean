namespace Check
open Cells Bridge CnLaw.Semantics.ConsumerFraud
open CnLaw.Semantics.CriminalProbation

-- A representative determines the selector, not necessarily the numerical
-- payload. Retain the admissible coordinate inside its own signature.
theorem residualImage {Y Z : Type} (r : Nat → Prop) (cuts ts : List Nat)
    (mode : Nat → Y) (pay : Nat → Y → Z) (valid : represents r cuts ts)
    (uniform : respects r cuts mode) (z : Z) :
    (∃ x, r x ∧ pay x (mode x) = z) ↔
      ∃ t ∈ ts, ∃ x, r x ∧ same cuts x t ∧ pay x (mode t) = z := by
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨t,ht,k⟩ := valid.2 x hx
    exact ⟨t,ht,x,hx,k,by rw [← uniform x t hx (valid.1 _ ht) k]; exact e⟩
  · rintro ⟨t,ht,x,hx,k,e⟩
    exact ⟨x,hx,by rw [uniform x t hx (valid.1 _ ht) k]; exact e⟩

theorem priceImage (r : Nat → Prop) (pick : Nat → Option Nat) (ok : nextSpec r pick)
    (z : Nat) :
    (∃ x, r x ∧ additionalFen x = z) ↔
      ∃ t ∈ sample [16667] pick, ∃ x, r x ∧ same [16667] x t ∧
        (if tier t then 50000 else 3*x) = z := by
  have h := residualImage r [16667] _ tier (fun x m => if m then 50000 else 3*x)
    (cover r _ pick ok) (fun x y _ _ k => priceStable x y k) z
  rw [← h]
  exact exists_congr fun x => and_congr_right fun _ => by rw [← priceReconstruct]

-- Fixed forecasts. Labour numbers are one representative per declared band.
def civil := [128100,550000,60000,1029900,107000000,440000].map additionalFen
def labour := [20,11,3].map fun y =>
  ((CnLaw.Semantics.AnnualLeaveExclusion.bandFor y).map
    CnLaw.Semantics.AnnualLeave.AnnualLeaveBand.days).getD 0
theorem prices : civil = [384300,1650000,180000,3089700,321000000,1320000] := by decide
theorem days : labour = [15,10,5] := by decide
-- Order-preserving YYYYMMDD for these known valid dates only. Not a calendar.
def kt : Term := ⟨20140613,20140613,20150612,by decide,by decide⟩
def k5 := [assess kt true (.crime ⟨20140106,20140107,true,by decide⟩),
           assess kt true (.crime ⟨20140106,20150206,true,by decide⟩),
           assess kt true (.crime ⟨20140106,20151217,true,by decide⟩)]
theorem discovery :
    k5 = [.outsideScope,.revokeJudgeCombine69 .omittedOffence,.outsideScope] := by decide
-- This declaration does not fix a date or duration on any of the three cases.
theorem inTerm (t : Term) (e : Bool) (c : Crime) (a : inside t c.act = true) :
    assess t e (.crime c) = .revokeJudgeCombine69 .newOffence := by
  simp [assess,a]
def sparse := [11,5,0,9,8,2,6]
def points := sample Rule.nested.cuts (fun c => firstAt c sparse)
theorem sparseCover : represents (fun x => x ∈ sparse) Rule.nested.cuts points :=
  cover _ _ _ (firstCorrect _)
theorem hiddenOnFeasible :
    let few := sample [3,9] (fun n => firstAt n [3,5,6,8])
    (∀ x ∈ few, Rule.nested.run x = [false]) ∧ (5 ∈ [3,5,6,8] ∧ Rule.nested.run 5 = [true]) := by
  decide
theorem sameMarginals :
    (∀ y : Bool, (∃ x : Bool, x = y) ↔ (∃ x : Bool, (!x) = y)) ∧
    ¬ (∃ x : Bool, x = true ∧ (!x) = true) := by
  decide
end Check

#print axioms Check.residualImage
#print axioms Check.priceImage
#print axioms Check.prices
#print axioms Check.days
#print axioms Check.discovery
#print axioms Check.inTerm
#print axioms Check.sparseCover
#print axioms Check.hiddenOnFeasible
#print axioms Check.sameMarginals
#eval Check.civil
#eval Check.labour
#eval Check.k5
#eval Rule.nested.cuts
#eval Check.points
#eval Check.points.map Rule.nested.run
#eval [2,3,5,6,8,9].map Rule.nested.run
#eval [2,3,5,6,8,9].map Rule.alt.run
#eval [16666,16667,16668].map CnLaw.Semantics.ConsumerFraud.additionalFen
