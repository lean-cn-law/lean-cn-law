namespace Bridge
open Cells CnLaw.Semantics
open CnLaw.Semantics.ConsumerFraud

def tier (p : Nat) := decide (additionalFen p = 50000)
theorem priceStable (p q : Nat) (k : same [16667] p q) : tier p = tier q := by
  have h := k 16667 (by simp)
  have e : max (3*p) 50000 = 50000 ↔ max (3*q) 50000 = 50000 := by omega
  apply Bool.eq_iff_iff.mpr
  unfold tier
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact e
theorem priceReconstruct (p : Nat) :
    additionalFen p = if tier p then 50000 else 3*p := by
  split
  · rename_i h; exact of_decide_eq_true h
  · rename_i h
    have ne : additionalFen p ≠ 50000 := fun m => h (decide_eq_true m)
    unfold additionalFen at *
    omega
theorem notAmount :
    same [16667] 16667 16668 ∧ additionalFen 16667 ≠ additionalFen 16668 := by
  refine ⟨?_,by decide⟩
  intro c hc
  simp at hc
  subst c
  decide

open CnLaw.Semantics.AnnualLeave CnLaw.Semantics.AnnualLeaveExclusion
def leave (y hol : Nat) (paid : Bool) (days sick : Nat) :=
  (bandFor y).map fun b => (b.days,currentGround b hol paid ⟨days,sick⟩)
theorem bandStable (x y : Nat) (k : same [1,10,20] x y) : bandFor x = bandFor y := by
  have h := k 1 (by simp)
  have i := k 10 (by simp)
  have j := k 20 (by simp)
  have a : x = 0 ↔ y = 0 := by omega
  have b : x < 10 ↔ y < 10 := by omega
  have c : x < 20 ↔ y < 20 := by omega
  simp [bandFor,a,b,c]

theorem leaveStable (x y h k p q s t : Nat) (paid : Bool)
    (a : same [1,10,20] x y) (b : same [6,11,16] h k)
    (c : same [20] p q) (d : same [2,3,4] s t) :
    leave x h paid p s = leave y k paid q t := by
  have i := b 6 (by simp)
  have j := b 11 (by simp)
  have l := b 16 (by simp)
  have m := c 20 (by simp)
  have n := d 2 (by simp)
  have o := d 3 (by simp)
  have u := d 4 (by simp)
  have e : 5 < h ↔ 5 < k := by omega
  have f : 10 < h ↔ 10 < k := by omega
  have g : 15 < h ↔ 15 < k := by omega
  unfold leave
  rw [bandStable _ _ a]
  cases bandFor y with
  | none => rfl
  | some z =>
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq]
    refine ⟨trivial,Bool.eq_iff_iff.mpr ?_⟩
    unfold currentGround
    rw [decide_eq_true_iff,decide_eq_true_iff]
    cases z <;> simp only [AnnualLeaveBand.days,sickLimit,e,f,g,m,n,o,u]

theorem leaveBoundary :
    leave 9 0 false 0 2 = some (5,true) ∧ leave 10 0 false 0 2 = some (10,false) ∧
    leave 20 15 false 20 3 = some (15,false) ∧ leave 20 16 false 20 3 = some (15,true) ∧
    leave 20 15 true 20 3 = some (15,true) := by decide

open CnLaw.Semantics.CriminalProbation
theorem crimeStable (t : Term) (e : Bool) (a b : Crime)
    (sameFlag : a.unadjudicated = b.unadjudicated)
    (k : same [t.pronounced,t.finalAt,t.last+1] a.act b.act)
    (h : same [t.finalAt,t.last+1] a.found b.found) :
    assess t e (.crime a) = assess t e (.crime b) := by
  have l := k t.pronounced (by simp)
  have m := k t.finalAt (by simp)
  have n := k (t.last+1) (by simp)
  have p := h t.finalAt (by simp)
  have q := h (t.last+1) (by simp)
  have before : a.act < t.pronounced ↔ b.act < t.pronounced := by omega
  have ends : a.act ≤ t.last ↔ b.act ≤ t.last := by omega
  have disc : a.found ≤ t.last ↔ b.found ≤ t.last := by omega
  simp [assess,inside,m,ends,p,disc,sameFlag,before]
theorem newCrime (t : Term) (e : Bool) (c : Crime)
    (l : t.finalAt ≤ c.act) (h : c.act ≤ t.last) :
    assess t e (.crime c) = .revokeJudgeCombine69 .newOffence := by
  simp [assess,inside,l,h]
theorem omitted (t : Term) (e : Bool) (c : Crime)
    (a : c.act < t.pronounced) (u : c.unadjudicated = true) :
    assess t e (.crime c) =
      if inside t c.found then .revokeJudgeCombine69 .omittedOffence else .outsideScope := by
  have q : ¬ t.finalAt ≤ c.act := by have := t.ordered; omega
  simp [assess,inside,q,a,u]
theorem criminalSwitch :
    let t : Term := ⟨3,5,8,by decide,by decide⟩
    [assess t false (.crime ⟨1,6,true,by decide⟩),
     assess t false (.crime ⟨4,6,true,by decide⟩),
     assess t false (.crime ⟨5,6,true,by decide⟩),
     assess t true (.crime ⟨8,10,true,by decide⟩),
     assess t true (.crime ⟨1,10,true,by decide⟩)] =
      [.revokeJudgeCombine69 .omittedOffence,.outsideScope,
       .revokeJudgeCombine69 .newOffence,.revokeJudgeCombine69 .newOffence,.outsideScope] := by
  decide
end Bridge

#print axioms Bridge.priceStable
#print axioms Bridge.priceReconstruct
#print axioms Bridge.notAmount
#print axioms Bridge.bandStable
#print axioms Bridge.leaveStable
#print axioms Bridge.leaveBoundary
#print axioms Bridge.crimeStable
#print axioms Bridge.newCrime
#print axioms Bridge.omitted
#print axioms Bridge.criminalSwitch
