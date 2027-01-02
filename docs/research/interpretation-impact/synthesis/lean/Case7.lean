import Notice7
import Ranked
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Records

/- Scope: publication and conditional replays. The inputs are checked
   separately. No assumption of the authenticity of missing attachments. -/
namespace S7.Case
open S3Docket S3Rank S2Route RuleGauge.Contest RuleGauge.Fulfil
open S7.Notice

inductive Item where
 | award | dispute82 | dispute83 | withdrawal89 | sanction3
 deriving DecidableEq, Repr
inductive Entry where
 | nextParty | restart | conditional | terminate | penalty
 deriving DecidableEq, Repr

-- Correction dates, not retrieval dates. DG1 is from an indexed
-- government text. The direct-source-only lane does not rely on DG1.
def noneSeen : Ledger Item Entry := fun _ _ _ => False
def dg2 := add noneSeen .award 20251126 .restart
def joined := add dg2 .award 20251031 .nextParty

theorem lateAnswer (d : Nat) (x : Entry) :
    last joined .award 20251126 d x ↔ d = 20251126 ∧ x = .restart := by
  have old : dg2 .award 20251126 .restart := .inr ⟨rfl,rfl,rfl⟩
  exact (late dg2 (by decide : 20251031 < 20251126) (Nat.le_refl _) old).trans
    (arrives noneSeen (Nat.le_refl _) (by intro i y z; exact z.elim))

theorem historical (d : Nat) (x : Entry) :
    (¬last dg2 .award 20251103 d x) ∧
    (last joined .award 20251103 d x ↔ d = 20251031 ∧ x = .nextParty) := by
  have zero : ∀ i y, dg2 .award i y → i ≤ 20251103 → False := by
    rintro i y (u|⟨_,rfl,_⟩) g
    · exact u
    · omega
  exact ⟨fun h => zero _ _ h.2.1 h.1,
    arrives dg2 (by decide) (fun i y a g => (zero _ _ a g).elim)⟩

-- Contract refusal supplies a permission check, not an actual choice.
-- 2,3 stand for ranked candidates AFTER removing the original. No
-- assumption that number 3 was a viable successor on any later date.
theorem twoChoices (v : Nat → Bool) (atTwo : v 2 = true) :
    pick v [2,3] = some 2 ∧ prefixOf v [2,3] = [2] ∧
    refusalOK true .nextCandidate (pick v [2,3]).isSome = true ∧
    ∀ z, refusalOK true .restart z = true := by
  refine ⟨by simp [pick,atTwo],by simp [prefixOf,atTwo],
    (navigation [2,3] v).mpr ⟨2,by simp,atTwo⟩,?_⟩
  exact fun z => (restart_independent true z false).2

theorem sameSelection (v w : Nat → Bool) (atTwo : v 2 = true) :
    pick v [2,3] = pick w [2,3] ↔ w 2 = true := by
  rw [equal_iff,(twoChoices v atTwo).2.1]
  constructor
  · intro yes
    exact (yes 2 (by simp)).symm.trans atTwo
  · intro yes i mem
    have e : i = 2 := by simpa using mem
    subst i
    exact atTwo.trans yes.symm

theorem prices :
    (347616000 : Nat) - 341280000 = 6336000 ∧
    (3480928 : Nat) - 3430240 = 50688 := by decide

theorem separatelyKeyed (m : Ledger Item Entry) (t d : Nat) (x : Entry) :
    (last (add m .withdrawal89 20251223 .terminate) .dispute82 t d x ↔
      last m .dispute82 t d x) ∧
    (last (add m .withdrawal89 20251223 .terminate) .dispute83 t d x ↔
      last m .dispute83 t d x) ∧
    (last (add m .sanction3 20260414 .penalty) .dispute82 t d x ↔
      last m .dispute82 t d x) :=
  ⟨immaterial m (.inl (by decide)),immaterial m (.inl (by decide)),
    immaterial m (.inl (by decide))⟩

-- Conditional on the subject and admitted facts, both branches remove
-- the reported winner. They disagree on the next act. No default pool.
def pre (a : Alternatives) (l : Bool) : State :=
  ⟨.named,.established,a.meets,!a.pool.isEmpty,l⟩
theorem branch (e : Evidence) (h : clearFor e) (s : Subject)
    (ok : s = .procedure ∨ s = .result) (a : Alternatives) (l : Bool) :
    dispose e s .named .established a l =
      .upheld (if a.replace then .invalidateReplace else .invalidateRestart) ∧
    (output false (pre a l) = (.voidAward,none)) ∧
    ((resolve s .named .established a l).replaces = true ↔ a.replace = true) := by
  refine ⟨dispatch e s (pre a l) a h ok ⟨rfl,rfl⟩,?_,?_⟩
  · simp [output,pair,pre,outcome]
    split <;> rfl
  · rw [replace_iff]
    exact ⟨fun t => t.2.2.2, fun w => ⟨ok,.inl rfl,by decide,w⟩⟩

theorem fork (e : Evidence) (h : clearFor e) (s : Subject)
    (ok : s = .procedure ∨ s = .result) :
    ∃ a b : Alternatives,
     dispose e s .named .established a false = .upheld .invalidateReplace ∧
     dispose e s .named .established b false = .upheld .invalidateRestart := by
  obtain ⟨a,_,y⟩ := reachable S3Docket.t e h s ok
  obtain ⟨b,_,z⟩ := reachable S3Docket.u e h s ok
  exact ⟨a,b,y,z⟩

theorem withdrawn (e : Evidence) (x : e.withdrawalWritten = true)
    (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (l : Bool) :
    (dispose e s p i a l = .terminate ↔ rejectGround e = false) ∧
    (dispose e s p i a l = .concurrentGrounds ↔ rejectGround e = true) := by
  cases h : rejectGround e <;> simp [dispose,x,h]

-- Five is a numeric equality test for a published rate. The legal
-- input for a false bid on this single-track example is fiveToTen.
theorem separatePenalty (l : Nat) (serious crime : Bool) :
    (supplier [.falseBid true] {} l serious crime).fine = .fiveToTen ∧
    (supplier [.falseBid true] {} l serious crime).invalid = true ∧
    (supplier [.falseBid true] {} l serious crime).exclusion = some exclusionYears ∧
    exclusionYears.permits 1 = true ∧
    permittedFine .fiveToTen 96000000 480000 = some true := by
  refine ⟨rfl,(invalidity_iff ..).mpr (.inl ⟨.falseBid true,by simp,rfl⟩),rfl,rfl,?_⟩
  exact fixed_in_band _ _ rfl

theorem amount (b : Nat) :
    (permittedFine .five b 480000 = some true ↔ b = 96000000) ∧
    (permittedFine .fiveToTen b 480000 = some true ↔ 48000000 ≤ b ∧ b ≤ 96000000) := by
  by_cases z : b = 0
  · subst b
    decide
  · simp [permittedFine,z]; omega

theorem noStampClaim (asserted : Bool) :
    documentary .domestic false false asserted = true := rfl
end S7.Case
