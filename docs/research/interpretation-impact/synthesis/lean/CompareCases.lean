import Witness
import GZ12
import Remake

/- The signed project/lot, the identity mapping and the role of the
   queried candidate are inputs, not outputs of reading a legal text.
   This compares local predicates, not final outcomes across cases. -/
namespace S5Cases
open RuleGauge RuleGauge.Contest S4Proc S5Panel
def code (a b : Bool) : String := (if a then "1" else "0") ++ (if b then "1" else "0")

inductive Wording | th | spb
  deriving DecidableEq, Repr
def top (r : Nat) := r == 1 || r == 2

-- The two clauses have different effects. Only ask whether each
-- named restriction is triggered for this bidder in the two-lot slice.
-- TH: first candidate in lot 1, proposed rank 1/2 in lot 2.
-- SPB: first in each lot, no third lot ranked first. No winner choice.
def trigger (word : Wording) (bound : Bool) (first bidder r : Nat) : Bool :=
  S3Examples.blocked bound first bidder &&
    match word with | .th => top r | .spb => r == 1

theorem separation (bound : Bool) (first bidder r : Nat) :
    trigger .th bound first bidder r ≠ trigger .spb bound first bidder r ↔
      bound = true ∧ first = bidder ∧ r = 2 := by
  cases bound with
  | false => simp [trigger,S3Examples.blocked]
  | true =>
    by_cases a : first = bidder
    · subst bidder
      by_cases b : r = 1
      · subst r; simp [trigger,top,S3Examples.blocked]
      · have d : (r == 1) = false := by simpa using b
        simp [trigger,top,S3Examples.blocked,d]
    · have h : (first == bidder) = false := by simpa using a
      simp [trigger,S3Examples.blocked,h,a]

theorem rankChange (word : Wording) (r : Nat) (a b i : Nat) :
    trigger word true a i r ≠ trigger word true b i r ↔
      (match word with | .th => top r | .spb => r == 1) = true ∧
        a ≠ b ∧ (a = i ∨ b = i) := by
  have t := S3Examples.veto_delta true a b i
  cases word <;> simp only [trigger]
  · cases top r <;> simp at t ⊢ <;> assumption
  · cases (r == 1) <;> simp at t ⊢ <;> assumption

-- Seen separately, grade and project-specific evidence can point
-- in opposite directions. A missing credential is not filled by this.
theorem distinctGate (g h cutoff : Nat) :
    (∃ n, S4GZ.gradeGate g h = some n ∧ cutoff ≤ n) ↔
      cutoff ≤ g ∧ cutoff ≤ h := by
  rw [S4GZ.gradePair]
  simp
  omega

theorem gradeRoute (a b : Bool) :
    (pGZ_one.bad.contains (code a b) = false ↔ S4GZ.bonus a b = true) ∧
    (pGZ_all.bad.contains (code a b) = false ↔
      ∃ n, S4GZ.gradeGate (if a then 3 else 1) (if b then 3 else 1) = some n ∧ 2 ≤ n) := by
  rw [distinctGate]
  cases a <;> cases b <;> decide

-- A linked complaint assertion does not entail the same outcome in each
-- surviving state. The live 00 and 11 rows reach opposite branches.
theorem whFork (a b : Bool) :
    (pWH_link.bad.contains (code a b) = false ↔ a = b) ∧
    (a = b → wh a b = .upheld (if a then .rescindReplace else .rescindRestart)) := by
  rw [whFormula]
  cases a <;> cases b <;> decide

theorem whPair (a b : Route.Supplier) (diff : a.id ≠ b.id) (eq : a.head = b.head) :
    Party.contractClear false [.single a,.single b] = false ∧
    pWH_link.status = .holds ∧ pWH_copy.status = .mixed ∧
    wh false false ≠ wh true true := by
  obtain ⟨e,g,h⟩ := whEvidence a b diff eq
  rw [g,h]
  exact ⟨e,by decide,by decide,by decide⟩

-- A procedure having ended in re-designation is NOT an independent
-- certificate of a particular candidate. No candidate ID is inferred.
theorem countAndRole (a : Alternatives) :
    let n := a.meets
    let y := !a.pool.isEmpty
    (pFJ_count.bad.contains (code n y) = true ↔ n = true ∧ y = false) ∧
    dispose cleared .result .named .possible a false = .upheld (fj true n y) ∧
    (fjCode (fj true n y) = 2 ↔ n = true ∧ y = true) := by
  dsimp only
  refine ⟨?_,actualFJ true _ _ a rfl rfl,?_⟩
  · generalize a.meets = n
    generalize a.pool.isEmpty = k
    cases n <;> cases k <;> decide
  · rw [(fjFormula ..).1]
    cases a.meets <;> cases a.pool.isEmpty <;> decide

theorem twoFoils :
    (S2Route.noNext.meets, !S2Route.noNext.pool.isEmpty, S2Route.noNext.replace)
      = (true,false,false) ∧
    (∃ a : Alternatives, a.meets = false ∧ !a.pool.isEmpty = true ∧
     dispose cleared .result .named .possible a false = .upheld .invalidateRestart) ∧
    pFJ_count.status = .mixed ∧ pFJ_reverse.status = .mixed ∧
    pFJ_eligible.status = .holds :=
  ⟨S2Route.four_cells.2.2.1,coherentNotFree,by decide⟩

open S3Decision in
theorem notSimultaneous :
    revoke (.live oldFJ) S3Decision.fj 18 23 = some (.waiting oldFJ 23) ∧
    current (.waiting oldFJ 23) = none ∧
    renew (.waiting oldFJ 23) 18 23 newFJ = some (.live newFJ) ∧
    oldFJ.action ≠ newFJ.action ∧
    renew (.waiting oldFJ 23) 18 23 otherFJ = none :=
  ⟨fjReplay.2.1,rfl,fjReplay.2.2.1,fjReplay.2.2.2.1,fjReplay.2.2.2.2.2.1⟩

end S5Cases
