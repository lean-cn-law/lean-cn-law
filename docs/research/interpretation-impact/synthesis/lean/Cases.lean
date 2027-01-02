import Retention
import Range

/- Conditional replays of the externally transcribed records. No theorem
   here turns a finding, an admission, or a date into a proved legal fact. -/
namespace S2Case
open S2Route S2Version S2Range RuleGauge RuleGauge.Contest

-- JM2 and JM7. No identity of equipment, proof or claimant is presumed.
theorem two_files (e f : Evidence) (a b : Alternatives) (i j : Impact)
    (u v : Bool) (he : clearFor e) (hf : clearFor f)
    (hi : i ≠ .none) (hj : j ≠ .none) :
    dispose e .documents .named i a u = .upheld .invalidateRestart ∧
    dispose f .documents .named j b v = .upheld .invalidateRestart :=
  ⟨(file_gate ..).mpr ⟨he,hi,rfl⟩,(file_gate ..).mpr ⟨hf,hj,rfl⟩⟩

theorem withheld_status (e : Evidence) (a : Alternatives) (i : Impact)
    (he : clearFor e) (hi : i ≠ .none) :
    dispose e .documents .named i a false ≠ dispose e .documents .signed i a false ∧
    (at94 .file .awarded a).2 = (at94 .file .contracted a).2 := by
  refine ⟨fun h => ?_,rfl⟩
  have wrong := ((transfer_iff e e .file .file .awarded .contracted i i a a
    false false he he hi hi).mp h).1
  cases wrong

-- JM99: a finding is not itself an impact finding. Rejection here
-- is calculated on an individual claim with negative findings.
def rejected : Evidence := { findings := some false }
theorem led (a : Alternatives) (loss : Bool) :
    dispose JMOutcome.clear .result .named .none a loss = .upheld .continueProcess ∧
    dispose rejected .procedure .named .none a loss = .reject ∧
    dispose JMOutcome.clear .result .named .established a loss =
      .upheld (effect .awarded a.replace) := by
  exact ⟨rfl,rfl,actual _ .result .awarded _ _ _ ⟨rfl,rfl,rfl⟩ (by decide)⟩

-- Conditional projection for JM99 vs GZ27. Their eligible lists are
-- independent. The mere fact of both decisions using a conditional is
-- not enough to conclude that their actual follow-ups agree.
theorem two_results (a b : Alternatives) :
    (at94 .result .awarded a).1 ≠ (at94 .process .contracted b).1 ∧
    ((at94 .result .awarded a).2 = (at94 .process .contracted b).2 ↔
      a.replace = b.replace) := by
  simp only [at94,first94,optionOf,flexible,Bool.true_and]
  cases a.replace <;> cases b.replace <;> decide

-- HB96: if only the award announcement, an established finding and the
-- conditional rule are known, retaining two alternatives is consistent
-- with either stage. This is a counterfactual control, not a reconstruction.
theorem unknown_contract (a : Alternatives) :
    (at94 .result .awarded a).2 = (at94 .result .contracted a).2 ∧
    (at94 .result .awarded a).1 ≠ (at94 .result .contracted a).1 := by
  exact ⟨rfl, by intro h; cases h⟩

-- FJ17: a rejected matter and a separate project measure can coexist.
-- 'reject' and 'upheld' cannot be packed into one upstream matter.
theorem two_tracks (d : Disposal) (o : Outcome) :
    ¬ (d = .reject ∧ d = .upheld o) := by
  rintro ⟨rfl,h⟩
  cases h

theorem fj_signed :
    at19 .contracted = (.rescind,.restart) ∧
      at19 .contracted = at94 .file .contracted can ∧
      at19 .contracted ≠ at94 .result .contracted can := by
  decide

-- The two records address the same described project. 'reviewViolation'
-- means the authority identified a violation at the eligibility examination.
-- It is intentionally not an invented dispositive "claim 2 upheld" label.
inductive Finding where
  | lackOfFacts | reviewViolation
  deriving DecidableEq, Repr
inductive Credit where
  | restartForMissingTerms | correctMissingTerms
  deriving DecidableEq, Repr
structure Snapshot where
  claim1 : Finding
  claim2 : Finding
  claim3 : Finding
  credit : Credit
  restart : Bool
  deriving DecidableEq, Repr
def qp69 : Snapshot :=
  ⟨.lackOfFacts,.lackOfFacts,.lackOfFacts,.restartForMissingTerms,true⟩
def qp136 : Snapshot :=
  ⟨.lackOfFacts,.reviewViolation,.lackOfFacts,.correctMissingTerms,true⟩

theorem qpair :
    qp69.restart = qp136.restart ∧ qp69.claim1 = qp136.claim1 ∧
    qp69.claim2 ≠ qp136.claim2 ∧ qp69.claim3 = qp136.claim3 ∧
    qp69.credit ≠ qp136.credit ∧
    ¬ U2147.Factors Snapshot.restart (fun x => (x.claim2,x.credit)) := by
  refine ⟨rfl,rfl,by decide,rfl,by decide,?_⟩
  intro h
  have bad := h qp69 qp136 rfl
  cases bad

-- A witness about the given status facts is conditional on the record
-- being the one annulled and on the chosen temporal standpoint.
inductive State where
  | historical | operative | annulled | awaitingNewRecord
  deriving DecidableEq
def permitted (z : State) := z = .operative
theorem annulled {A : Type} (x y : A) (redo : Unit → Prop)
    (safe : U2147.Safe (fun _ => permitted .annulled) (fun _ => x) (fun _ => y) redo) :
    redo () := by
  apply (U2147.least _ _ _ _).mp safe ()
  intro h
  cases h.1

-- A redetermination instruction carries no disposition on the merits.
-- Two hypothetical continuations share an identical annulment record.
def prefixOf (z : State × Disposal) := z.1
theorem redetermination :
    ¬ U2147.Factors prefixOf Prod.snd ∧
    ¬ permitted .annulled ∧ ¬ permitted .awaitingNewRecord := by
  refine ⟨?_, by unfold permitted; decide⟩
  intro h
  have bad := h (.awaitingNewRecord,.reject) (.awaitingNewRecord,.upheld .continueProcess) rfl
  cases bad
end S2Case
