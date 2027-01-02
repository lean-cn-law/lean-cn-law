import CnLaw.Kernel.Syntax.Reference.CompetitionConditions
import CnLaw.Kernel.Syntax.Reference.CompetitionSearch
import CnLaw.Kernel.Temporal.Clock

/-! Synthetic legal proof fixtures only. These are not assertions that
hypothetical combinations occur under any actual national law. -/
namespace AutomaticCompetitionFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.NodeCompetition CnLaw.Organization CnLaw.LegalModel
open TemporalValidity

-- The general arbitrary-list theorem applies to actual condition grouping,
-- without synthesizing an observation or choosing an interpretation.
example (premise a b : FactStatus) :
    KnownOpposite (premise.and (ConditionGrouping.all.evaluate a [b]))
      (premise.and (ConditionGrouping.any.evaluate a [b])) ↔
      premise = .established ∧
      (a = .negated ∧ b = .established ∨ a = .established ∧ b = .negated) := by
  rw [guarded_group_all_any_opposite_iff]
  cases premise <;> cases a <;> cases b <;> decide

example : ¬ KnownOpposite (ConditionGrouping.all.evaluate .negated [.undetermined])
    (ConditionGrouping.any.evaluate .negated [.undetermined]) := by unfold KnownOpposite; decide

private structure Case where
  p : FactStatus
  q : FactStatus
  admitted : Bool

private def broad : CompiledCondition Case := ⟨Case.p, [`p]⟩
private def limitation : CompiledCondition Case := ⟨Case.q, [`q]⟩
private def narrow := broad.sameCase FactStatus.and limitation
private def firstWindow : RecordedWindow := .fromDay ⟨.corpus "synthetic", 1, some (10,.superseded)⟩
private def overlapping : RecordedWindow := .fromDay ⟨.corpus "synthetic", 3, some (12,.superseded)⟩
private def disjoint : RecordedWindow := .fromDay ⟨.corpus "synthetic", 10, none⟩

-- The restriction models an independently established admissibility law:
-- P established forbids Q negated. Merely having two independent symbols
-- does not authorize us to enumerate a forbidden case as a witness.
private def applies (window : RecordedWindow) (restrict : Bool) (facts : Case) (day : Day) : Prop :=
  facts.admitted = true ∧ window.inForceAt dateClock day ∧
  (restrict = true → (facts.p ≠ .established ∨ facts.q ≠ .negated))

private def roster (window : RecordedWindow) (restrict : Bool) : Array (Candidate Case Day Bool) :=
  #[Candidate.ofStatus `broad (applies firstWindow restrict) (fun facts _ => broad.evaluate facts),
    Candidate.ofStatus `narrow (applies window restrict) (fun facts _ => narrow.evaluate facts)]
private def left (w : RecordedWindow) (r : Bool) : Fin (roster w r).size := ⟨0,by change 0 < 2; decide⟩
private def right (w : RecordedWindow) (r : Bool) : Fin (roster w r).size := ⟨1,by change 1 < 2; decide⟩
private theorem distinct (w : RecordedWindow) (r : Bool) : left w r ≠ right w r := by
  intro eq
  have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
  cases impossible

private def decidePair (w : RecordedWindow) (r : Bool) (f : Case) (t : Day) (b : Bool) :
    Decidable (OppositeAt (candidates := roster w r) (left w r) (right w r) f t b) := by
  change Decidable (applies firstWindow r f t ∧ applies w r f t ∧
    f.p = FactStatus.ofBool b ∧ f.p.and f.q = FactStatus.ofBool (!b))
  unfold applies RecordedWindow.inForceAt
  infer_instance

private def certificates (w : RecordedWindow) (r : Bool) (samples : List (Case × Day)) :
    Array (Certificate (roster w r)) :=
  match findCertificate? (candidates := roster w r) (left w r) (right w r)
      (distinct w r) samples (fun f t _ before => decidePair w r f t before) with
  | none => #[]
  | some proof => #[proof]

private def pTrueQFalse : Case := ⟨.established,.negated,true⟩
private def pTrueQUnknown : Case := ⟨.established,.undetermined,true⟩
private def pFalseQUnknown : Case := ⟨.negated,.undetermined,true⟩
private def pTrueQTrue : Case := ⟨.established,.established,true⟩
private def notAdmitted : Case := ⟨.established,.negated,false⟩
private def missing (w : RecordedWindow) (r : Bool) (samples : List (Case × Day)) :=
  missingPairs (coverage (roster w r) (certificates w r samples))

-- Same real typed case and overlapping time only; half-open stop excluded.
#guard (missing overlapping false [(pTrueQFalse,3)]).isEmpty
#guard (missing overlapping false [(pTrueQFalse,9)]).isEmpty
#guard missing overlapping false [(pTrueQFalse,1),(pTrueQFalse,10)] == #[(`broad,`narrow)]
#guard missing disjoint false [(pTrueQFalse,1),(pTrueQFalse,10)] == #[(`broad,`narrow)]
-- Unknown and false are not interchangeable. A lawful impossibility or
-- inadmissible factual assignment cannot supply the proof.
#guard missing overlapping false [(pTrueQUnknown,3),(pFalseQUnknown,3),(pTrueQTrue,3)] == #[(`broad,`narrow)]
#guard missing overlapping false [(notAdmitted,3)] == #[(`broad,`narrow)]
#guard missing overlapping true [(pTrueQFalse,3),(pTrueQTrue,3)] == #[(`broad,`narrow)]
#guard (missing overlapping false [(pTrueQUnknown,3),(pTrueQFalse,0),(pTrueQFalse,3)]).isEmpty

-- Exercise the actual all-pairs producer, not just the pair-level helper.
-- These decisions are derived from the same two executable candidates.
private def candidateApplies (w : RecordedWindow) (r : Bool)
    (i : Fin (roster w r).size) (facts : Case) (day : Day) :
    Decidable ((roster w r)[i].applies facts day) := by
  have bound : i.val < 2 := i.isLt
  by_cases first : i.val = 0
  · have atLeft : i = left w r := Fin.ext first
    subst i
    change Decidable (applies firstWindow r facts day)
    unfold applies RecordedWindow.inForceAt
    infer_instance
  · have second : i.val = 1 := by omega
    have atRight : i = right w r := Fin.ext second
    subst i
    change Decidable (applies w r facts day)
    unfold applies RecordedWindow.inForceAt
    infer_instance

private def candidateKnown (w : RecordedWindow) (r : Bool)
    (i : Fin (roster w r).size) (facts : Case) (day : Day) (answer : Bool) :
    Decidable ((roster w r)[i].known facts day answer) := by
  have bound : i.val < 2 := i.isLt
  by_cases first : i.val = 0
  · have atLeft : i = left w r := Fin.ext first
    subst i
    change Decidable (facts.p = FactStatus.ofBool answer)
    infer_instance
  · have second : i.val = 1 := by omega
    have atRight : i = right w r := Fin.ext second
    subst i
    change Decidable (facts.p.and facts.q = FactStatus.ofBool answer)
    infer_instance

private def automaticMissing (w : RecordedWindow) (r : Bool) (samples : List (Case × Day)) :=
  let certs := searchCertificates (candidates := roster w r) samples
    (fun i j f t _ b => decideOppositeAt (candidates := roster w r) i j f t b
      (candidateApplies w r) (candidateKnown w r))
  missingPairs (coverage (roster w r) certs)
#guard (automaticMissing overlapping false [(pTrueQFalse,3)]).isEmpty
#guard automaticMissing overlapping true [(pTrueQFalse,3)] == #[(`broad,`narrow)]
#guard automaticMissing disjoint false [(pTrueQFalse,3),(pTrueQFalse,10)] == #[(`broad,`narrow)]


-- The same executable decisions can produce a *partial* row of independently
-- proved answers. No pair or comparison index is authored in a row.
private def provedCase (w : RecordedWindow) (r : Bool) (facts : Case) (day : Day) :
    CertifiedCase (roster w r) :=
  ⟨facts,day,(List.finRange (roster w r).size).filterMap fun i =>
    letI := candidateApplies w r i facts day
    if ha : (roster w r)[i].applies facts day then
      letI := candidateKnown w r i facts day true
      if hk : (roster w r)[i].known facts day true then
        some ⟨i,true,ha,hk⟩
      else
        letI := candidateKnown w r i facts day false
        if hk : (roster w r)[i].known facts day false then
          some ⟨i,false,ha,hk⟩
        else none
    else none⟩

private def proofRows (w : RecordedWindow) (r : Bool) (samples : List (Case × Day)) :=
  searchCertifiedCases (candidates := roster w r)
    (samples.map fun (facts,day) => provedCase w r facts day)

-- Compare the cheap projected check with the actual certified pairs on
-- every positive and negative control, rather than accepting one over the other.
private def proofCoverage (w : RecordedWindow) (r : Bool) (samples : List (Case × Day)) :=
  let cases := samples.map fun (facts,day) => provedCase w r facts day
  ((missingPairs (coverage (roster w r) (proofRows w r samples))).isEmpty,
    projectedCaseCoverage (roster w r).size (cases.map CertifiedCase.indexAnswers))

-- Reuse exact same time, admissibility and three-valued condition test cases.
#guard proofCoverage overlapping false [(pTrueQFalse,3)] == (true,true)
#guard proofCoverage overlapping false [(pTrueQFalse,9)] == (true,true)
#guard proofCoverage overlapping false [(pTrueQFalse,1),(pTrueQFalse,10)] == (false,false)
#guard proofCoverage disjoint false [(pTrueQFalse,1),(pTrueQFalse,10)] == (false,false)
#guard proofCoverage overlapping false [(pTrueQUnknown,3),(pFalseQUnknown,3),(pTrueQTrue,3)] == (false,false)
#guard proofCoverage overlapping false [(notAdmitted,3)] == (false,false)
#guard proofCoverage overlapping true [(pTrueQFalse,3),(pTrueQTrue,3)] == (false,false)
#guard proofCoverage overlapping false [(pTrueQUnknown,3),(pTrueQFalse,0),(pTrueQFalse,3)] == (true,true)
-- Two copies of the same valid case must not produce duplicate certificates.
#guard (coverage (roster overlapping false)
  (proofRows overlapping false [(pTrueQFalse,3),(pTrueQFalse,3)])).certified == #[(0,1)]
-- The small projected check must imply exactly the existing typed coverage.
example : ∀ i j : Fin (roster overlapping false).size, i < j →
    (i.val,j.val) ∈ (coverage (roster overlapping false)
      (proofRows overlapping false [(pTrueQFalse,3)])).certified.toList :=
  searchCertifiedCases_complete _ _ rfl (by decide +kernel)

example (f : Case) : KnownOpposite (broad.evaluate f) (narrow.evaluate f) ↔
    f.p = .established ∧ f.q = .negated := compiled_refinement_opposite_iff broad limitation f
example (p q : FactStatus) (h : p = .established → q ≠ .negated) :
    ¬ KnownOpposite p (p.and q) := no_conjunction_opposition_of_implication p q h
example (p q : FactStatus) : KnownOpposite p (p.or q) ↔
    p = .negated ∧ q = .established := or_opposite_iff p q
example (p q : ConditionAssessment) : KnownOpposite p.status (ConditionAssessment.withException p q).status ↔
    p.status = .established ∧ q.status = .established := assessment_exception_opposite_iff p q
example : ¬ KnownOpposite .undetermined (FactStatus.not .undetermined) := by
  unfold KnownOpposite
  decide

private def inDomain (_ : Bool) : FactStatus := .established
private def body (person : Bool) : FactStatus := FactStatus.ofBool person
example : KnownOpposite (ScopeQuantifier.existential.observe [true,false] false inDomain body)
    (ScopeQuantifier.universal.observe [true,false] false inDomain body) :=
  quantified_opposition_of_witnesses [true,false] false inDomain body
    ⟨true,by simp,rfl,rfl⟩ ⟨false,by simp,rfl,rfl⟩
example : ¬ KnownOpposite (ScopeQuantifier.existential.observe [true] false inDomain body)
    (ScopeQuantifier.universal.observe [true] false inDomain body) := by
  unfold KnownOpposite
  decide
open CnLaw.VotingThreshold in
example : ∃ count ≤ 2, 0 < 2 ∧ KnownOpposite (FactStatus.ofBool (atLeastHalf.meets count 2))
    (FactStatus.ofBool (strictHalf.meets count 2)) :=
  ratio_cutpoint_opposition atLeastHalf strictHalf 2 (by decide) (by decide) (by decide) (by decide) (by decide)

example : KnownOpposite
    (FactStatus.ofBool ((NumericComparison.ge : NumericComparison false false).test 3 3))
    (FactStatus.ofBool ((NumericComparison.gt : NumericComparison false false).test 3 3)) :=
  (inclusive_strict_boundary_iff 3 3).mpr rfl

example : ¬ KnownOpposite
    (FactStatus.ofBool ((NumericComparison.ge : NumericComparison false false).test 4 3))
    (FactStatus.ofBool ((NumericComparison.gt : NumericComparison false false).test 4 3)) :=
  fun h => (by decide : (4 : Nat) ≠ 3) ((inclusive_strict_boundary_iff 4 3).mp h)

open CnLaw.VotingThreshold in
example : KnownOpposite (FactStatus.ofBool (atLeastHalf.meets 1 2))
    (FactStatus.ofBool (strictHalf.meets 1 2)) :=
  (ratio_competition_iff atLeastHalf strictHalf 1 2 (by decide) (by decide)).mpr
    (Or.inl ⟨by decide,by decide⟩)

open CnLaw.VotingThreshold in
example : ¬ KnownOpposite (FactStatus.ofBool (atLeastHalf.meets 1 1))
    (FactStatus.ofBool (strictHalf.meets 1 1)) :=
  ratio_same_cutpoint_no_competition atLeastHalf strictHalf 1 1
    (by decide) (by decide) (by decide)

#print axioms inclusive_strict_boundary_iff
#print axioms ratio_competition_iff
#print axioms ratio_same_cutpoint_no_competition

#print axioms findCertificate?_isSome
#print axioms compiled_refinement_opposite_iff
#print axioms ratio_cutpoint_opposition
end AutomaticCompetitionFixture
