import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Reference.CompetitionConditions
import CnLaw.Kernel.Syntax.Reference.Competition.Selected

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects CnLaw.TemporalValidity CnLaw.LegalModel
open CnLaw.Syntax.NodeCompetition
variable {E T Time : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- The two readings receive the same case, observation instant, original
fact record and exact checked observation demands. This is a hypothetical
comparison query, not an adopted interpretation or a judgment of a real case. -/
structure PreparedGroupingCase (group : PreparedGroupingReadings s) (T : Type) where
  private mk ::
  event : DatedOccurrenceKey T
  person : ObjectId
  observations : Observations (DatedOccurrenceKey T)
  demands : List (Lean.Name × FactKey (DatedOccurrenceKey T))
  statuses : List (Lean.Name × FactStatus)

/-- Same existing evidence and source certificate readers for every
alternative. A changed input, owner, event or role cannot be hidden by
an identical candidate name. Structural errors remain errors. -/
def PreparedGroupingReadings.prepareCase [DecidableEq E] [DecidableEq T]
    (group : PreparedGroupingReadings s) (event : DatedOccurrenceKey T) (person : ObjectId)
    (facts : Observations (DatedOccurrenceKey T)) :
    Except Failure (PreparedGroupingCase group T) := do
  let some (_,first) := group.plans.head? | throw .missingEvidence
  let some root := Cursor.at? s group.governingScope | throw .invalidTree
  let demands ← first.conditionDemands root event person
  let statuses ← group.plans.mapM fun (name,plan) => do
    -- The same key roster is bound to each plan's independently checked
    -- source addresses; never rebuild or reinterpret the facts per reading.
    let source ← plan.certify (plan.inputs.map (·.owner))
    let bound ← source.bind demands.demands
    return (name,bound.evaluate facts)
  unless statuses.map (·.1) == group.roster.keys do throw .wrongSource
  return ⟨event,person,facts,demands.demands,statuses⟩

/-- The same registered source and exact observation boundary apply to both
hypotheses. Their unverified status is not changed by an opposition proof. -/
def PreparedGroupingCase.applicable [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : BoundaryClock Time]
    [DecidableEq T] {group : PreparedGroupingReadings s}
    (facts : PreparedGroupingCase group T) (windows : Edition.WindowIndex E Time)
    (observationClock : EditionClock T) (instant : T) : Bool :=
  facts.event.instant == instant &&
    group.roster.window.statusAt? observationClock instant == some .inForce &&
    (match observationClock.boundaryAt? clock.basis instant with
    | none => false
    | some point => point.legalDay == observationClock.legalDay instant &&
        decide (windows.selectionAtObservation point = .unique s.edition s.ref)) &&
    (db.exactSource (.unique s.edition s.ref) s.record.site.source).isOk

/-- Canonical candidates are generated only from the actual prepared
declaration and its source-bound scope. Unknown status cannot prove either
known Boolean answer. -/
def PreparedGroupingReadings.candidates [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) : Array (Candidate (PreparedGroupingCase group T) T Bool) :=
  statusRosterCandidates group.roster.keys (fun facts instant => facts.applicable windows clock instant)
    (fun facts key => (facts.statuses.lookup key).getD .undetermined)

theorem PreparedGroupingReadings.candidates_keys [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) :
    ((group.candidates windows clock).map (·.key)).toList = group.roster.keys :=
  statusRosterCandidates_keys _ _ _

/-- The existing generic certificate interface is reused directly; these
indices and judgments are constrained by the exact canonical candidate
array, not by user-supplied functions. -/
abbrev GroupingCertificate [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) :=
  Certificate (group.candidates windows clock)

section AutomaticCertificates
variable [DecidableEq E] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
  [BoundaryClock Time] [DecidableEq T]
  (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
  (clock : EditionClock T)

/-- The actual computed, source-bound statuses produce Lean proofs for
known answers only. No supplied candidate function, equality claim,
numbered pair, or manually authored proof enters this path. -/
def PreparedGroupingReadings.certifyCase (facts : PreparedGroupingCase group T)
    (instant : T) : CertifiedCase (group.candidates windows clock) := by
  unfold PreparedGroupingReadings.candidates
  exact certifyStatusRosterCase (F := PreparedGroupingCase group T) (T := T) group.roster.keys
    (fun row t => row.applicable windows clock t)
    (fun row key => (row.statuses.lookup key).getD .undetermined) facts instant

/-- Actual same-case, same-instant proofs and the existing all-pairs
certificate search. The admissible case domain comes from independent
evidence; lack of an opposition sample never proves global agreement. -/
def PreparedGroupingReadings.certificates
    (samples : List (PreparedGroupingCase group T × T)) :
    Array (GroupingCertificate group windows clock) :=
  searchCertifiedCases (samples.map fun sample => group.certifyCase windows clock sample.1 sample.2)

/-- Coverage is a proved property of this exact canonical roster, using the
existing generic completeness theorem. No per-law proof function. -/
theorem PreparedGroupingReadings.certificates_complete
    (samples : List (PreparedGroupingCase group T × T))
    (checked : projectedCaseCoverage group.roster.keys.length
      ((samples.map fun sample => group.certifyCase windows clock sample.1 sample.2).map
        CertifiedCase.indexAnswers) = true) :
    ∀ i j : Fin (group.candidates windows clock).size, i < j →
      (i.val,j.val) ∈ (coverage (group.candidates windows clock)
        (group.certificates windows clock samples)).certified.toList := by
  have size : (group.candidates windows clock).size = group.roster.keys.length := by
    simpa using congrArg List.length (group.candidates_keys windows clock)
  exact searchCertifiedCases_complete _ _ size checked

/-- Enumerate a bounded complete finite three-valued domain of the actual
observation keys. The caller's independent admissibility test controls
which hypothetical combinations are permitted. The budget rejects the
entire enumeration if incomplete, rather than dropping negative controls. -/
private def groupingAssignments :
    List (Lean.Name × FactKey (DatedOccurrenceKey T)) → List (Observations (DatedOccurrenceKey T))
  | [] => [[]]
  | (_,key) :: rest => [FactStatus.established,.negated,.undetermined].flatMap fun status =>
      (groupingAssignments rest).map fun others => (key,status) :: others

/-- Genuine finite proof search supplied with independently admissible
hypothetical observations. The keys are generated from the source reader,
not from an author-provided premise list. No asserted real case facts. -/
def PreparedGroupingReadings.hypotheticalCases (event : DatedOccurrenceKey T)
    (person : ObjectId) (maximumCases : Nat)
    (admitted : Observations (DatedOccurrenceKey T) → Bool) :
    Except Failure (List (PreparedGroupingCase group T × T)) := do
  let baseline ← group.prepareCase event person []
  unless 3 ^ baseline.demands.length ≤ maximumCases do throw .missingEvidence
  ((groupingAssignments baseline.demands).filter admitted).mapM fun observations => do
    return (← group.prepareCase event person observations,event.instant)

end AutomaticCertificates

end CnLaw.Syntax.Static
