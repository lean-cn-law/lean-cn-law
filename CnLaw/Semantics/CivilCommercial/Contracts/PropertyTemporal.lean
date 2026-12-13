import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyTemporal

SPC Interpretation on Property Service Disputes, Article 5.

Sources:
* Original interpretation: 法释〔2009〕8号, former Article 13.
  https://www.court.gov.cn/fabu/xiangqing/67.html
* Amendment: 法释〔2020〕17号, adopted 2020-12-23,
  effective 2021-01-01.
  https://www.court.gov.cn/zixun/xiangqing/282621.html
* Civil Code, Article 1260.
  https://www.court.gov.cn/zixun/xiangqing/233181.html
* Civil Code temporal-effect interpretation, Articles 1–5.
  https://www.court.gov.cn/zixun/xiangqing/282051.html

Corpus: corpus/property_service_interp.md

Article 5 retains the original commencement date, 2009-10-01.
The amended version takes effect on 2021-01-01.

This module determines only the Article 5 exclusion.
Absence of that exclusion does not establish applicability.

Dates are validated, order-preserving YYYYMMDD keys supplied
by the caller. Calendar validation, legal finality, disputed
procedural facts and selection of the governing substantive
law remain external determinations.
-/

namespace CnLaw.Semantics.PropertyTemporal

/-- Original commencement retained by Article 5. -/
def originalEffective : Nat := 20091001

/-- Commencement of the 2020 amendment and Civil Code. -/
def revisedEffective : Nat := 20210101

/-- Missing evidence is distinct from established absence. -/
inductive DayEvidence where
  | missing
  | absent
  | known (day : Nat)
  deriving DecidableEq, Repr

/-- A negative screen is not a positive applicability ruling. -/
inductive Screen where
  | excluded
  | notTriggered
  | needsReview
  deriving DecidableEq, Repr

/-- Calendar period only; not a choice-of-law determination. -/
inductive TextPeriod where
  | beforeOriginal
  | originalPeriod
  | revisedPeriod
  | needsReview
  deriving DecidableEq, Repr

def textPeriodAt (day : Option Nat) : TextPeriod :=
  match day with
  | none => .needsReview
  | some d =>
    if revisedEffective ≤ d then
      .revisedPeriod
    else if originalEffective ≤ d then
      .originalPeriod
    else
      .beforeOriginal

/-- Constitutive facts for one retrial route.

The event must be either the party's application for retrial
or the decision to retry under adjudication supervision.

The commencement day is included in the effective period.
Chronological consistency is checked at calendar-day precision.
-/
def qualifies (cutoff : Nat) :
    DayEvidence → DayEvidence → Prop
  | .known f, .known e =>
    f ≤ e ∧ f < cutoff ∧ cutoff ≤ e
  | _, _ => False

/-- Executable exclusion screen for one procedural route.

The cutoff parameter supports explicit comparison of the
2009 threshold with a hypothetical amendment-date reset.

Only originalEffective is used by the primary Article 5
entry point below.
-/
def routeAt (cutoff : Nat) :
    DayEvidence → DayEvidence → Screen
  | .missing, _ => .needsReview
  | _, .missing => .needsReview
  | _, .absent => .notTriggered
  | .absent, .known _ => .needsReview
  | .known f, .known e =>
    if f ≤ e then
      if f < cutoff ∧ cutoff ≤ e then
        .excluded
      else
        .notTriggered
    else
      .needsReview

/-- Either established qualifying route is sufficient.

A missing second route does not erase an independently
established exclusion on the first route.

Without a positive exclusion witness, unresolved evidence
prevents a definitive negative aggregate result.
-/
def merge : Screen → Screen → Screen
  | .excluded, _ => .excluded
  | _, .excluded => .excluded
  | .needsReview, _ => .needsReview
  | _, .needsReview => .needsReview
  | .notTriggered, .notTriggered => .notTriggered

/-- Article 5: application and supervision are separate routes. -/
def art5
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeAt originalEffective finality application)
    (routeAt originalEffective finality supervision)

/-- Non-normative comparison: replacing the retained 2009
threshold with the amendment's 2021 effective date.

This is a diagnostic alternative, not the adopted rule.
-/
def amendmentResetDiagnostic
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeAt revisedEffective finality application)
    (routeAt revisedEffective finality supervision)

/-- Alternative literal reading of "after commencement":
exclude the commencement day itself from qualifying events.

This alternative is retained only for legal review.
The primary model treats the commencement day as effective.
-/
def routeStrictAfter
    (cutoff : Nat)
    (finality event : DayEvidence) : Screen :=
  if event = .known cutoff ∧
      routeAt cutoff finality event = .excluded then
    .notTriggered
  else
    routeAt cutoff finality event

def strictAfterDiagnostic
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeStrictAfter originalEffective finality application)
    (routeStrictAfter originalEffective finality supervision)

/-- Evidence adapter for the existing Civil Code temporal
effect models.

This is ONLY the finality-date premise of their retrial rules.
The retrial posture must be independently established before
the premise is supplied to those rules.
-/
def preCodeFinalFlag : DayEvidence → Option Bool
  | .missing => none
  | .absent => some false
  | .known d => some (decide (d < revisedEffective))

/-- Downstream legal-basis screening.

The external assessment must address the applicable text
version, governing substantive law and relevant temporal
rules. It is not inferred from the Article 5 screen.
-/
inductive MeritsGate where
  | blockedByArt5
  | legalBasisUnavailable
  | needsReview
  | reviewMerits
  deriving DecidableEq, Repr

def meritsGate
    (screen : Screen)
    (legalBasisAvailable : Option Bool) : MeritsGate :=
  match screen, legalBasisAvailable with
  | .excluded, _ => .blockedByArt5
  | .needsReview, _ => .needsReview
  | .notTriggered, none => .needsReview
  | .notTriggered, some false => .legalBasisUnavailable
  | .notTriggered, some true => .reviewMerits

/-! ## Universal proofs -/

/-- The two statutory dates are strictly distinct. -/
theorem effective_dates_distinct :
    originalEffective < revisedEffective := by
  decide

/-- Selection of the revised calendar period uses 2021. -/
theorem revised_period_iff (d : Nat) :
    textPeriodAt (some d) = .revisedPeriod ↔
      revisedEffective ≤ d := by
  by_cases h : revisedEffective ≤ d
  · simp [textPeriodAt, h]
  · by_cases k : originalEffective ≤ d
    · simp [textPeriodAt, h, k]
    · simp [textPeriodAt, h, k]

/-- Soundness and completeness of the one-route screen
relative to the explicitly defined qualifying facts. -/
theorem route_excluded_iff
    (cutoff : Nat)
    (finality event : DayEvidence) :
    routeAt cutoff finality event = .excluded ↔
      qualifies cutoff finality event := by
  cases finality with
  | missing =>
    cases event <;> simp [routeAt, qualifies]
  | absent =>
    cases event <;> simp [routeAt, qualifies]
  | known f =>
    cases event with
    | missing =>
      simp [routeAt, qualifies]
    | absent =>
      simp [routeAt, qualifies]
    | known e =>
      by_cases h : f ≤ e <;>
      by_cases k : f < cutoff ∧ cutoff ≤ e <;>
      simp [routeAt, qualifies, h, k]

theorem merge_excluded_iff (a b : Screen) :
    merge a b = .excluded ↔
      a = .excluded ∨ b = .excluded := by
  cases a <;> cases b <;> decide

theorem merge_not_triggered_iff (a b : Screen) :
    merge a b = .notTriggered ↔
      a = .notTriggered ∧ b = .notTriggered := by
  cases a <;> cases b <;> decide

/-- Representative theorem for Article 5.

Either procedural route may supply the exclusion witness.
The original commencement date governs both routes.
-/
theorem art5_excluded_iff
    (finality application supervision : DayEvidence) :
    art5 finality application supervision = .excluded ↔
      qualifies originalEffective finality application ∨
      qualifies originalEffective finality supervision := by
  simp only [art5, merge_excluded_iff, route_excluded_iff]

/-- S1: with known, chronologically consistent retrial
evidence, finality on or after commencement does not
trigger this route's exclusion. -/
theorem final_on_or_after_not_triggered
    (f e : Nat)
    (hf : originalEffective ≤ f)
    (he : f ≤ e) :
    routeAt originalEffective (.known f) (.known e) =
      .notTriggered := by
  have hn : ¬ f < originalEffective :=
    Nat.not_lt.mpr hf
  simp [routeAt, he, hn]

/-- S2: an application alone can establish exclusion,
regardless of the evidence for the supervision route. -/
theorem application_sufficient
    (f e : Nat)
    (supervision : DayEvidence)
    (horder : f ≤ e)
    (hbefore : f < originalEffective)
    (hafter : originalEffective ≤ e) :
    art5 (.known f) (.known e) supervision =
      .excluded := by
  apply
    (art5_excluded_iff
      (.known f) (.known e) supervision).mpr
  exact Or.inl ⟨horder, hbefore, hafter⟩

/-- S2: a supervision decision alone can establish exclusion,
regardless of the evidence for the application route. -/
theorem supervision_sufficient
    (f e : Nat)
    (application : DayEvidence)
    (horder : f ≤ e)
    (hbefore : f < originalEffective)
    (hafter : originalEffective ≤ e) :
    art5 (.known f) application (.known e) =
      .excluded := by
  apply
    (art5_excluded_iff
      (.known f) application (.known e)).mpr
  exact Or.inr ⟨horder, hbefore, hafter⟩

/-- A known procedural event before commencement does not
satisfy that route's exclusion conditions. -/
theorem event_before_not_triggered
    (f e : Nat)
    (horder : f ≤ e)
    (he : e < originalEffective) :
    routeAt originalEffective (.known f) (.known e) =
      .notTriggered := by
  have hn : ¬ originalEffective ≤ e :=
    Nat.not_le.mpr he
  simp [routeAt, horder, hn]

/-- An event preceding the established finality date
requires factual review rather than legal classification. -/
theorem invalid_chronology_needs_review
    (cutoff f e : Nat)
    (h : e < f) :
    routeAt cutoff (.known f) (.known e) =
      .needsReview := by
  have hn : ¬ f ≤ e := Nat.not_le.mpr h
  simp [routeAt, hn]

/-- Missing finality evidence cannot be treated as
established post-commencement finality. -/
theorem missing_finality_needs_review
    (application supervision : DayEvidence) :
    art5 .missing application supervision =
      .needsReview := by
  cases application <;> cases supervision <;> rfl

/-- Missing application evidence is not proof of absence. -/
theorem missing_application_needs_review (f : Nat) :
    art5 (.known f) .missing .absent =
      .needsReview := by
  rfl

/-- Missing supervision evidence is not proof of absence. -/
theorem missing_supervision_needs_review (f : Nat) :
    art5 (.known f) .absent .missing =
      .needsReview := by
  rfl

/-- Established absence of both procedures means Article 5
does not trigger, not that the interpretation applies. -/
theorem no_retrial_not_triggered (f : Nat) :
    art5 (.known f) .absent .absent =
      .notTriggered := by
  rfl

/-- Missing observation date prevents version classification. -/
theorem missing_version_date_needs_review :
    textPeriodAt none = .needsReview := by
  rfl

/-- Exact disagreement between inclusive commencement
and the diagnostic strict-after reading. -/
theorem strict_after_disagreement_iff
    (cutoff : Nat)
    (finality event : DayEvidence) :
    routeStrictAfter cutoff finality event ≠
        routeAt cutoff finality event ↔
      event = .known cutoff ∧
        routeAt cutoff finality event = .excluded := by
  unfold routeStrictAfter
  split
  · next h =>
      exact ⟨fun _ => h, fun _ => by rw [h.2]; decide⟩
  · next h =>
      exact ⟨fun hne => (hne rfl).elim, fun hc => (h hc).elim⟩

/-- The main-law temporal premise uses the separate 2021
threshold, not Article 5's 2009 threshold. -/
theorem pre_code_final_flag_iff (d : Nat) :
    preCodeFinalFlag (.known d) = some true ↔
      d < revisedEffective := by
  simp [preCodeFinalFlag]

/-- No substantive review is authorized solely by the
absence of the Article 5 exclusion. -/
theorem merits_gate_iff
    (s : Screen)
    (basis : Option Bool) :
    meritsGate s basis = .reviewMerits ↔
      s = .notTriggered ∧ basis = some true := by
  cases s <;> cases basis with
  | none => decide
  | some b => cases b <;> decide

/-- Article 5 exclusion is not overridden by a positive
external main-law assessment. -/
theorem exclusion_blocks_merits (basis : Option Bool) :
    meritsGate .excluded basis = .blockedByArt5 := by
  cases basis <;> rfl

/-! ## Executable scenario checks -/

/-- S1: change only the finality date. -/
theorem s1_finality_boundary :
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    art5 (.known 20091001) (.known 20091002) .absent =
      .notTriggered := by
  decide

/-- S2: change only the party's application date. -/
theorem s2_application_boundary :
    art5 (.known 20090929) (.known 20090930) .absent =
      .notTriggered ∧
    art5 (.known 20090929) (.known 20091001) .absent =
      .excluded ∧
    art5 (.known 20090929) (.known 20091002) .absent =
      .excluded := by
  decide

/-- S2: change only the supervision decision date. -/
theorem s2_supervision_boundary :
    art5 (.known 20090929) .absent (.known 20090930) =
      .notTriggered ∧
    art5 (.known 20090929) .absent (.known 20091001) =
      .excluded ∧
    art5 (.known 20090929) .absent (.known 20091002) =
      .excluded := by
  decide

/-- Either route suffices; an unknown second route does not
defeat an established positive witness. -/
theorem s2_independent_routes :
    art5 (.known 20090930) (.known 20091002) .missing =
      .excluded ∧
    art5 (.known 20090930) .missing (.known 20091002) =
      .excluded ∧
    art5 (.known 20090930) (.known 20091002)
      (.known 20091003) = .excluded := by
  decide

/-- Missing evidence, established absence and contradictory
chronology are intentionally distinguished. -/
theorem evidence_examples :
    art5 .missing (.known 20091002) .absent =
      .needsReview ∧
    art5 (.known 20090930) .missing .absent =
      .needsReview ∧
    art5 (.known 20090930) .absent .missing =
      .needsReview ∧
    art5 (.known 20090930) .absent .absent =
      .notTriggered ∧
    art5 .absent (.known 20091002) .absent =
      .needsReview ∧
    art5 (.known 20091002) (.known 20091001) .absent =
      .needsReview := by
  decide

/-- Distinguish original commencement and amendment date. -/
theorem version_boundaries :
    textPeriodAt (some 20090930) = .beforeOriginal ∧
    textPeriodAt (some 20091001) = .originalPeriod ∧
    textPeriodAt (some 20201231) = .originalPeriod ∧
    textPeriodAt (some 20210101) = .revisedPeriod ∧
    textPeriodAt none = .needsReview := by
  decide

/-- Counterexamples to resetting the Article 5 cutoff
to the amendment's effective date. -/
theorem amendment_reset_counterexamples :
    art5 (.known 20201231) (.known 20210102) .absent =
      .notTriggered ∧
    amendmentResetDiagnostic
      (.known 20201231) (.known 20210102) .absent =
      .excluded ∧
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    amendmentResetDiagnostic
      (.known 20090930) (.known 20091002) .absent =
      .notTriggered := by
  decide

/-- Compare the two readings of "after commencement"
without silently deciding the linguistic issue. -/
theorem strict_after_counterexamples :
    art5 (.known 20090930) (.known 20091001) .absent =
      .excluded ∧
    strictAfterDiagnostic
      (.known 20090930) (.known 20091001) .absent =
      .notTriggered ∧
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    strictAfterDiagnostic
      (.known 20090930) (.known 20091002) .absent =
      .excluded := by
  decide

/-- A 2020 final judgment followed by a 2021 retrial
does not trigger the property-specific 2009 exclusion,
but supplies the pre-2021 finality premise for the
separate Civil Code temporal-effect exclusion.
-/
theorem cross_law_examples :
    art5 (.known 20201231) (.known 20210102) .absent =
      .notTriggered ∧
    preCodeFinalFlag (.known 20201231) = some true ∧
    preCodeFinalFlag (.known 20210101) = some false ∧
    preCodeFinalFlag .missing = none ∧
    meritsGate
      (art5 (.known 20201231) (.known 20210102) .absent)
      none = .needsReview ∧
    meritsGate
      (art5 (.known 20201231) (.known 20210102) .absent)
      (some false) = .legalBasisUnavailable := by
  decide

/-- Identical Article 5 results may have different
downstream legal-basis assessments. -/
theorem no_reverse_inference_examples :
    meritsGate .notTriggered none = .needsReview ∧
    meritsGate .notTriggered (some false) =
      .legalBasisUnavailable ∧
    meritsGate .notTriggered (some true) =
      .reviewMerits ∧
    meritsGate .excluded (some true) =
      .blockedByArt5 ∧
    meritsGate .needsReview (some true) =
      .needsReview := by
  decide

open CnLaw.Interpretation

/-- All three screens receive the same dates and evidence states. -/
structure RetrialRecord where
  finality : DayEvidence
  application : DayEvidence
  supervision : DayEvidence
  deriving Repr

/-- Restrict comparison to known finality, without imposing either
cutoff or requiring a particular retrial route. The screens themselves
still handle absent and missing finality. -/
def comparisonDomain (r : RetrialRecord) : Prop :=
  ∃ d, r.finality = .known d

/-- Compare only affirmative exclusion. A failure to establish
exclusion never supplies a positive basis for applying the text. -/
private def comparisonCandidate (key title : String) (method : Method)
    (status : CandidateStatus)
    (screen : DayEvidence → DayEvidence → DayEvidence → Screen) :
    Candidate RetrialRecord where
  id := key
  provisionId := "property_service_interp:5"
  methods := [method]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := title
    scopeNote := "Article 5 and former Article 13. Analytical comparison only."
  }
  status := status
  applies := comparisonDomain
  holds := fun r => screen r.finality r.application r.supervision = .excluded

def inclusiveCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-inclusive"
    "Art. 5 para. 2 read with commencement under para. 1"
    .systematic .unverified art5

def strictAfterCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-strict-after"
    "Art. 5 para. 2 read as strictly after the commencement day"
    .literal .unverified strictAfterDiagnostic

def resetCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-reset"
    "Counterfactual substitution of the amendment date for original commencement"
    (.custom "cutoff substitution") .counterfactual amendmentResetDiagnostic

theorem commencement_day_disagreement :
    DisagreeOn comparisonDomain inclusiveCandidate.holds strictAfterCandidate.holds := by
  refine ⟨⟨.known 20090930, .known 20091001, .absent⟩, ⟨_, rfl⟩,
    Or.inl ⟨strict_after_counterexamples.1, ?_⟩⟩
  change ¬ strictAfterDiagnostic (.known 20090930) (.known 20091001) .absent =
    .excluded
  rw [strict_after_counterexamples.2.1]
  decide

theorem amendment_reset_disagreement :
    DisagreeOn comparisonDomain inclusiveCandidate.holds resetCandidate.holds := by
  refine ⟨⟨.known 20201231, .known 20210102, .absent⟩, ⟨_, rfl⟩,
    Or.inr ⟨amendment_reset_counterexamples.2.1, ?_⟩⟩
  change ¬ art5 (.known 20201231) (.known 20210102) .absent = .excluded
  rw [amendment_reset_counterexamples.1]
  decide

theorem comparison_candidates_not_current :
    inclusiveCandidate.isCurrent = false ∧
    strictAfterCandidate.isCurrent = false ∧
    resetCandidate.isCurrent = false := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.PropertyTemporal
