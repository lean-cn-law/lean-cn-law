## Property Service Interpretation: Temporal Effect and Retrial Exclusion

### 1. Legal sources and versions

- Law ID: `property_service_interp`.
- Title: SPC Interpretation on the Application of Law
  in Property Service Disputes.
- Coverage: Article 5, paragraphs 1 and 2.
- Original interpretation: Fa Shi [2009] No. 8,
  adopted on 2009-04-20, effective on 2009-10-01,
  formerly Article 13.
- Amendment: Fa Shi [2020] No. 17,
  adopted on 2020-12-23, promulgated on 2020-12-29,
  effective on 2021-01-01.
- Fixed corpus: `corpus/property_service_interp.md`.
- Lean module:
  `CnLaw.Semantics.CivilCommercial.Contracts.PropertyTemporal`
- Theorem namespace: `CnLaw.Semantics.PropertyTemporal`.

Official sources:

1. Original interpretation:
   https://www.court.gov.cn/fabu/xiangqing/67.html
2. Amendment decision:
   https://www.court.gov.cn/zixun/xiangqing/282621.html
3. Civil Code of the People's Republic of China:
   https://www.court.gov.cn/zixun/xiangqing/233181.html
4. SPC Provisions on the Temporal Effect of the Civil Code,
   Fa Shi [2020] No. 15:
   https://www.court.gov.cn/zixun/xiangqing/282051.html

The corpus records 2021-01-01 as
the effective date of the amended version.

Former Article 13 became Article 5 through renumbering.
It retained the original commencement date, 2009-10-01.

The amended version's effective date does not replace
the exclusion threshold specified by Article 5.

### 2. Provision-to-model mapping

| Provision | Normative summary | Lean definitions | Representative theorem |
|---|---|---|---|
| Article 5(1) | Original commencement on 2009-10-01 | `originalEffective` | `effective_dates_distinct` |
| Article 5(2) | Exclusion for pre-commencement final judgments followed by specified retrial procedures | `qualifies`, `routeAt`, `art5` | `art5_excluded_iff` |
| Amendment commencement clause | Amended text effective on 2021-01-01 | `revisedEffective`, `textPeriodAt` | `revised_period_iff` |
| Main-law temporal coordination | Absence of the property-specific exclusion does not establish an applicable substantive legal basis or text version | `preCodeFinalFlag`, `meritsGate` | `merits_gate_iff` |

These are normative summaries rather than verbatim quotations.
The official Chinese texts and fixed corpus control.

### 3. S1: Finality-date boundary

#### Neutral question

If a judgment became final on either 2009-09-30
or 2009-10-01, and the party applied for retrial on
2009-10-02, would Article 5(2) trigger its exclusion?

#### Scenarios

| Finality | Application for retrial | Supervisory retrial decision | Result |
|---|---|---|---|
| 2009-09-30 | 2009-10-02 | Established absence | `excluded` |
| 2009-10-01 | 2009-10-02 | Established absence | `notTriggered` |

The counterexample changes only the finality date.

Finality before commencement is represented by a strict
less-than comparison. Finality on the commencement day
does not satisfy that constituent condition.

`notTriggered` means only that this exclusion does not
trigger. It does not establish positive applicability.

#### Theorems

- `CnLaw.Semantics.PropertyTemporal.art5_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.final_on_or_after_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s1_finality_boundary`

#### Other reasonable interpretations

Legal finality may depend on when the judgment actually
acquired legal effect, rather than the date written on
the judgment document.

The model requires an externally verified legal finality
date. It does not infer that date from document preparation,
pronouncement, service or enforcement.

### 4. S2: Two retrial routes and the amended version

#### Neutral question

For a case finally adjudicated before 2009-10-01,
does Article 5 exclude the interpretation when either
a party's application for retrial or a decision to retry
under adjudication supervision occurs before, on,
or after commencement?

#### Party's application for retrial

The finality date is fixed at 2009-09-29.

| Application | Supervisory retrial decision | Result |
|---|---|---|
| 2009-09-30 | Established absence | `notTriggered` |
| 2009-10-01 | Established absence | `excluded` |
| 2009-10-02 | Established absence | `excluded` |

#### Decision to retry under adjudication supervision

The finality date is fixed at 2009-09-29.

| Application | Supervisory retrial decision | Result |
|---|---|---|
| Established absence | 2009-09-30 | `notTriggered` |
| Established absence | 2009-10-01 | `excluded` |
| Established absence | 2009-10-02 | `excluded` |

Each comparison changes only the date of the relevant
procedural event.

The two procedural routes are independently sufficient.
They are not cumulative requirements.

The application date is not the date of a retrial order.
The supervisory retrial decision date is not the date
of a judgment delivered upon retrial.

#### Theorems

- `CnLaw.Semantics.PropertyTemporal.application_sufficient`
- `CnLaw.Semantics.PropertyTemporal.supervision_sufficient`
- `CnLaw.Semantics.PropertyTemporal.event_before_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.s2_application_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_supervision_boundary`
- `CnLaw.Semantics.PropertyTemporal.s2_independent_routes`

### 5. Parallel readings and distinguishing counterexamples

#### 5.1 Whether commencement day is included

The primary model treats the interpretation as effective
from the commencement day itself.

The relevant procedural date must therefore be on or
after 2009-10-01.

The alternative `strictAfterDiagnostic` models a literal
reading requiring the procedural date to be strictly
later than commencement.

Finality is fixed at 2009-09-30.
A supervisory retrial decision is established to be absent.

| Application | Primary model | Strict-after model |
|---|---|---|
| 2009-10-01 | `excluded` | `notTriggered` |
| 2009-10-02 | `excluded` | `excluded` |

This comparison exposes a linguistic boundary.
The two batches of cases in section 8 do not establish a split in practice.

It is not registered as a confirmed legislative defect.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.strict_after_disagreement_iff`
- `CnLaw.Semantics.PropertyTemporal.strict_after_counterexamples`

Legal review queue. In `CnLaw.Kernel.Interpretation`, both
`inclusiveCandidate` and `strictAfterCandidate` are `unverified`.
They compare only affirmative exclusion under Article 5 using
the same `RetrialRecord` with known finality in `comparisonDomain`.
`commencement_day_disagreement` proves `DisagreeOn` using the
first application scenario above. A difference on one route need
not affect the combined result if the other route independently
establishes exclusion.

#### 5.2 Whether amendment commencement resets the threshold

The primary model retains the date expressly specified
by Article 5: 2009-10-01.

`amendmentResetDiagnostic` compares the results produced
by incorrectly resetting the threshold to 2021-01-01.

| Finality | Application | Primary model | Reset-threshold model |
|---|---|---|---|
| 2020-12-31 | 2021-01-02 | `notTriggered` | `excluded` |
| 2009-09-30 | 2009-10-02 | `excluded` | `notTriggered` |

Each row changes only the selected legal threshold,
not the underlying case facts.

The reset-threshold model is not endorsed as an equally
supported legal interpretation. The original provision
and amendment decision support retention of the 2009 date.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.effective_dates_distinct`
- `CnLaw.Semantics.PropertyTemporal.version_boundaries`
- `CnLaw.Semantics.PropertyTemporal.amendment_reset_counterexamples`

`resetCandidate` has status `counterfactual`.
`amendment_reset_disagreement` uses the first row in the same domain
to show how resetting the date changes exclusion.
`comparison_candidates_not_current` proves that none of the three
comparison candidates enters the current rule set.

### 6. Missing evidence and inconsistent chronology

`DayEvidence` distinguishes three states:

- `missing`: evidence is unavailable;
- `absent`: absence has been established;
- `known day`: the date has been verified.

| Scenario | Result |
|---|---|
| Finality-date evidence missing | `needsReview` |
| Application evidence missing, supervision established absent | `needsReview` |
| Supervision evidence missing, application established absent | `needsReview` |
| Both procedures established absent, finality date known | `notTriggered` |
| No final judgment established, but retrial event supplied | `needsReview` |
| Retrial event predates finality | `needsReview` |
| One qualifying route established, other route unknown | `excluded` |
| Version observation date missing | `needsReview` |

The two routes use three-valued aggregation.

An independently established qualifying route is sufficient
for exclusion. Otherwise, unresolved evidence requires review.
A definitive negative aggregate result requires both
routes not to trigger.

Aggregation is confined to the exclusion conditions of
Article 5. It does not adjudicate every procedural fact.

Dates are externally validated, order-preserving YYYYMMDD
integer keys. No date arithmetic or floating-point
calculation is performed.

Disputed ordering within the same calendar day requires
external factual verification.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.route_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_excluded_iff`
- `CnLaw.Semantics.PropertyTemporal.merge_not_triggered_iff`
- `CnLaw.Semantics.PropertyTemporal.missing_finality_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_application_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_supervision_needs_review`
- `CnLaw.Semantics.PropertyTemporal.no_retrial_not_triggered`
- `CnLaw.Semantics.PropertyTemporal.invalid_chronology_needs_review`
- `CnLaw.Semantics.PropertyTemporal.missing_version_date_needs_review`
- `CnLaw.Semantics.PropertyTemporal.evidence_examples`

### 7. Main-law and cross-provision consistency

#### 7.1 Temporal effect of the Civil Code

Article 1260 of the Civil Code and Fa Shi [2020] No. 15
use the commencement date 2021-01-01.

Article 5 of Fa Shi [2020] No. 15 excludes the Civil Code when
a judgment became final before its commencement and a party
applies for retrial or a retrial is ordered under adjudication
supervision. That provision does not expressly require the
procedural event to occur after commencement.

That restriction is distinct from Article 5 of the
property service interpretation.

Example:

- Finality: 2020-12-31.
- Application for retrial: 2021-01-02.
- Property-specific Article 5: `notTriggered`.
- Pre-Civil-Code finality premise: `some true`.

`preCodeFinalFlag` provides only the date-based premise.
It does not reimplement the Civil Code temporal rules.

The existing main-law models remain responsible for
their own temporal-effect decisions:

- `CnLaw.Semantics.CivilCodeTimeEffect.resolveGeneral`
- `CnLaw.Semantics.CivilProcedureAndCompensation.ordinaryTimeBasis`

Unknown retrial facts must not be converted into a
known procedural stage. Unknown finality dates must not
be converted into Boolean false.

#### 7.2 Coordination with Articles 1–4

Article 5 operates as a temporal exclusion layer.

| Article 5 result | Verified legal and version basis | Downstream result |
|---|---|---|
| `excluded` | Any | `blockedByArt5` |
| `needsReview` | Any | `needsReview` |
| `notTriggered` | Missing | `needsReview` |
| `notTriggered` | Unavailable | `legalBasisUnavailable` |
| `notTriggered` | Available | `reviewMerits` |

`reviewMerits` permits further examination of the
substantive constituent conditions only.

It does not establish a right, a valid claim,
or an entitlement to a favorable judgment.

The screen concerns the property service interpretation alone.
It does not exclude other legal bases.

Theorems:

- `CnLaw.Semantics.PropertyTemporal.pre_code_final_flag_iff`
- `CnLaw.Semantics.PropertyTemporal.cross_law_examples`
- `CnLaw.Semantics.PropertyTemporal.merits_gate_iff`
- `CnLaw.Semantics.PropertyTemporal.exclusion_blocks_merits`
- `CnLaw.Semantics.PropertyTemporal.no_reverse_inference_examples`

### 8. Published-case calibration

Sources checked on 2026-12-13:

1. SPC Typical Cases on Property Service Contract Disputes,
   published on 2025-12-08:
   https://www.court.gov.cn/zixun/xiangqing/483521.html

2. SPC Second Batch of Typical Cases on Property Disputes,
   published on 2026-12-04:
   https://www.court.gov.cn/zixun/xiangqing/519391.html

The two batches contain ten published cases in total.

No directly matching case was identified that establishes
both finality before 2009-10-01 and a qualifying retrial
procedure occurring after commencement.

Service periods, payment dates, filing dates, case
publication dates and substantive adjudication results
are not used to infer finality or retrial dates.

All boundary examples in this module are synthetic
normative tests, not actual judgment replays.
