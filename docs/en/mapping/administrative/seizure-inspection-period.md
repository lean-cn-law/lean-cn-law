## Administrative Compulsion Law Art. 25(3): excluding inspection time leaves the seizure period unbounded (`CnLaw/Semantics/Administrative/Enforcement/SeizurePeriod.lean`)

Corpus source (`lexifina/china-law@8cfb75cf`, national skeleton `cn_04_057`, in force 2012-01-01):

- Art. 25(1): seizure or attachment may not exceed thirty days; where circumstances are complex, the agency head may approve an extension, but the extension may not exceed thirty days.
- Art. 25(3): where inspection, examination, quarantine or technical appraisal is required, the seizure period **does not include** that time; it must be specified and notified in writing, and the cost is borne by the agency.
- Art. 27: the agency shall ascertain the facts promptly and make its decision **within the period specified in Art. 25**.
- Art. 28(4): the seizure shall be released once the period has expired.

The module verifies the arithmetic structure. It does not decide whether inspection was necessary in any case or whether the stated period was truthful, and does not cover Art. 26 custody or the other release grounds in Art. 28.

| Provision / purpose | Lean symbols | Theorems |
|---|---|---|
| Art. 25(1): thirty days without extension, sixty with approval; both are upper bounds | `nominalPeriod`, `art25p1Model` | `nominal_bounded`, `nominal_values` |
| Art. 25(3): actual period = nominal period + inspection days; unbounded inspection days make the actual period unbounded | `actualPeriod`, `art25p3Model` | `actual_unbounded`, `inspection_witness` |
| The cap itself still holds: with no inspection the actual period stays within sixty days | `actualPeriod` | `nominal_cap_holds_without_inspection` |
| The Art. 27 decision deadline follows the same Art. 25 period and is likewise unbounded | `decisionDeadline`, `art27Model` | `decision_deadline_unbounded` |
| Art. 28(4) releases only on expiry; while inspection is running, even sixty nominal days do not trigger it | `releaseDue`, `art28p4Model` | `no_release_before_expiry`, `release_on_expiry`, `release_deferred_by_inspection` |
| Whether inspection time has an implied ceiling: literal no-ceiling versus a purposive reasonable ceiling, both `unverified` | `impliedCapCandidate`, `literalNoCapCandidate`, `inspectionCandidatesModel` | `inspection_readings_disagree`, `inspection_candidates_pending` |

**Why this is structural rather than case-specific**: Art. 25(1) sets a thirty-plus-thirty-day ceiling, but Art. 25(3) removes the inspection stretch from the base of that ceiling and requires only that the period be "specified and notified in writing" — **it sets no ceiling on that period**.
Example: no extension, 120 days of inspection, 150 days of actual custody.
The same "period specified in Art. 25" is referenced by the Art. 27 decision deadline and by the Art. 28(4) release condition, so both are deferred in step.

**Scope boundaries**: `nominalPeriod` takes only the two upper bounds of Art. 25(1) and does not decide whether an extension was actually approved; `actualPeriod` is pure addition and does not infer whether "specified" implies a reasonable ceiling.
Both candidate readings stay outside the current rule set, and the module does not characterise the phenomenon as `legislativeDefect`, `interpretiveGap` or `constructiveLeave`.

## Duplication and coverage

- `Enforcement/Suspension.lean` (Arts. 39–40), `SubstitutePerformance.lean` (Arts. 50–52, 69) and `EmergencyCoercion.lean` (Arts. 19–20) do not touch Art. 25 period arithmetic.
- `Enforcement/SeizureDelivery.lean` covers the Art. 18/24 on-the-spot delivery; it does not overlap with period computation.
- The ledger holds only three Administrative Compulsion Law leads (`7f8dabcd0186`, `924d7395c5c3` on Arts. 18/24 delivery; `2735073bec5c` on Art. 65); none concerns Art. 25.
- A repository-wide search for the Art. 25(3) phrase found no other model; this is the first formalisation of that paragraph.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Enforcement/SeizurePeriod.lean
python scripts/semantic_coverage.py --law-id cn_04_057
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
