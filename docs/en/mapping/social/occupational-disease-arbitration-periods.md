## Occupational Disease Prevention Law Article 49: conflicting arbitration periods and mismatched suit anchors (`CnLaw/Semantics/Social/OccupationalDisease/ProcedurePeriods.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`):

- Occupational Disease Prevention Law (amended 29 December 2018, national skeleton `cn_06_015`) Article 49: where a dispute over the employment relationship, job, post or time on the job arises while confirming occupational history during diagnosis or appraisal, either party may apply for labour arbitration; the commission **shall accept and award within thirty days** (paragraph 1, with no extension clause); a worker dissatisfied with the award sues "in accordance with law" (paragraph 3); an employer dissatisfied with the award sues **within fifteen days of the day the diagnosis or appraisal procedure ends** (paragraph 4).
- Labour Dispute Mediation and Arbitration Law (in force 1 May 2008, national skeleton `cn_09_007`) Article 43(1): the tribunal **finishes within forty-five days** of acceptance; where the case is complex, the period may be extended with the chair's approval by **no more than fifteen days**; **where no award is made in time, either party may sue on the labour dispute**.
- Article 50 of the same law: a party dissatisfied with an award other than one under Article 47 may sue **within fifteen days of receiving the award**.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Article 49(1): thirty-day cap with no extension | `awardMaxOccupational`, `awardOccupationalModel` | — |
| Article 43: forty-five-day cap; sixty days when extended | `awardMaxGeneralPlain`, `awardMaxGeneralExtended`, `awardGeneralModel` | — |
| The two caps cannot both hold: no period is both ≤ 30 and ≥ 45 days | `awardMaxOccupational`, `awardMaxGeneralPlain` | `no_common_award_deadline` |
| Extension does not remove the conflict: 60 days still exceeds 30 | `awardMaxGeneralExtended` | `conflict_survives_extension` |
| Conflict band: days 31–45 both breach Article 49 and comply with Article 43 | `awardMaxOccupational`, `awardMaxGeneralPlain` | `award_day_in_conflict_band` |
| Patch: raising the Article 49 cap to forty-five days lets both caps hold, and any cap still below forty-five keeps the conflict | `awardMaxGeneralPlain` | `aligned_cap_is_minimal` |
| Anchoring the overdue outlet at 45 days versus 30 days gives opposite answers on days 31–45 | `outletAtGeneralLimit`, `outletAtOccupationalLimit` | `outlet_readings_disagree` |
| Employer window: fifteen days from the end of the procedure | `employerWindowOpen`, `employerWindowModel` | — |
| Worker window: fifteen days from receipt of the award | `workerWindowOpen`, `workerWindowModel` | — |
| The window is closed exactly when the filing day is before the anchor or after anchor + 15 | `employerWindowOpen` | `employer_window_closed_iff` |
| If the procedure ends more than fifteen days before service, the employer has no window on the day of service | `employerWindowOpen` | `employer_window_closed_at_service` |
| For one award, the worker window can be open while the employer window is already closed; the two never overlap | `workerWindowOpen`, `employerWindowOpen` | `windows_disjoint_at_service` |
| Worked case: procedure ends on day 0, service on day 16, the employer window closed on day 15 | `employerWindowOpen`, `workerWindowOpen` | `early_end_witness` |
| The worker always has the full fifteen days; the window closes on day 16 | `workerWindowOpen` | `worker_window_always_full` |
| Shifting the anchor and the filing day together leaves the window state unchanged | `employerWindowOpen` | `employer_window_shifts` |

**First structure: conflicting award periods.** For the same labour-relationship dispute, Article 49(1) requires an award within thirty days with no extension, while Article 43 allows forty-five days and, with approval, sixty. As upper limits on the same matter they cannot both hold: no period is both at most thirty days and at least forty-five. An award made on days 31–45 both breaches Article 49 and complies with Article 43; an extension widens the band to days 31–60. The overdue outlet splits with it: anchored at forty-five days the band is not yet actionable, anchored at thirty it is.

**Second structure: mismatched anchors.** Article 49(4) anchors the employer's suit window at "the day the diagnosis or appraisal procedure ends", while arbitration under paragraph 1 happens "during diagnosis or appraisal". The procedure can end before the award is served: if more than fifteen days pass in between, the employer's window has already closed by the time of service, while the worker still has the full fifteen days from service. For one and the same award the two windows need never overlap. Shifting the end day shifts the employer window with it.

**Model boundary**: days are counted with acceptance, service or the end of the procedure as day 0. The model does not decide when a procedure ends in a given case, which reading of the period should prevail, or whether the difference is deliberate; whether "in accordance with law" points elsewhere is left to legal review. Both structures are text-and-arithmetic checks and are not registered as defects.

## Overlap and coverage

- `Procedural/LaborArbitration/Period.lean` covers Article 43's own forty-five days, extension and restart rules; it does not address the conflict with Article 49's thirty-day cap, nor the differing anchors in occupational disease diagnosis.
- The modules under `Social/LaborDisputes/` cover parties, venue and payment orders under the labour dispute interpretations and do not touch this article.
- `Social/CareAndAccess/Work.lean` covers Article 35(2) on occupational health checks and does not overlap.
- The unified defect ledger has no entry on the Occupational Disease Prevention Law, and no open pull request covers it.
- `data/semantic_coverage` previously registered only Article 35 of this law; this topic adds Article 49.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Social/OccupationalDisease/ProcedurePeriods.lean
python scripts/semantic_coverage.py --law-id cn_06_015
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
