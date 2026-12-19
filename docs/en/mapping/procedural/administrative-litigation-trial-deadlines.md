## Administrative Litigation Law Articles 81, 83 and 88: start points, lengths and extension clauses for the three trial deadlines (`CnLaw/Semantics/Procedural/AdministrativeLitigation/TrialDeadlines.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, Administrative Litigation Law, national skeleton `cn_09_002`, in force 1 July 2017):

- Article 81: a first-instance judgment within **six months** of **case registration**; where special circumstances require more time, the **higher people's court** approves, and for a higher people's court's own first-instance case, the **Supreme People's Court** approves.
- Article 83: summary procedure, a single judge, concluded within **forty-five days** of **case registration**.
- Article 88: an appeal decided within **three months** of **receipt of the appeal petition**, with the same approving authorities as Article 81.

The module checks text and arithmetic only. It does not decide whether special circumstances exist, whether approval was actually given, or which periods are excluded from the count.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Articles 81, 83, 88: three deadlines and their start points | `startDay`, `statutoryDays`, `deadline`, `deadlineModel` | — |
| Lengths strictly decrease: summary 45 < appeal 90 < first instance 180 | `statutoryDays` | `lengths_ordered` |
| First instance and appeal expire together exactly when the appeal petition arrives 90 days after registration | `deadline` | `first_and_appeal_coincide_iff` |
| Moving the appeal start leaves the first-instance deadline untouched | `deadline` | `appeal_start_does_not_move_first` |
| Articles 81 and 88 allow extension; Article 83 does not | `extendable`, `extensionModel` | `summary_not_extendable`, `others_extendable` |
| For extendable tracks the cumulative deadline can exceed any bound | `extendedDeadline` | `extensions_unbounded` |
| The forty-five days of summary procedure have no extension period | `extendedDeadline` | `summary_has_no_extension` |
| Extension keeps the start point and shifts only the expiry | `deadline` | `extension_keeps_start` |

**Three structural points**: first, the start points differ — first instance and summary run from registration, appeal from receipt of the petition, and `appeal_start_does_not_move_first` shows the first-instance deadline is unaffected when the appeal start moves. Second, extension for both first instance and appeal has only one condition, "special circumstances", with no cap on the number of extensions or total length, and `extensions_unbounded` shows the cumulative deadline can pass any given bound. Third, summary procedure's forty-five days carry **no** extension clause, in contrast with Articles 81 and 88, and `summary_has_no_extension` shows no extension period exists on that track.

**Model boundary**: dates are integer day numbers on one time base; months are approximated as 30 days (180 and 90), annotated at the declaration, with calendar expiry left to `CnLaw.Kernel.TimePeriod`. The module does not decide whether special circumstances exist or whether approval was given, and does not cover the exclusions routed to the Civil Procedure Law by Article 101.

## Overlap and coverage

- `AdministrativeLitigation/SummaryTrack.lean` covers Articles 82, 83 and 84 on summary-track access and conversion; its Article 83 check is limited to "one judge plus forty-five days" and does not compare the three deadlines or address which tracks carry an extension clause.
- `AdministrativeLitigation/FilingReview.lean` covers Articles 44, 45 and 49–52 on filing and registration, not trial deadlines.
- The unified defect ledger has no entry for this law, and no open pull request covers trial deadlines.
- `data/semantic_coverage` previously registered ten articles (44, 45, 49, 50, 51, 52, 82, 83, 84, 86); this topic adds Articles 81 and 88 and supplements Article 83 with the comparison and extension theorems.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Procedural/AdministrativeLitigation/TrialDeadlines.lean
python scripts/semantic_coverage.py --law-id cn_09_002
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
