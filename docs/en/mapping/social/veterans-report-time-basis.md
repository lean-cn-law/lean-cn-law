## Veterans Protection Law Article 14 with the Veterans Placement Regulation Article 51: three bases for the "prescribed time" to report (`CnLaw/Semantics/Social/Veterans/ReportTimeBasis.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`):

- Veterans Protection Law (national skeleton `cn_06_026`, in force 1 January 2021) Article 14: a veteran must report to the placement authority within the **prescribed time**, presenting the discharge certificate issued by the military.
- Veterans Placement Regulation (in force 1 September 2024) Article 51(1): for officers placed by transfer, monthly pension or demobilisation, the authority **issues a reporting notice**, and the unit must complete the formalities promptly and **urge timely reporting**.
- Article 51(2): non-commissioned officers and conscripts placed by monthly pension, assigned work or support must report **within the prescribed time**; self-employed ones must report within 30 days of **approval of discharge**.
- The same paragraph adds that failing to report for **more than 30 days** without good cause is **deemed a waiver of placement benefits**.

The module checks text only. It does not decide how the authority fixes the notice day or the prescribed time, whether good cause exists, or what external documents provide for each placement track.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Regulation Article 51: 30 days from approval for the self-employed track | `reportDeadline`, `reportModel` | `self_employed_fixed` |
| Regulation Article 51: the other three tracks depend entirely on an external basis and day count | `reportDeadline` | `other_tiers_fully_external` |
| Regulation Article 51: waiver falls 30 days after the reporting deadline | `waiverDay`, `waiverModel` | — |
| Each day the external basis moves, the waiver day moves with it | `waiverDay` | `waiver_shifts_with_external_basis` |
| The 30-day grace period always follows the reporting deadline | `waiverDay` | `waiver_after_deadline` |
| Only the self-employed track's waiver day can be computed from the regulation alone | `waiverDay` | `computable_only_for_self_employed` |

**Structure**: Article 51(2) sets three bases in one paragraph. The self-employed track carries its own "30 days from approval of discharge" and is computable on its own; the officer track runs from the "reporting notice" and the remaining two from the "prescribed time", with no day count in the regulation. The consequence — deemed waiver of placement benefits — attaches 30 days after the reporting deadline, so `waiver_shifts_with_external_basis` shows the forfeiture day moving day by day with the external basis, and `computable_only_for_self_employed` shows that only one of the tracks can be computed from the regulation alone. The superior statute, Article 14, likewise says only "prescribed time".

**Model boundary**: dates are integer day numbers on one time base, with no calendar conversion, working-day rules, service time or travel time. External bases and day counts enter as inputs; the module neither guesses their content nor judges whether external documents are clear.

## Overlap and coverage

- `Social/VeteransProtection/Support.lean` already covers the Article 14 reporting check (`report_iff`, `report_edges`, `report_last`, `report_unresolved`), but it takes the reportable window as an external input and states that it assumes no uniform day count and does not judge late consequences. This topic supplies exactly that missing half: where each of the three bases comes from, and whether the waiver day can be computed from the text when the 30-day grace period hangs off an external basis.
- `Administrative/Veterans/DischargeReporting.lean` covers the Military Service Law Articles 17 and 29 with the self-employed track of Regulation Article 51 (approval day versus order day); it touches only that track and not the other three bases.
- `data/semantic_coverage` already registers Article 14 through `Support.lean`; this topic adds a separate set of theorems about the source of the bases rather than repeating the window check.
- The unified defect ledger has no entry for this law, and no open pull request covers it.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Social/Veterans/ReportTimeBasis.lean
python scripts/semantic_coverage.py --law-id cn_06_026
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
