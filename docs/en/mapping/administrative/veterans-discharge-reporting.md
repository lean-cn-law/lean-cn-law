## Military Service Law Articles 17 and 29 with the Veterans Placement Regulation Article 51: mismatched start points for post-discharge reporting (`CnLaw/Semantics/Administrative/Veterans/DischargeReporting.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`):

- Military Service Law (national skeleton `cn_04_006`, in force 1 October 2021) Article 17: a discharged **soldier** must update the military service registration within forty days of discharge; a discharged **officer**, within thirty days of the placement location being fixed.
- Article 29(2) of the same law: a soldier's discharge **takes effect on the day the unit issues the discharge order**.
- Veterans Placement Regulation (in force 1 September 2024) Article 51(2): self-employed discharged non-commissioned officers and conscripts must report within 30 days of **being approved for discharge**; failing to report for more than 30 days without good cause is **deemed a waiver of placement benefits**.

The module checks text and arithmetic only. It does not decide the actual gap between approval and order in any case, whether good cause exists, or whether the mismatch is deliberate.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Articles 17 and 29: forty days from the discharge order for a soldier's registration | `registrationDeadline`, `registrationModel` | — |
| Regulation Article 51: thirty days from approval for a self-employed soldier to report | `reportDeadline`, `reportModel` | — |
| Regulation Article 51: waiver without good cause after more than thirty extra days (strictly more, so day 61 from approval) | `waiverDay` | — |
| Approval and order on the same day: the waiver falls after the registration deadline | `registrationDeadline`, `waiverDay` | `same_day_waiver_after_registration` |
| Order 22 or more days after approval: the placement waiver precedes the registration deadline | `waiverDay`, `registrationDeadline` | `waiver_before_registration` |
| Boundary: a 21-day gap makes both expire together, a 22-day gap puts the waiver first | `waiverDay`, `registrationDeadline` | `gap_boundary_witness` |
| The reporting and registration deadlines coincide exactly when approval is ten days after the order | `reportDeadline`, `registrationDeadline` | `report_and_registration_cross_iff` |
| When approval precedes the order, the reporting deadline always precedes the registration deadline | `reportDeadline`, `registrationDeadline` | `report_first_when_approved_first` |
| Worked case: same-day approval and order put the reporting deadline ten days earlier | `reportDeadline`, `registrationDeadline` | `same_day_report_first` |
| The thirty-day grace period is never swallowed: the waiver always follows the reporting deadline | `waiverDay`, `reportDeadline` | `waiver_after_report` |
| The officer period runs thirty days from the placement location being fixed, a point the text leaves undefined | `officerDeadline`, `officerModel` | — |
| The soldier deadline precedes the officer deadline exactly when the order is more than ten days earlier than the fixed placement date | `registrationDeadline`, `officerDeadline` | `officer_later_iff` |

**Where the mismatch comes from**: Article 17 uses the discharge date for soldiers; Article 29 defines it as the day the discharge order is issued; Regulation Article 51 uses the day discharge is approved. Approval first and order later is the ordinary sequence. Under the strict "more than thirty days" reading the waiver falls on day 61 from approval. Up to a 20-day gap the two deadlines still run in the intuitive order, at 21 days they expire together, and beyond 21 days a soldier can lose placement benefits before the registration deadline has even expired.

**Good cause**: the regulation makes the waiver conditional on there being no good cause. The model does not presume that condition; `waiverDay` only gives the waiver point when it holds, and the caller checks good cause as an external fact.

**Model boundary**: dates are integer day numbers on one time base, with no calendar conversion, working-day rules, service time or travel time. The officer's "placement location fixed" date is established externally.

## Overlap and coverage

- `Reservists/Service.lean` covers the Reservists Law (`cn_04_078`) on rank reduction, call-up and exit; it does not touch Articles 17 or 29 or the placement reporting period.
- `data/semantic_coverage` previously registered no article of the Military Service Law (65 articles, zero coverage); this topic adds Articles 17 and 29.
- Open pull request #1850 also touches the Military Service Law, but models the Article 20 conscription age window and NCO retirement conditions (`MilitaryService/ConscriptionAndNcoResettlement.lean`); it does not cover the post-discharge registration and reporting periods of Articles 17 and 29.
- Open pull request #2665 covers the Veterans Protection Law Article 14 with Regulation Article 51's "at the prescribed time" reporting; this topic checks the start points and the arithmetic of the waiver point, so the two are complementary.
- The unified defect ledger has no existing entry on the Military Service Law discharge registration and reporting periods.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Veterans/DischargeReporting.lean
python scripts/semantic_coverage.py --law-id cn_04_006
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
