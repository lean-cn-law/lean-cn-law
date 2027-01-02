## Sixteen provisions authorise a fine without stating any amount; a proportional cap is not an absolute cap

The Administrative Penalty Law (in force 2021-07-15) lists fines as a penalty type (art. 9), requires lower-level
rules to stay within the "conduct, type and range" set by statute (arts. 11–12), and requires administrative
discretion benchmarks (art. 34). Yet the sixteen **in-force** provisions below say only that a fine "may be imposed"
and state no amount or multiple in the text itself.

New module `CnLaw.Semantics.Administrative.AdministrativePenalty.UnboundedDiscretionaryFine`,
namespace `CnLaw.Semantics.UnboundedDiscretionaryFine`. Pinned corpus `lexifina/china-law@8cfb75cf`.

| Statute (current edition) | Articles | Trigger |
| --- | --- | --- |
| Construction Law (2019-04-23) | 64, 71, 72, 75 | unlicensed construction; unaddressed safety hazards; ordering lower quality; breach of warranty duty |
| Customs Law (2021-04-29) | 85, 86, 88 | undeclared excess personal items; five supervision violations; unregistered customs brokerage |
| Labour Law (2018-12-29) | 90, 92 | unlawful overtime; substandard safety and health conditions |
| Price Law (1998-05-01) | 39 (no-illegal-gain branch), 44 | ignoring government-set prices without illegal gain; refusing inspection materials |
| Land Administration Law (2020-01-01) | 76 | refusing land reclamation duty |
| National Defence Mobilisation Law (2026-10-01) | 79 | refusing to supply mobilisation data, etc. |
| Military Service Law (2021-10-01) | 59 | obstructing military service work |
| Reserve Personnel Law (2023-03-01) | 61 | obstructing reserve personnel work |
| Science and Technology Achievement Conversion Law (2015-10-01) | 50 | misappropriating another's achievements |

Proofs: `all_sixteen_registered` plus per-statute groups `construction_four_no_amount`,
`customs_three_no_amount`, `labor_two_no_amount`, `price_two_no_amount`, `land_art76_no_amount`,
`defenseMobilization_art79_no_amount`, `militaryService_art59_no_amount`, `reserve_art61_no_amount`,
`techTransfer_art50_no_amount`.

**Arithmetic consequence**: Administrative Penalty Law art. 72(1)(1) caps the daily 3% late surcharge at
"the amount of the fine" — a cap **relative to the principal**, not an absolute amount. When the principal
has no upper bound:

- `unbounded_principal`: for any bound there is a larger lawful fine;
- `unbounded_total_despite_proportional_cap`: even with the surcharge capped at the principal, total payable
  (principal plus surcharge) remains unbounded;
- `surcharge_within_principal`: the art. 72 cap itself holds — the problem is the unbounded base, not a broken cap.

The model checks only two facts: whether the text states a fine range, and whether the total remains bounded
under the proportional cap. It does not decide the fine for any case, does not determine whether lower-level
rules or discretion benchmarks already supply a range, and does not characterise the defect.

## Duplication and coverage

- The 23 `refToInactive` entries in `results/national_310/faults.jsonl` concern citations of repealed statutes, a different topic.
- The 534 administrative-regulation findings do not cover these sixteen national-statute provisions.
- Only one ledger entry mentions "may impose a fine" (`f80dc056ef68`, Construction Law arts. 69 and 72), and its
  issue is a **missing penalty subject** for owner–supervisor collusion, not the absence of a fine range.
- The existing `LateSurcharge.lean` verifies art. 72's surcharge arithmetic with the fine amount as a given input;
  this topic supplies the missing fact that the input itself is unbounded.
- The zero-base proportional-fine collapse in `NationalAudit/Economic.lean` concerns provisions that *do* have a
  proportional base; this topic concerns provisions with no range at all.
- Foreign Enterprise Law art. 14 and Sino-Foreign Cooperative Enterprise Law art. 15 are excluded: both were
  repealed on 2020-01-01 by Foreign Investment Law art. 42.
