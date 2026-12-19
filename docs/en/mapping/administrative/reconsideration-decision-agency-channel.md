## Administrative Reconsideration Law Articles 30 and 32: no review clock when the application goes through the decision agency (`CnLaw/Semantics/Administrative/Reconsideration/DecisionAgencyChannel.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, Administrative Reconsideration Law, national skeleton `cn_04_036`, in force 1 January 2024):

- Article 30(1): the reviewing agency must examine the application within **five days**; Article 30(3): if no refusal is issued by the end of that period, the application is **deemed accepted** from the expiry date.
- Article 32: against a penalty made on the spot or recorded by electronic monitoring, the party **may** submit the application through the agency that made the decision; that agency must handle it **promptly**; where it **considers the penalty should be upheld**, it must forward the application within **five days** of receipt.

The module checks text only. It does not decide how the agency actually handles the application promptly, whether a case falls under on-the-spot or electronic-monitoring decisions, or whether the party chooses this channel (the text says "may").

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Article 32: five-day forwarding deadline where the penalty is to be upheld | `transferDue`, `handlingWithinText`, `art32Model` | `uphold_day_six_is_late` |
| Article 32: where the penalty is not to be upheld only "prompt handling" applies, so no day count can be breached | `handlingWithinText` | `non_uphold_no_day_is_late` |
| Article 30: five-day review period from receipt by the reviewing agency | `reviewDeadline`, `reviewDeadlineModel` | — |
| Direct submission starts the clock on the filing day | `reviewArrival` | `direct_clock_starts` |
| Through the agency, where the penalty is upheld, the clock starts on the forwarding day | `reviewArrival` | `uphold_clock_starts_at_transfer` |
| Through the agency, where the penalty is not upheld, the text fixes no arrival day and the clock never starts | `reviewArrival` | `non_uphold_clock_never_starts` |
| The two channels differ structurally, not merely in length | `reviewDeadline` | `channels_differ` |
| Where the penalty is upheld, the review deadline is at most ten days after filing | `reviewDeadline` | `uphold_deadline_at_most_ten` |

**Two structural points**: first, the five-day forwarding deadline attaches only to the "should be upheld" branch; the other branch says only "promptly" with no day count, and `non_uphold_no_day_is_late` proves there is no deadline to breach there. Second, the Article 30 clock runs from receipt by the reviewing agency, and on this channel the arrival day depends on the decision agency; where the penalty is not to be upheld the text requires neither forwarding nor any other destination, so `non_uphold_clock_never_starts` shows the clock has no start and the deemed-acceptance rule of Article 30(3) never triggers.

**Model boundary**: dates are integer day numbers on one time base, with no calendar conversion, working-day rules, service time or travel time. `handlingWithinText` only records which branch carries the stated deadline.

## Overlap and coverage

- `Reconsideration/Correction.lean` covers Articles 30, 31 and 88 with the implementing regulation's Article 28 correction flow; its `deemedAt` starts only from a fixed review end day and does not model the uncertain arrival day under Article 32.
- `Reconsideration/ApplicationPeriod.lean` covers Articles 20 and 21, not the acceptance review period.
- The unified defect ledger lists Articles 19/30, 39/41, 65/67/72 and 2 for this law; none covers the Article 32 forwarding branch.
- `data/semantic_coverage` previously registered Articles 78, 20 and 21; this topic adds Articles 30 and 32.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Reconsideration/DecisionAgencyChannel.lean
python scripts/semantic_coverage.py --law-id cn_04_036
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
