## Tax Collection and Administration Law Arts. 51–52: the money consequences of overpayment refunds and underpayment recovery are asymmetric (`CnLaw/Semantics/Economic/Taxation/RefundRecoveryAsymmetry.lean`)

Corpus source (`lexifina/china-law@8cfb75cf`, national skeleton `cn_05_012`, as amended 2015-04-24):

- Art. 51: where the tax authority discovers an overpayment it "shall refund immediately"; where the taxpayer discovers it within three years of settlement, the taxpayer may claim a refund **plus interest at the bank's deposit rate for the same period**.
- Art. 52(1): where the authority's own fault caused an underpayment, it may require payment within three years **but may not add a late surcharge**.
- Art. 52(2): where the taxpayer made a calculation error or similar mistake, the authority may recover the tax **and a late surcharge** within three years, extendable to five in special circumstances.
- Art. 32: the late surcharge accrues at **five ten-thousandths per day**.
- Implementing Rules Art. 83: the Art. 52 recovery period runs from **the day the tax should have been paid or was underpaid**.
- Implementing Rules Art. 78(3): refund interest is computed at the **demand deposit rate** on the day the refund is processed.

The module checks text and arithmetic only; it does not judge whether the design is sound, nor which fault class applies in any case.

| Provision / purpose | Lean symbols | Theorems |
|---|---|---|
| Art. 51: only a taxpayer-discovered overpayment attracts interest | `Discoverer`, `refundInterestDue`, `art51Model` | `interest_iff_taxpayer` |
| Art. 52: agency fault excludes the surcharge; taxpayer mistake and evasion attract it | `Fault`, `surchargeDue`, `art52Model` | `no_surcharge_iff_agency` |
| Core asymmetry: when the authority itself discovers the error, an overpayment returns principal only, while a taxpayer-mistake underpayment carries a surcharge | `refundInterestDue`, `surchargeDue` | `agency_discovers_both_directions`, `no_mirror_treatment` |
| Art. 32 vs Implementing Rules Art. 78(3): for the same principal and days, a daily rate below five ten-thousandths makes refund interest strictly smaller than the surcharge | `surchargeScaled`, `interestScaled` | `interest_below_surcharge`, `rate_equal_at_five` |
| Example: principal 1,000,000 yuan, 365 days, demand rate 0.1/10000 per day — surcharge 1,825,000 yuan, interest 3,650 yuan | `surchargeScaled`, `interestScaled` | `rate_witness` |
| Start points: the refund claim period runs from discovery, the recovery period from the due date; later discovery shifts the refund window but not the recovery window | `refundDeadline`, `recoveryDeadline`, `rules83Model` | `windows_offset`, `window_witness` |
| Whether an authority-discovered overpayment also attracts interest: two candidates, both `unverified` | `agencyInterestCandidate`, `literalInterestCandidate` | `interest_readings_disagree`, `interest_candidates_pending` |

**Three asymmetries**: who discovers the overpayment decides whether interest is added, while the underpayment side decides by fault class whether a surcharge is added; refunds use the demand deposit rate, recovery uses five ten-thousandths per day;
the refund claim period runs from discovery, the recovery period from the due date. Together, the same sum of tax carries money consequences differing by orders of magnitude between the two directions.

**Scope boundaries**: amounts are integer fen, rates are integer units of one ten-thousandth per day, no floating point; the demand deposit rate is externally verified and not hard-coded.
`refundDeadline` and `recoveryDeadline` record only the start point and the three-year alignment, not the actual calendar end date, interruption or extension.
The module does not characterise the phenomenon as `legislativeDefect`, `interpretiveGap` or `constructiveLeave`.

## Duplication and coverage

- `Taxation/PeerTaxAdministration.lean` covers the Art. 32 daily arithmetic and the 2,000-day threshold, plus the Art. 88 two-track remedies; this topic adds the Arts. 51–52 comparison and does not repeat its surcharge derivation (`surchargeScaled` here is only a comparison term).
- `Taxation/TaxRecovery.lean` covers the Art. 52(2) recovery period and the Implementing Rules Arts. 81–82 amount thresholds; it does not cover the Art. 51 refund or the two-direction rate comparison.
- `Taxation/ComprehensiveIncomeReconciliation.lean` handles individual income tax settlement refunds under a different statute and does not touch the Art. 51 interest rule.
- All ledger leads for this Law are stale references or obsolete agency names (Arts. 28, 50, 82, 90, 5, 15, 16, 22, 31, 53, 60); none concerns Arts. 51–52.
- `data/semantic_coverage` previously registered only Art. 88 of this Law; this topic adds Arts. 51, 52 and 32.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Economic/Taxation/RefundRecoveryAsymmetry.lean
python scripts/semantic_coverage.py --law-id cn_05_012
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
