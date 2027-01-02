## Can expiry of recourse against a prior party support a CNY 60 claim against the drawer?

Module `CnLaw.Semantics.CivilCommercial.Bills.BillLimitationPeriods`, namespace `CnLaw.Semantics.BillLimitationPeriods`. The [historical day-count entry point](../../../../CnLaw/Semantics/CivilCommercial/Bills/BillLimitationPeriods.lean) keeps its signature. Check the right and respondent on the same instrument. Use the [calendar entry point](bill-limitation-periods-exact.md) to compute calendar periods.

### One bill, two clocks

A fixed-date bill falls due and is dishonoured on day zero. The face value is CNY 100 and CNY 40 has been paid. Assume no independent loss through defective particulars and no interruption. The historical model uses 180 and 730 days as approximations.

| Selected right | Day | Respondent | Article 18 result |
| --- | ---: | --- | --- |
| Recourse against a prior party | 181 | Drawer | The input leaves loss against the drawer open. No combined result. |
| Right against the drawer | 181 | Drawer | Still within the period |
| Right against the drawer | 730 | Drawer | Still within the period on the final model day |
| Right against the drawer | 731 | Drawer | Past the period, with 6,000 fen outstanding |

In the first row, `evalBillLimitation` still reports expiry against the prior party. The combined entry point `evalBillLifecycle` also checks the respondent. A missing result calls for the right, starting event and period applicable to that respondent. It leaves the drawer's legal position open.

### Verify the respondent

- Use [Articles 17 and 18 of the Negotiable Instruments Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211816/content.html), as revised and effective on 28 August 2004. Both starting rules in Article 17(1)(1) require an independently established drawer or acceptor. Item 2 concerns the cheque drawer alone.
- Under Article 40(3) sight drafts need no presentment for acceptance. Instrument type alone cannot establish an acceptor. Article 73(1) makes the issuer of a promissory note the party promising payment. Verify the actual role before entering it.
- [Article 17 of the judicial interpretation on bill disputes](https://cicc.court.gov.cn/html/1/380/385/12842.html), revised in 2020 and effective on 1 January 2021, excludes the drawer from the prior parties in Article 17(1)(3) and (4) of the statute. Return to item 1 for an acceptor. Article 19 of the interpretation limits interruption to the affected party.
- Set `hasDefectiveParticulars` to true only after establishing that the defect caused loss of the right against this respondent. A defect on its own is insufficient. With complete inputs an Article 18 claim against another prior party returns an ineligible target. Missing dates or face value leave the result open.

The regression uses fixed day counts. Calendar months, leap years and holiday rollovers require a separate computation under Article 107 and related provisions. The limitation period of the civil restitution claim itself remains outside this comparison.

### Proof index

| Check | Theorems |
| --- | --- |
| Sources and five categories against three roles | `art18_target_sources`, `legacy_target_iff` |
| Mismatch, both prior-party periods, missing dates and amounts | `legacy_unrelated`, `legacy_prior_periods`, `legacy_absent` |
| Conditions for a positive amount under either ground of loss | `legacy_claim_iff` |
| Days 181, 730 and 731, independent loss, full payment and excluded target | `legacy_respondent_example`, `legacy_independent_loss` |
| Periods, missing inputs, starts, expiry and the three-way partition | `art17_five_categories_months_and_days`, `art17_limitation_hierarchy`, `art17_missing_start_returns_none`, `art17_missing_exercise_returns_none`, `art17_start_day_excluded`, `art17_next_day_timely`, `art17_expiry_day_timely`, `art17_after_expiry_extinguished`, `art17_period_partition` |
| Balances, missing face value, active rights, expiry, defective particulars, full payment and prior parties | `art18_payment_conservation`, `art18_missing_face_returns_none`, `art18_active_bill_right_no_restitution`, `art18_expired_right_triggers_restitution`, `art18_defective_record_triggers_restitution`, `art18_fully_paid_no_restitution`, `art18_non_drawer_acceptor_no_restitution` |
| Existing examples for five periods and the unpaid balance | `art17_five_categories_concrete`, `art18_restitution_concrete` |
