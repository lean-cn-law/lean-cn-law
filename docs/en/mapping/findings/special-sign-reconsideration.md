## Special sign registration in China. Are the two filing deadlines always 45 days apart?

Module and namespace `CnLaw.Findings.SpecialSignReconsideration`.

A holiday can move either endpoint. Assume receipt and legally established knowledge on the same day, with proper notice of the remedy, authority and filing period. In both readings, exclude the first day and move a holiday endpoint to the next working day. These examples use the [2026 State Council holiday notice](https://www.beijing.gov.cn/zhengce/zhengcefagui/202511/t20251104_4258873.html).

| Notice received in 2026 | Literal 15 days | Ordinary 60 days | Difference |
| --- | --- | --- | ---: |
| Notice of rejection received September 17 | October 2 moves to October 8 | November 16 | 39 days |
| Ruling on invalidation received August 3 | August 18 | October 2 moves to October 8 | 51 days |

October 3 is day 16 in the first example and still falls within the shorter period. In the second, it is day 61 and still falls within the longer period. The comparison concerns closing dates. Filing channels and access during the holiday require separate evidence.

### Which procedure and which starting event?

The [Regulations on the Administration of Special Signs](https://www.cnipa.gov.cn/art/2024/1/30/art_96_190065.html) took effect on July 13, 1996. The provision discussed in the [review request](https://github.com/lean-cn-law/lean-cn-law/issues/4203) is Article 8(1)(3). It also gives the authority 15 days to issue a rejection. Paragraph 2 deals with service. Do not substitute dispatch for receipt. Article 12 concerns a party challenging an invalidation ruling, separately from the time for replying under Article 11. See [practice questions 115 and 116](../../../../reports/practice-review/follow-up-192/deadlines.md) and the [earlier administrative law review](../../topics/administrative/admin-regs-reconsideration-deadlines-review-444.md).

Article 20(1) of the [Administrative Reconsideration Law](https://nmca.miit.gov.cn/zwgk/zcwj/flfg/art/2023/art_e4342b49054a41edad6ce7e045b14405.html), effective January 1, 2024, starts the ordinary period when the person knew or should have known of the act. Its exception requires a longer period prescribed by a national law. Article 88 refers to [Article 85 of the Civil Procedure Law](https://fgw.sh.gov.cn/ys-syjf-ss-3.1.1/20240408/cf5873c92af34435bc0a3b8a3c72f417.html). Both periods use calendar days. For comparison the literal 15-day reading receives the same holiday adjustment.

Article 23 of the [implementing regulations](https://xzfy.moj.gov.cn/c/2026-05-13/523605.shtml), effective July 1, 2026, distinguishes service methods and allows proof of actual or constructive knowledge. Article 74 addresses trademark and patent reexamination. The ordinary administrative route for each special sign dispute is an explicit hypothesis. If the knowledge date is missing, the literal deadline can still be computed. For receipt on August 18, independent proof of knowledge on August 10 moves the 60-day endpoint from October 19 to October 9.

Check the applicant's role, procedure, notice, dates and applicable editions independently. The examples assume no obstacle, longer statutory period or earlier absolute limit under Article 21. Defective notice, deemed service, admissibility and how the regulation should be amended remain questions for legal review.

### What the proofs check

| Rule and result | Proofs |
| --- | --- |
| Articles 8, 11 and 12 and implementing Article 74. Select the two applications and distinguish exclusion, uncertainty and a missing date on either side | `application_iff`, `deadlines_iff`, `partial_information` |
| Article 88 and procedural Article 85. The kernel agrees with the existing civil procedure model and returns the first working day. All intervening dates are holidays | `civil_deadline`, `first_workday` |
| Signed difference = 45 days + knowledge date minus receipt date + long extension minus short extension. With a shared start date the gap is 45 days exactly when both extensions are equal | `separation_formula`, `forty_five_iff` |
| With equal starts and no extensions the open-left, closed-right interval agrees with the [existing relative-day tests](../../../../CnLaw/Findings/AdminRegsZ3Discoveries.lean) | `unshifted_gap` |
| Holidays and make-up workdays in August–November 2026, including each direction of the holiday shift. Dates outside the calendar return missing data | `calendar_controls`, `rejection_short_rolls`, `ruling_long_rolls` |
| Evidence under implementing Article 23, other procedures, invalid dates, missing and conflicting schedules | `proof_of_earlier_knowledge`, `excluded_and_missing` |
