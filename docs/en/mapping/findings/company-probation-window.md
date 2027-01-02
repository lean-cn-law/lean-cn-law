## When does a director's probation period change the disqualification result?

Module and namespace `CnLaw.Findings.CompanyProbationWindow`. The [review submission](https://github.com/lean-cn-law/lean-cn-law/issues/4208) and [earlier analysis](https://github.com/lean-cn-law/lean-cn-law/pull/1968) argue for disqualification throughout probation. The [existing calendar model](../../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean) counts two years from expiry. The [comparison](../../../../CnLaw/Findings/CompanyProbationWindow.lean) treats the first view as an unverified candidate and reuses the calendar model.

### One judgment and five checks

Assume a judgment for occupational embezzlement became final on 1 September 2024. The recorded probation expiry is 31 August 2028. There is no revocation or other disqualifying ground. A negative result concerns only the modeled grounds under Article 178. Overall eligibility requires separate review.

| Review date | Existing calendar model | Including the proposed bar during probation |
| --- | --- | --- |
| 31 August 2024 | Before finality, outside comparison | Same |
| 1 September 2024 to 30 August 2028 | No bar triggered | Bar |
| 31 August 2028 | Bar | Bar |
| 31 August 2030 | Bar | Bar |
| 1 September 2030 | No bar triggered | No bar triggered |

[Company Law Article 178](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html), revised in 2023 and effective 1 July 2024, specifies the period after probation in paragraph 1, item 2. Paragraph 2 addresses a prohibited election, designation or appointment on the date checked. Paragraph 3 addresses removal when a ground arises during tenure. Read these as separate scenarios. A later ground alone does not invalidate a prior appointment retroactively.

[Criminal Law Articles 72, 73, 76 and 77](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250311_1958931.html) distinguish finality, the probation period, successful completion and revocation. The submission proposes a bar from pronouncement. The comparison starts at finality and leaves any earlier period open. Only an independent ground enters the five-year branch. Successful probation supplies no custodial sentence completion date here.

The [screening function](../../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean) uses integer years and excludes the starting year plus two. The [calendar model](../../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean) includes the second anniversary. Both columns retain the calendar endpoint so only the pre-expiry reading changes. The legal treatment of the anniversary can be reviewed separately.

### Testable distinctions

| Conditions and effects | Proofs |
| --- | --- |
| Finality on or after the law took effect, review on or after finality, valid ordered dates, a listed offense, a suspended sentence and no revocation. Unknown and excluded cases remain distinct and neither yields a comparison | `valid_dates_iff`, `scope_iff`, `pending_scope_iff`, `no_result_iff` |
| Within scope, results differ exactly before expiry when the existing model has yet to establish a bar. A sufficient independent ground masks the difference. Both readings agree from expiry onward | `difference_iff`, `masked`, `post_term` |
| Under the proposal, distinguish a new appointment from removal. A newly established removal duty also requires the ground to arise during tenure | `during`, `removal_change_iff` |
| Check finality and the previous day, expiry and the previous day, the second anniversary and the next day, invalid dates, revocation and independent grounds. The candidate stays outside the current rule set | `change_at_finality`, `second_anniversary`, `controls`, `candidate_not_current` |
