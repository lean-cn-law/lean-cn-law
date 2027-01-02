## Why does the reason for a court listing matter for a proposed director of an insurer?

Module and namespace `CnLaw.Findings.NationalAudit.InsuranceOfficerEligibility`. The [original proof](../../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean#L761-L777) checks article numbers. The [review of item 70](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7704787989) and [follow-up](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-8082927435) ask which facts change the outcome. The [comparison](../../../../CnLaw/Findings/NationalAudit/InsuranceOfficerEligibility.lean) covers an insurer's first application for approval of a proposed director.

### Replaying the original example

A candidate completed a criminal sentence for embezzlement on 15 August 2025. There was no suspended sentence. At the check on 15 August 2026, the candidate falls within five years under both [former Company Law Article 146(1)(2)](https://www.ssf.gov.cn/portal/rootfile/P020181214394612826839.pdf#page=30) and [revised Article 178(1)(2)](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html). The renumbering alone cannot show that the check would miss this person.

[Insurance Law Article 82](../../../../corpus/national/cn_03_010/articles/第082条.md) still refers to Article 146. Revised Article 146 concerns class voting. Applying the residual rule in [Article 94](../../../../corpus/national/cn_03_010/articles/第094条.md) requires a separate judgment about whether the Insurance Law has a special rule on the matter. The comparison leaves the choice of reference open.

### Varying the listing evidence

A different candidate owes a substantial personal debt that has fallen due and remains unpaid. Other disqualifying grounds have been ruled out. Each “yes” means that the evidence meets that single textual condition.

| Court listing as a dishonest judgment debtor | 2018 Company Law Art. 146(1)(5) | Revised Company Law Art. 178(1)(5) | 2021 Rules Art. 25(10) |
| --- | --- | --- | --- |
| Confirmed absent | Yes | No | Yes |
| Listed solely for another reason | Yes | No | Yes |
| Listed for this debt | Yes | Yes | Yes |
| Listed, reason unknown | Yes | Unresolved | Yes |
| Listing status unknown | Yes | Unresolved | Yes |

The [Company Law model](../../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean#L83-L126) takes the full fifth ground in `listedAsDishonestJudgmentDebtor`. A name match would turn rows two and four into false positives. The amount, maturity and nonpayment need evidence of their own. Even a listing for this debt cannot establish the fifth ground if those facts remain in doubt.

### Two dates for one sanction

A third candidate previously served as a director of a financial institution. A financial regulator cancelled that person's qualification for unlawful conduct on 15 August 2022. The decision gives 15 August 2024 as the end of the sanction. Company Law disqualifications and loss of a professional licence are excluded. The dates below are hypothetical checks against fixed texts.

| Check date | Insurance Law Art. 82(1), from cancellation | 2021 Rules Art. 25(4), from expiry |
| --- | --- | --- |
| 15 Aug 2027 | Yes | Yes |
| 16 Aug 2027 | No | Yes |
| 15 Aug 2029 | No | Yes |
| 16 Aug 2029 | No | No |

The [existing calendar function](../../../../CnLaw/Semantics/CivilCommercial/Insurance/Common.lean#L503-L536) includes the fifth anniversary and clamps 29 February to the last day of February in a common year. Row two lies strictly between the anniversaries and survives either endpoint convention. The expiry check stays unresolved if the date is missing, invalid or inconsistent. Checks before expiry require separate analysis.

### Sources and limits

- The [2018 Company Law](https://www.ssf.gov.cn/portal/rootfile/P020181214394612826839.pdf#page=30) supplies the historical comparison. The [29 December 2023 revision](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html) took effect on 1 July 2024.
- [Insurance Law as amended on 24 April 2015](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html), Articles 81, 82 and 94. Even if the screens show no disqualifying ground, prior approval still requires evidence.
- [CBIRC Order No. 6 of 2021](https://www.nfra.gov.cn/cn/view/pages/rulesDetail.html?docId=991222&itemId=4214), Article 25(4) and (10). The regulator and [Beijing's copy of Article 56](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202204/t20220413_2675744.html) give 3 July 2021 as the effective date. [Shanghai's copy](https://jrj.sh.gov.cn/YWTBZCCX166/20210622/817ac67c12794254ba084f098329da02.html) gives 1 July. This comparison follows the regulator. It excludes the [6 November 2026 consultation draft](https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=1278255&itemId=915).
- Whether Article 25(10) independently supports refusal after the Company Law revision calls for legal review of the relationship between the texts and any relevant decisions. These examples make no prediction about a future rule or an individual application.

### Proof index

| Question | Theorems |
| --- | --- |
| Linked debt, divergence and missing evidence | `new_debt_iff`, `definite_debt_split_iff`, `unresolved_debt_iff`, `name_only_overstates_iff` |
| Company Law input, other grounds and reference choices | `company_screen`, `no_cancellation`, `company_masks_dates`, `reference_reading_split_iff` |
| Prior approval, residual scope and the original example | `approval_still_required`, `fallback_needs_scope`, `original_case_still_caught` |
| Evidence, dates and exact interval of disagreement | `cancellation_window`, `missing_expiry`, `expiry_requires_evidence`, `same_anchor`, `separated_iff` |
| Anniversaries, interior date and leap day | `anniversary_checks`, `strictly_between`, `leap_expiry` |
