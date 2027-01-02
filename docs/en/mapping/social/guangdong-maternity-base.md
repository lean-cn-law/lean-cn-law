## Can a newly enrolled Guangdong employer have a maternity allowance calculated without last year's payroll?

Module `CnLaw.Examples.GuangdongMaternityBase`, namespace `CnLaw.Examples.GuangdongMaternityBase`.

[Social law review item ae8231661021](https://github.com/lean-cn-law/lean-cn-law/issues/446) describes an employer established in March 2025 and an employee giving birth in May. Articles 54 and 56 of the [Social Insurance Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html) (2018 amendment) set out benefit conditions and a baseline using the employer's average monthly wage in the preceding year. In Guangdong, check when the employer first enrolled. Neither incorporation nor missing records alone establishes enrolment in the current year.

See Articles 15 and 16 of the [Guangdong provisions on employee maternity insurance](https://www.hengqin.gov.cn/lab/flfg/szfgz/content/post_3509368.html) (2022 revision) and Articles 9, 21 and 33 of the [Guangdong administrative procedures](https://www.gdwc.gov.cn/zjwcybj/gkmlpt/content/1/1923/post_1923298.html) (2024, No. 5). Assume first full and timely payment in March, continued contributions and an uncomplicated singleton delivery in May. With a verified current-year average monthly wage of CNY 9,000 for insured employees, the allowance is 9,000 ÷ 30 × 98 = CNY 29,400. The payroll cutoff month, coverage throughout the benefit period and any wage differential require separate checks.

| Question tested | [Replay proofs](../../../../CnLaw/Examples/GuangdongMaternityBase.lean) |
| --- | --- |
| National benefit screening and the local amount are checked separately. Only the newly enrolled branch can return an amount when the previous year's payroll is absent. | `may_2025`, `no_prior_amount_iff` |
| The event month falls within July 2024 through June 2027 and from the month after first payment through the cessation month, inclusive, if any. The verified current-year wage and days must both be positive. | `new_amount_iff`, `new_amount_none_iff`, `contribution_months` |
| Other records do not affect the newly enrolled branch when its wage record is fixed. A one-fen change in that wage changes the 98-day allowance by 49/15 fen, with no rounding. | `new_amount_independent`, `wage_boundaries` |
| The existing-employer branch returns no amount for missing prior payroll, zero total contributory wages or zero insured person-months. Distinct synthetic records test the calendar-year switch. | `prior_unusable`, `year_change` |

A missing result calls for checking the applicable period, contribution interval, days and records. It cannot by itself establish grounds for denial. Guangdong's substitute basis addresses the local scenario only. Other jurisdictions still require review.
