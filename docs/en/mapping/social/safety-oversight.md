## When is penalty disclosure timely, and what can be decided before an accident is classified?

Module `CnLaw.Semantics.Social.SafetyOversight.ReportsAndInquiry`, namespace `CnLaw.Semantics.SafetyOversight.ReportsAndInquiry`.

The [Work Safety Law of the People’s Republic of China](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml) (`cn_06_016`) is cited in the [text amended on 2021-06-10, effective 2021-09-01](https://www.jyg.gov.cn/yjj/zwxxgk/zc/zcfg/art/2025/art_82287695941c47e8979e05325f794859.html). The [decision of 2026-11-06](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html) took effect upon promulgation and changed only Article 8 paragraph 1 of this law, leaving all cited provisions unchanged. On 2026-12-19 the quotations in the Ministry of Emergency Management text matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/安全生产法`.

Each assessment concerns one matter. A regulator is a department responsible for work safety supervision. Enter unresolved or conflicting evidence as undetermined. An incorrect or unconfirmed actor leaves the assessment for that actor open. A negative result concerns only the condition tested and establishes no exemption.

Only Article 78 is newly covered. Articles 73, 87 and 88 supplement existing proofs. See [inspection and reporting](workplace-safety-reports.md) for referrals, fatal reports, reporting rights, committee duties and rewards, and [accident investigations](accident-oversight.md) for departmental inquiries and the prohibition on obstruction or interference.

For Article 73(1), `investigated` in the earlier model records completion of a check. Here `verified` requires a check after acceptance. Neither requires the allegation to be true. For a confirmed regulator, a check can coexist with nonacceptance, so the earlier model returns a negative result for the written duty. A confirmed post-acceptance check conflicts with nonacceptance and leaves the duty undetermined. All other identical codes give equal results, but the evidence fields are not interchangeable.

| Article.paragraph | Facts and effects | Theorems |
| --- | --- | --- |
| 73.1 | A written record is required after acceptance and verification. Denied acceptance coupled with confirmed post-acceptance verification leaves the result open. | `safety_record_stages`, `safety_record_after_acceptance` |
| 78.2 | After a penalty decision against a business, the regulator has 7 working days to disclose it in the supervisory disclosure system. Missing counts leave timing open unless the order of events is disproved. | `safety_publication_window`, `safety_publication_missing`, `safety_publication_edges`, `safety_publication_pending` |
| 87.1 | Once an investigation finds a business’s work safety accident attributable to fault, the unit’s responsibility must be established and pursued under law. Responsibility of the administrative department charged with review, approval and supervision must also be investigated. Uncertainty about departmental duties leaves the first duty intact. Evidence of misconduct does not affect the trigger for investigating the department. | `safety_parallel_inquiries`, `safety_unit_and_department` |
| 88.1 | No entity or individual may obstruct or interfere with lawful accident investigation and handling. While both Article 87 duties remain undetermined pending classification, either act suffices. If both are absent the result is negative. All remaining combinations are undetermined. | `safety_inquiry_before_finding`, `safety_protection_pending` |

Article 78 paragraph 2 tests the timing of an actual disclosure. Counting starts the day after the decision and includes the 7th working day. The applicable calendar supplies the number of complete working days through the day before disclosure. Later on the decision date the count is 0. On working days 6, 7 and 8 the counts are 5, 6 and 7. Even a rest day immediately after working day 7 is too late. A positive count combined with a denial that disclosure followed the decision leaves the result open.

Acceptance, the penalty decision, the lawfulness of the investigation and the classification of the accident require separate evidence. The proofs do not determine liability for misconduct or individual penalties.
