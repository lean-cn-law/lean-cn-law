## How are work safety reports handled and when must responsibility be investigated?

Module `CnLaw.Semantics.Social.SafetyOversight.ReportsAndInquiry`, namespace `CnLaw.Semantics.SafetyOversight.ReportsAndInquiry`.

The [Work Safety Law of the People’s Republic of China](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml) (`cn_06_016`) is cited in the [text amended on 2021-06-10, effective 2021-09-01](https://www.jyg.gov.cn/yjj/zwxxgk/zc/zcfg/art/2025/art_82287695941c47e8979e05325f794859.html). The [decision of 2026-11-06](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html) took effect upon promulgation and changed only Article 8 paragraph 1 of this law, leaving all cited provisions unchanged. On 2026-12-19 the quotations in the Ministry of Emergency Management text matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/安全生产法`.

Each assessment concerns one matter. A regulator is a department responsible for work safety supervision. Enter unresolved or conflicting evidence as undetermined. An incorrect or unconfirmed actor leaves the assessment for that actor open. A negative result concerns only the condition tested and establishes no exemption.

| Article.paragraph | Facts and effects | Theorems |
| --- | --- | --- |
| 73.1 | A written record is required after acceptance and verification. Denied acceptance coupled with confirmed post-acceptance verification leaves the result open. | `safety_record_stages` |
| 73.1 | Referral requires both lack of responsibility and a need for another competent department to investigate and handle the matter. | `safety_referral_conditions` |
| 73.2 | A report involving death requires the government at county level or above to organize an inquiry and response. Referral can also apply. | `safety_death_review` |
| 74.1 | Any entity or individual may report a hazard or work safety violation to a responsible regulator. The hazard need not be major. | `safety_right_either_ground` |
| 75.1 | A residents’ or villagers’ committee discovering either condition at a business within its area must report to the local government or relevant department. Unconfirmed identity leaves the duty open. | `safety_local_discovery`, `safety_committee_unconfirmed` |
| 76.1 | Governments at county level or above and their relevant departments reward persons who earned merit by reporting a major hazard or a work safety violation. Reporting an ordinary hazard alone falls outside these grounds even with merit. | `safety_merit_required`, `safety_ordinary_hazard` |
| 78.2 | After a penalty decision against a business, the regulator has 7 working days to disclose it in the supervisory disclosure system. Missing counts leave timing open unless the order of events is disproved. | `safety_publication_window`, `safety_publication_missing`, `safety_publication_edges` |
| 87.1 | Once an investigation finds a business’s work safety accident attributable to fault, the unit’s responsibility must be established and pursued under law. Responsibility of the administrative department charged with review, approval and supervision must also be investigated. Uncertainty about that department leaves the first duty intact. | `safety_parallel_inquiries` |
| 88.1 | No entity or individual may obstruct or interfere with lawful accident investigation and handling. Interference alone is prohibited even before a finding of responsibility. | `safety_inquiry_protection`, `safety_inquiry_before_finding` |

Article 78 paragraph 2 tests the timing of an actual disclosure. Counting starts the day after the decision and includes the 7th working day. The applicable calendar supplies the number of complete working days through the day before disclosure. Later on the decision date the count is 0. On working days 6, 7 and 8 the counts are 5, 6 and 7. Even a rest day immediately after working day 7 is too late. A positive count combined with a denial that disclosure followed the decision leaves the result open.

A report alone establishes neither acceptance, a penalty nor an accident. Merit, hazard severity, lawfulness of the investigation and findings of responsibility require external evidence. The proofs cover only the specified clauses and tests. They do not determine reward procedures, public interest litigation, liability for dereliction of duty or individual penalties.
