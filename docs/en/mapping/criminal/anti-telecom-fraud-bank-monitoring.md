## Anti-Telecom Fraud Law Art. 18: monitoring of abnormal accounts and suspicious transactions, unified system and information use limits

[Anti-Telecom and Online Fraud Law of the PRC, Article 18](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01).

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring` · namespace `CnLaw.Semantics.AntiTelecomFraud.BankMonitoring`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Performance under para. 1 | A covered institution strengthens monitoring and sets up and improves the mechanism. | `art18_monitoring_system_iff`, `art18_monitoring_system_negated_iff`, `art18_monitoring_system_edges` |
| Performance under para. 2 | PBOC coordinates the unified system and improves reporting with the public security department of the State Council. | `art18_unified_system_iff`, `art18_unified_system_negated_iff`, `art18_unified_system_edges` |
| Performance under para. 3 | Covered institutions identify abnormal accounts or suspicious transactions and take necessary precautions. | `art18_preventive_measures_iff`, `art18_preventive_measures_negated_iff`, `art18_preventive_measures_edges` |
| Permission | Covered institution, monitoring under paragraph 1 and necessary information of the specified kind. | `art18_collection_permission_iff`, `art18_collection_permission_negated_iff`, `art18_collection_permission_edges` |
| Collection outside this permission | Actual collection with this permission ruled out. | `art18_collection_beyond_permission_iff`, `art18_collection_beyond_permission_negated_iff`, `art18_collection_beyond_permission_edges` |
| Prohibition | Covered information, another purpose and no customer authorization. | `art18_use_prohibition_iff`, `art18_use_prohibition_negated_iff`, `art18_use_prohibition_edges` |
| Violation | The prohibited use actually occurs. | `art18_use_violation_iff`, `art18_use_violation_negated_iff`, `art18_use_violation_edges` |
| Limits | No collection and no use exclude both adverse findings. Authorization excludes this specific prohibition. | `art18_no_collection_or_use`, `art18_authorized_excludes_this_prohibition` |

The first three paragraphs track the monitoring mechanism, the unified system and reporting arrangements, and risk-based measures. A negative result can reflect an absent prerequisite or missing performance.

Paragraph 4 permits banks and other banking financial institutions and non-bank payment institutions to collect necessary transaction and device location information while monitoring under paragraph 1. Actual collection is separate. Collection falls outside this permission only if it occurs and the grounds for permission are ruled out. Other legal grounds remain open.

For each proposed or actual use, check the origin and type of information, the purpose and customer authorization for that purpose. Using covered information beyond combating telecom and online fraud without authorization is prohibited. A violation additionally requires actual use. Coverage, necessity and valid authorization require independent findings.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json`](../../../../data/semantic_coverage/anti-telecom-fraud-bank-monitoring.json).
