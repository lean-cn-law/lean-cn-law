## Employment contract performance, termination and remedies

Module `CnLaw.Semantics.Social.LaborContractExit.PerformanceAndRemedies`, namespace `CnLaw.Semantics.Social.LaborContractExit.PerformanceAndRemedies`.

[Labor Contract Law of the People's Republic of China and amending decision](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html) (cn_06_018), amendment promulgated 2012-12-28 and effective 2013-07-01. On 2026-12-19 we checked the quotations against the Beijing municipal government text and found they matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/劳动合同法`. The search found no amendment adopted after 2026-08-28. The [2026-11-06 decision amending fifteen laws](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html) did not affect this law.

For one employment relationship, the model distinguishes breach, permission to terminate, severance and damages for unlawful termination. Each test concerns only the specified ground. Facts can be established, disproved or unresolved. A disproved prerequisite defeats that ground. Missing evidence leaves the result open when it could change the outcome.

| Provision | Test and boundary | Proof |
| --- | --- | --- |
| 32 para. 1 | Refusing an improper command or a forced hazardous assignment from the employer's management does not constitute breach. An unconfirmed or mismatched role leaves the test open. Failure to qualify does not establish breach. | `exit_refusal_test` |
| 33 | Changes to the employer's name, legal representative, principal officer or investor do not themselves affect performance. An unconfirmed employer, an unknown detail or an unlisted change leaves the result open. | `exit_detail_effect` |
| 36 | Negotiated assent to the same proposal permits termination even before the parties carry it out. | `exit_mutual_permission` |
| 44 items 1, 4 | An extension or other impediment blocks termination by expiry despite the agreed end date. The impediment is assessed externally, see Article 45. A lawful declaration of employer bankruptcy independently triggers termination. | `exit_expiry_ground`, `exit_bankruptcy_independent` |
| 46 item 2 | With agreement and actual termination, employer initiation triggers severance under this item. Employee initiation alone fails this test. Unknown initiation leaves it open. | `exit_negotiated_pay_test`, `exit_initiator_difference` |
| 46 item 5 | When a fixed-term contract ends by expiry, the exception requires an offer to maintain or improve agreed terms and the worker's refusal. An offer on worse terms leaves severance due even if refusal is unknown. | `exit_expiry_pay_test`, `exit_renewal_exception` |
| 48 | After unlawful termination by the employer, a request for performance despite impossibility satisfies both textual conditions. Impossibility independently triggers damages under the second clause, so only damages apply then. A request with feasible performance requires performance. No request triggers damages. With a request and unknown feasibility, the first condition is met, while the second condition and both duties remain unresolved. | `exit_clause_conditions`, `exit_clause_overlap`, `exit_remedy_split`, `exit_impossible_damages` |

The overlap in Article 48 establishes neither cumulative remedies nor a legislative defect. [Labor Dispute Interpretation (II), Articles 16 and 21](https://www.court.gov.cn/fabu/xiangqing/472691.html) (effective 2025-09-01) identifies grounds on which a court may find performance impossible. The existing ContinuedPerformance module checks grounds for that finding. This model takes the finding as input. It covers two items of Article 46 and calculates neither severance under Article 47 nor damages under Article 87.
