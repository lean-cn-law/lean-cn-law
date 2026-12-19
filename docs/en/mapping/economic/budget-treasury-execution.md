## When may a treasury refund be processed?

Module `CnLaw.Semantics.Economic.Budget.TreasuryExecution`, namespace `CnLaw.Semantics.Budget.TreasuryExecution`.

[Budget Law of the People’s Republic of China](https://sjj.beijing.gov.cn/zwxx/zcwj/xflfg/202611/t20261103_4930559.html) (`cn_05_019`), [second amendment promulgated and effective on 2018-12-29](https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7106187/index.html). The [NPC list](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=18) records this edition. A search on 2026-12-19 found no later amendment adopted after 2026-08-28. The quoted passages match the fixed mirror `lexifina/china-law@8cfb75cf/法律/预算法`.

| Provision | Test and boundary | Proof |
| --- | --- | --- |
| 55(1) | Collection by the responsible body must comply with laws and administrative regulations, be timely and be in full. Full but late collection fails the first sentence. | `budget_collection_test` |
| 56(2) | For specified dedicated funds, express statutory provision or State Council approval suffices as a basis, even if the other is unknown. The proposed account must still conform to State Council rules. | `budget_account_conditions`, `budget_account_alternatives` |
| 57(1) | Disbursement by the finance department must be timely, in full and compliant with laws, administrative regulations and rules of the State Council’s finance department. If only compliance with the last is unknown, the result remains open. | `budget_disbursement_test`, `budget_disbursement_scope` |
| 59(4) | For deposited treasury funds, this bar requires absence of consent from the same-level finance department and absence of contrary provisions in both law and administrative regulations. Uncertainty about the latter exception alone leaves the bar unresolved. Removing this bar confers no power. | `budget_control_bar`, `budget_control_pending` |
| 60(1) | Deposit plus a refund requirement under a law, administrative regulation or State Council decision triggers the first sentence. The finance department or its authorized body must act promptly. An expenditure item cannot be processed as a refund. Even with a decision requiring refund, the model retains that prohibition and leaves handling unresolved. With expenditure ruled out, an authorized handler must act promptly. | `budget_refund_sources`, `budget_refund_handler`, `budget_refund_collision`, `budget_refund_delegate` |
| 63(1) | Either withholding or using budget revenue due for remittance by a department or unit triggers the prohibition. Proper, timely and full collection does not excuse subsequent use even without withholding. | `budget_revenue_use`, `budget_collection_then_use` |

Each test concerns one transaction. Conflicting evidence on a fact is entered as unknown. For collection, disbursement, refund handling and revenue use, an unconfirmed or ineligible actor leaves the actor-specific result open. The refund prohibition is assessed separately. Simultaneous indications for refund and expenditure are a synthetic test of conflicting inputs. No statutory defect is inferred.

Timeliness, full payment, authority and compliance require external verification. See the [Implementing Regulations](https://app.www.gov.cn/govdata/gov/202008/20/461993/article.html), effective 2020-10-01 under Article 97. Article 52 requires Ministry of Finance approval to open or change an account. Article 68 separately addresses refund approval. The tests do not determine actual approval, completion, liability or compliance with the remaining clauses.
