---

## Client orders, trade confirmations and record retention at securities firms

Module `CnLaw.Semantics.CivilCommercial.SecuritiesBrokerage.ClientOrders`, namespace `CnLaw.Semantics.SecuritiesBrokerage.ClientOrders`.

The [Securities Law of the People's Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`) was revised and promulgated on 2019-12-28 and took effect on 2020-03-01. The [Ministry of Commerce database](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=69345) lists it as in force. On 2026-12-19 the passages below matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/证券法`. A search of the National People's Congress website found no amendment or repeal adopted after 2026-08-28.

| Provision | Question and boundary | Proof |
| --- | --- | --- |
| 132.1 | A broker must have standard order forms available. Another order method also requires a record. Uncertainty over the method leaves the first duty intact. | `brokerage_form_and_record` |
| 132.2 | The firm must keep client order records for the prescribed period. Unverified performance leaves any failure unresolved. | `brokerage_retention_failure` |
| 132.2, 133.1 | An accepted order requires retention even when execution is uncertain. Execution triggers preparation and delivery of a compliant confirmation to the client. | `brokerage_fill_split` |
| 133.1 | After execution, either defective preparation or missing delivery suffices for incomplete performance. No shortfall can also mean no execution. | `brokerage_report_incomplete`, `brokerage_report_no_shortfall` |
| 134.2 | The prohibition covers a firm allowing another person to participate directly in centralized securities trading in its name. Unauthorized use alone lacks permission. | `brokerage_name_access_bounds` |
| 135 | A promise of returns or compensation for client trading losses suffices on its own. Both must be ruled out for a negative finding. | `brokerage_promise_alternatives` |
| 136.2 | A staff member can privately accept a client's securities order even when the firm has denied permission to use its name. Private acceptance itself triggers the prohibition. | `brokerage_staff_acceptance`, `brokerage_separate_actors` |
| 137.2 | Account opening documents, order and trade records, and information relating to internal management or business operations require at least 20 years. A term of 19 falls short, 20 and 21 meet the floor, and a missing term remains unresolved. | `brokerage_retention_years`, `brokerage_retention_unknown`, `brokerage_twenty_year_boundary` |
| 132.2, 133.1, 137.2 | An unfilled order with no confirmation prepared or delivered carries no confirmation duty. Any proposed order retention period under 20 years still falls short. | `brokerage_unfilled_order` |

An unconfirmed actor or situation leaves the case unresolved. The comparison under Articles 132 and 133 concerns accepted orders and implies no exemption for other orders. If confirmed non-execution conflicts with evidence of compliant preparation or delivery for the same order, both the confirmation duty and any shortfall remain unresolved. Retention still applies. This is an evidence convention. Delivery does not prove compliant preparation. The model does not assess delay, sanctions or full liability of the firm.

The proposed term is measured in complete calendar years without a fixed day conversion. The minimum determines neither dates nor authority to destroy records. The model excludes execution and reconciliation rules in Article 133, discretionary mandates in Article 134, Article 136 paragraph 1 and the access and anti-concealment rules in Article 137.
