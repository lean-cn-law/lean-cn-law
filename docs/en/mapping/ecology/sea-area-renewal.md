---

## Sea Area Use Administration Law · Renewal, expiry and removal

The [PRC Law on the Administration of the Use of Sea Areas](https://www.shanghai.gov.cn/nw42629/20200823/0001-42629_1268825.html) was [adopted and promulgated on 2001-10-27](https://www.mfa.gov.cn/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hysyxgfl/202303/P020230313591039690900.pdf). It took effect on 2002-01-01 under Article 54 (`cn_07_013`).
The [Lean module](../../../../CnLaw/Semantics/Ecology/SeaAreaUse/Renewal.lean) is `CnLaw.Semantics.Ecology.SeaAreaUse.Renewal`. The theorem namespace is `CnLaw.Semantics.SeaAreaUse.Renewal`.

A holder stops using the sea area at expiry but leaves a structure that may affect another project. With no renewal application, the right ends under Article 29(1) and removal is required under Article 29(2). Continued use is absent under Article 45. Article 47 may still apply. Failure to remove as required and refusal after the ordered deadline are separate issues.

| Provision | Test and boundary | Public theorems |
| --- | --- | --- |
| Art. 26, sentence 1 | For a holder seeking continued use who has applied, count back two calendar months and include the cutoff date. Where no corresponding date exists, the model uses month end. Missing, invalid or out-of-calendar dates leave timing open. | `timely_iff`, `missing_dates`, `february_edges`, `calendar_witnesses` |
| Art. 26, sentence 2 | For an application within this provision, check recovery for public interest and national security separately. The absence of a duty to approve does not establish actual refusal. | `must_approve_iff` |
| Art. 29(1) | At expiry, the right ends under this paragraph if no application was made or the application was legally unsuccessful. An unverified filing leaves its hypothetical outcome unused. | `lapses_iff`, `obligation_is_not_outcome` |
| Art. 29(2) | For each facility or structure, check termination and either risk of marine pollution or interference with other sea use projects. | `removal_iff` |
| Art. 45 | An Article 26 violation, expiry, missing formalities and continued use jointly trigger an order and the option of a fine. Refusal triggers treatment as unlawful occupation. | `continued_iff`, `liability_split` |
| Art. 47 | Failure to discharge the removal duty triggers an order with a deadline. Refusal after that deadline triggers a fine and removal by a commissioned party at the former holder’s expense. | `enforcement_iff`, `lapse_to_enforcement`, `refusal_edges` |

**Boundary cases and review questions**

- For an April 30 expiry the model uses February 29 in 2024 and February 28 in 2025. February 29 in 2025 is invalid. Filing on 2026-07-31 for expiry on 2026-09-30 is one day late despite a 61-day interval. Filing on 2023-01-31 for expiry on 2023-03-31 is timely despite a 59-day interval. The [Changdao licensing inventory](https://www.changdao.gov.cn/col/col49557/art/2026/art_8a93b4011dd57b69bafcba7866d16992.html) quotes Article 30 of the Shandong regulation in terms of sixty days. These examples establish only a calendar difference. Local applicability, month-end conventions, holidays and extensions require review.
- [Articles 25 and 28 of the administrative provisions on sea use rights](https://www.mfa.gov.cn/web/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hysyxgfl/202303/P020230313590905607572.pdf) distinguish submission to a reviewing authority from decision by the original approving government. Verify filing status, late submission and receipt externally. [Article 50 of the Administrative Licensing Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_3f97055b34d241dbaba5d4a81757901f.html) preserves special deadlines and addresses deemed renewal after agency silence. Its applicability and effect require separate findings. A missing written decision alone cannot establish non-approval.
- Article 45 permits an initial additional fine up to CNY 10,000. The [existing amount proof](../../../../CnLaw/Semantics/Administrative/FixedFines/Ecology.lean) takes the stage as given. This model checks the trigger and refusal. Under Article 47 the ordinary fine is mandatory. In whole fen, 1 and 5,000,000 pass while 0 and 5,000,001 fail. Missing the deadline alone cannot establish refusal.

The scope is ordinary sea use. Renewal fees and relief, early recovery under Article 30, subsequent penalties for unlawful occupation, actual removal costs and cumulative sanctions are outside scope. The Article 45 referral in the Island Protection Law ([national screening item 14](../../../../reports/national_300_semantic_audit/07_ecological_environment.md#L187)) and independent Norm comparison remain open.
