## Anti-Food Waste Law Arts. 24–27, 31–32: Kitchen Waste Reduction, Nutrition/Support, Reporting, Local Measures and Commencement (Thematic Batch)

[Anti-Food Waste Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html) (`cn_04_074`, [Presidential Order No. 78](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=88907), promulgated and effective on 2021-04-29).

Module `CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions` · namespace `CnLaw.Semantics.FoodWaste.FinalProvisions`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Art. 24 | Check lawful source reduction for organisations, households and individuals generating kitchen waste. | `art24_iff`, `art24_negated_iff`, `art24_edges` |
| Art. 25 | Check monitoring, nutrition education, guidance on diet and the aim of reducing disease risk. | `art25_iff`, `art25_negated_iff`, `art25_edges` |
| Art. 26(1) | Check measures by governments at or above county level to support research and development against waste. | `art26_support_iff`, `art26_support_negated_iff`, `art26_support_edges` |
| Art. 26(2) | Relevant government purchases must help prevent waste. A separate proof covers every out-of-scope case. | `art26_procurement_iff`, `art26_procurement_negated_iff`, `art26_procurement_edges`, `art26_procurement_outside` |
| Art. 26(3) | Check implementation and orientation of national tax policies. | `art26_tax_iff`, `art26_tax_negated_iff`, `art26_tax_edges` |
| Art. 27, sentence 1 | Check the right to report discovered waste to a relevant authority. | `art27_report_right_iff`, `art27_report_right_negated_iff`, `art27_report_right_edges` |
| Art. 27, sentence 2 | Upon receipt the authority must act promptly and lawfully. | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| Art. 31 | Check local measures based on circumstances and needs in the listed provincial areas, cities divided into districts and autonomous prefectures. | `art31_iff`, `art31_negated_iff`, `art31_edges` |
| Art. 32 | Check commencement from promulgation inclusive. Invalid dates remain undetermined. | `art32_iff`, `art32_negated_iff`, `art32_edges` |

This topic covers Articles 24–27 and 31–32. The duties in Article 24, Article 26(2) and the second sentence of Article 27 depend respectively on generating kitchen waste, relevant government procurement and receipt of a report by a department or organ. When the trigger is absent, a positive result means only that the duty was not triggered. A negative result requires both an established trigger and disproved performance.

For Article 26(2), a procurement known to help prevent waste satisfies the condition even if its status as government procurement is uncertain. If scope is uncertain and the benefit is disproved or unknown, the condition remains undetermined.

| Relevant government procurement | Helps prevent waste | Does not meet the requirement | Benefit uncertain |
| --- | --- | --- | --- |
| Yes | Established | Negated | Undetermined |
| No | Established | Established | Established |
| Uncertain | Established | Undetermined | Undetermined |

Article 25 treats reducing disease risk as an aim of nutrition work, without requiring evidence of a fall in incidence. Article 26(1) and (3) address support measures and national tax policies respectively. Article 27 distinguishes the right to report to the relevant authorities from their handling duty on receipt. Article 31 is limited to the listed localities. Classification of purchases, performance, specific taxes and handling deadlines remain matters for external evidence and interpretation.

[`data/semantic_coverage/food-waste-final-provisions.json`](../../../../data/semantic_coverage/food-waste-final-provisions.json).
