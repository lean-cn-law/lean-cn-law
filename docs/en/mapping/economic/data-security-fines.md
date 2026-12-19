## Overlapping fines for responsible personnel under the Data Security Law

[Data Security Law](https://www.cac.gov.cn/2021-06/11/c_1624994566919140.htm), adopted 10 June 2021 and effective 1 September 2021, Arts. 45 and 48. [DataSecurityFines.lean](../../../../CnLaw/Semantics/Economic/MarketRegulation/DataSecurityFines.lean) uses fen. `source_locations` checks the in-force markers of all four paragraphs in national module S061. The table gives inclusive amounts in **units of CNY 10,000**. Personnel are the managers directly in charge and other directly responsible persons, checked individually. The actor may be an organization or individual.

| Established violation | Actor's fine | Personnel fine | Proof |
|---|---|---|---|
| Art. 45(1), breach of protection duties under Arts. 27, 29 or 30. Refusal to remedy or serious consequences trigger the higher tier | Optional 5–50, then mandatory 50–200 | Optional 1–10, then mandatory 5–20 | `trigger_diff_iff`, `omission_iff` |
| Art. 45(2), breach of the national core data management regime endangering national sovereignty, security and development interests | Mandatory 200–1,000 | No separate band in this paragraph | `core_amount_iff`, `unlisted_iff` |
| Art. 48(1), refusal to cooperate with lawful data retrieval under Art. 35 | Mandatory 5–50 | Mandatory 1–10 | `noncooperation_iff` |
| Art. 48(2), unauthorized provision to foreign judicial or law enforcement authorities in violation of Art. 36. Serious consequences trigger the higher tier | Optional 10–100, then mandatory 100–500 | Optional 1–10, then mandatory 5–50 | `trigger_diff_iff`, `personnel_intersection_iff` |

Within each two-tier rule, both endpoints rise strictly (`endpoints_increase`). Actor bands meet at just one endpoint (`actor_intersection_iff`, `actor_order`). Personnel bands overlap from CNY 50,000 to 100,000. Selecting CNY 100,000 in the ordinary tier and 50,000 in the higher tier gives a difference of CNY 50,000. By `personnel_gap` and `attainable_gap_iff`, the possible nonnegative differences are exactly 0 through CNY 50,000 in one-fen steps. Only this pair attains the maximum. CNY 10,000 in the ordinary tier and 50,000 in the higher tier also fit.

This tests [economic law screening item 35](../../../../reports/national_300_semantic_audit/05_economic.md) (`4f55cd5c2a78`). Both orderings are possible. The intervals alone establish neither an inevitable reversal in actual cases nor a legislative defect. Input `none` represents omission of an optional fine. A proposed fine of zero never passes (`zero_never_accepted`). Output `none` from `check` means that the paragraph specifies no separate personnel band. Other liability requires separate analysis.

Each established violation is tested independently. Art. 35 retrieval conditions, the parties, data location and approval under Art. 36, serious consequences and responsibility are verified externally. The model does not combine liabilities or determine general mitigation, exemptions, discretion standards, nonmonetary measures or criminal liability.
