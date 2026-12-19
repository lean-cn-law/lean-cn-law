---

## Grassland Law, Arts. 49, 66, 67 and 68 — destruction of vegetation in fragile areas and restoration liability

[PRC Grassland Law](https://flk.npc.gov.cn/), as amended and effective on 29 April 2021 (`cn_07_003`; checked 15 December 2026).
Module `CnLaw.Semantics.Ecology.Grassland.RestorationLiability`, theorem namespace `CnLaw.Semantics.GrasslandRestoration`.
Linked to [legal review claim #447](https://github.com/lean-cn-law/lean-cn-law/issues/447).

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 49 | Any one of desert, semi-desert, severely degraded, desertified, salinized, rocky-desertified, soil-eroded or ecologically fragile grassland falls within the fragile-area scope; digging plants or any other vegetation-destroying activity there is prohibited. | `listedFragile_iff`, `forbiddenActivity_iff` |
| Art. 67 | Once the violation is established, orders to stop, confiscation of illegal property and gains, and optional additional fine are listed as consequences, but a time-limited order to restore vegetation is not listed in Art. 67 itself; compensation for loss is checked separately. | `art67_response_spec`, `destruction_without_restoration` |
| Art. 67 | Fines are measured in fen: with illegal gains, one to five times, both endpoints included, and the gains must be positive (`some 0` is an invalid input and stays undetermined); without illegal gains, up to 50,000 yuan — 5,000,000 fen (50,000 yuan) included and 5,000,001 fen (50,000 yuan plus one fen) excluded. | `art67Fine_iff`, `art67Fine_boundaries` |
| Arts. 66, 67, 68 | Art. 66 for illegal grassland reclamation and Art. 68 for unlawful soil, sand or stone extraction both expressly list “time-limited restoration of vegetation”; Art. 67 itself does not list that consequence, providing a contrast. The fine character also differs: Art. 66’s “并处罚款” is a mandatory concurrent fine, while Arts. 67 and 68 use discretionary “可以并处罚款”. | `neighboring_restoration_contrast` |
| Art. 67 | Two readings answer the same question, “does Art. 67 itself include a restoration obligation?”, each through its own semantic function: the express-effects reading denies it, while the purposive reading affirms restoration. Both are `unverified`, do not enter the current rule set, and reach opposite conclusions. | `art67Candidates_disagree_and_pending` |

Model boundary: fragile-area categories, degradation or desertification levels, illegal gains, loss and criminal-liability findings are external facts; no threshold is invented. The absence of a restoration consequence in Art. 67 describes only that article’s express consequence list and does not exclude supplementation by other laws or general administrative order powers; both candidate readings await legal review and are not classified as legislative defects, interpretive gaps or constructive leave. All theorems are anti-false-positive checks, not defects entered into the ledger, and await legal review. Independent Norm comparison and legal review remain pending.
