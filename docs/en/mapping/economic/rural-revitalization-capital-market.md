## Rural Revitalization Promotion Law Art. 64: Multi-Tier Capital Market and Agricultural Futures

Article 64 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires the State to improve the multi-tier capital market, promote equity financing for agriculture-related enterprises through multiple channels, develop and regulate the bond market, promote multiple financing methods for agriculture-related enterprises, enrich agricultural product futures varieties, and give play to the futures market's price discovery and risk diversification functions.

Module `CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 64 | Improving the multi-tier capital market ∧ promoting equity financing ∧ developing and regulating the bond market ∧ promoting multiple financing methods ∧ enriching agricultural futures varieties ∧ giving play to price discovery and risk diversification → Art. 64 holds. | `art64_iff`, `art64_negated_iff`, `art64_edges` |

**Not included.** Whether each task is performed, and the meaning of "multi-tier capital market", "multiple methods" and "price discovery and risk diversification functions", are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第064条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-capital-market.json`](../../../../data/semantic_coverage/rural-revitalization-capital-market.json).
