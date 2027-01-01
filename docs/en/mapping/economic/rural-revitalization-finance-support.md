## Rural Revitalization Promotion Law Art. 62: Special Funds and Rural Revitalization Funds

Article 62 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has three paragraphs: paragraph 1 requires relevant special funds and funds established by governments at or above the county level to strengthen support for rural revitalization according to regulations; paragraph 2 supports market-oriented establishment of rural revitalization funds focusing on rural industry development and public infrastructure; paragraph 3 requires local governments at or above the county level to optimize the rural business environment, encourage innovative investment and financing methods, and guide social capital to rural areas.

Module `CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 62 para. 1 | Regulated management and use of special funds ∧ strengthened support for rural revitalization → para. 1 holds. | `art62_paragraph1_iff`, `art62_paragraph1_negated_iff`, `art62_paragraph1_edges` |
| Art. 62 para. 2 | Support for market-oriented fund establishment ∧ focus on rural industry and public infrastructure → para. 2 holds. | `art62_paragraph2_iff`, `art62_paragraph2_negated_iff`, `art62_paragraph2_edges` |
| Art. 62 para. 3 | Optimizing rural business environment ∧ encouraging innovative investment and financing ∧ guiding social capital to rural areas → para. 3 holds. | `art62_paragraph3_iff`, `art62_paragraph3_negated_iff`, `art62_paragraph3_edges` |

**Not included.** Whether each requirement is met, and the meaning of "relevant regulations", "market-oriented manner" and "focus on", are left to external facts or authoritative interpretation; paragraph 1 is split into regulated management/use and strengthened support to preserve the "according to regulations" element.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第062条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-finance-support.json`](../../../../data/semantic_coverage/rural-revitalization-finance-support.json).
