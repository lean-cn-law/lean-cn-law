## Rural Revitalization Promotion Law Art. 72: Departmental Supervision of Inputs and Funds

Article 72 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) requires development and reform, finance, agriculture and rural affairs, audit and other departments of people's governments at or above the county level, according to their respective duties, to supervise the implementation of the priority guarantee mechanism for agriculture and rural inputs, the use of rural revitalization funds, and their performance.

Module `CnLaw.Semantics.Economic.RuralRevitalization.Supervision`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.Supervision`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 72 | Supervision of priority guarantee mechanism implementation ∧ supervision of fund use ∧ supervision of fund performance all hold → Art. 72 holds. | `art72_iff`, `art72_negated_iff`, `art72_edges` |

**Not included.** The supervisory subjects (development and reform, finance, agriculture and rural affairs, audit and other departments of county-level and above people's governments) and the division of duties and scope under "according to their respective duties" and "performance and other matters" are left to external facts or authoritative interpretation; department types are not separately gated, and "other matters" is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.Supervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第072条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-supervision.json`](../../../../data/semantic_coverage/rural-revitalization-supervision.json).
