## Rural Revitalization Promotion Law Art. 66: Agricultural Insurance System

Article 66 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has two paragraphs: paragraph 1 requires the State to establish a multi-tier agricultural insurance system, improve the policy-based agricultural insurance scheme, encourage commercial insurers to conduct agricultural insurance business, and support farmers and agricultural business entities in lawfully conducting mutual cooperative insurance; paragraph 2 requires governments at or above the county level to take premium subsidy and other measures, support insurers in appropriately increasing insurance varieties, expand agricultural insurance coverage, and promote agricultural insurance development.

Module `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 66 para. 1 | All four agricultural insurance system and policy tasks hold → para. 1 holds. | `art66_paragraph1_iff`, `art66_paragraph1_negated_iff`, `art66_paragraph1_edges` |
| Art. 66 para. 2 | Premium subsidy and other measures ∧ support for increasing varieties ∧ expanded coverage ∧ promoted development → para. 2 holds. | `art66_paragraph2_iff`, `art66_paragraph2_negated_iff`, `art66_paragraph2_edges` |

**Not included.** Whether each task is performed, and the meaning of "multi-tier", "policy-based agricultural insurance", "appropriately" and "coverage", are left to external facts or authoritative interpretation; "premium subsidy and other measures" is a non-exhaustive list.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第066条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-agricultural-insurance.json`](../../../../data/semantic_coverage/rural-revitalization-agricultural-insurance.json).
