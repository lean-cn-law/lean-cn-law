## Black Soil Protection Law Art. 11: Science and Technology Support for Black Soil Protection

Article 11 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has four paragraphs covering science and technology support capacity and collaborative breakthroughs, technical training and guidance, encouraging various entities to provide technical services, and international cooperation and exchange.

Module `CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`, namespace `CnLaw.Semantics.BlackSoil.ScienceAndTechnologySupport`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11 para. 1 | Strengthen S&T support capacity ∧ key support for innovation ∧ encourage collaborative breakthroughs ∧ encourage/support research and application → para. 1 holds. | `art11_paragraph1_iff`, `art11_paragraph1_negated_iff`, `art11_paragraph1_edges` |
| Art. 11 para. 2 | Technical training ∧ guidance services → para. 2 holds. | `art11_paragraph2_iff`, `art11_paragraph2_negated_iff`, `art11_paragraph2_edges` |
| Art. 11 para. 3 | Encourage various entities to provide services ∧ services related to black soil protection → para. 3 holds. | `art11_paragraph3_iff`, `art11_paragraph3_negated_iff`, `art11_paragraph3_edges` |
| Art. 11 para. 4 | Support international cooperation ∧ support international exchange → para. 4 holds. | `art11_paragraph4_iff`, `art11_paragraph4_negated_iff`, `art11_paragraph4_edges` |

**Not included.** Specific findings on S&T support, training/guidance, technical services and international cooperation are left to external facts or authoritative interpretation; "etc." is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-science-technology-support.json`](../../../../data/semantic_coverage/black-soil-science-technology-support.json).
