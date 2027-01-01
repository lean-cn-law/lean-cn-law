## Black Soil Protection Law Art. 18: Recovery and Utilization of Agricultural Input Packaging and Waste

Article 18 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has two paragraphs covering obligations of agricultural input producers, operators and users regarding recovery, resource utilization or harmless treatment of packaging and waste of pesticides, fertilizers and agricultural film, and support measures by county-level governments.

Module `CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`, namespace `CnLaw.Semantics.BlackSoil.AgriculturalInputWaste`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18 para. 1 | Lawful recovery ∧ resource utilization or harmless treatment ∧ no arbitrary discarding ∧ pollution prevention → para. 1 holds. | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| Art. 18 para. 2 | County government takes measures ∧ supports recovery and utilization/treatment → para. 2 holds. | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |

**Not included.** Specific findings on recovery, utilization/treatment and pollution prevention are left to external facts or authoritative interpretation; "other agricultural inputs" is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; 20/20 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-agricultural-input-waste.json`](../../../../data/semantic_coverage/black-soil-agricultural-input-waste.json).
