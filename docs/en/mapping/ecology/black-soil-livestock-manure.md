## Black Soil Protection Law Art. 19: Harmless Treatment and Resource Utilization of Livestock Manure

Article 19 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has two paragraphs covering obligations of livestock breeding entities and individuals regarding harmless treatment and resource utilization of manure, the focus on local/nearby return to fields and green circular planting-breeding agriculture, and support duties of county-level and above governments.

Module `CnLaw.Semantics.Ecology.BlackSoil.LivestockManure`, namespace `CnLaw.Semantics.BlackSoil.LivestockManure`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19 para. 1 | Harmless treatment ∧ resource utilization ∧ local/nearby field return focus ∧ green circular agriculture → para. 1 holds. | `art19_paragraph1_iff`, `art19_paragraph1_negated_iff`, `art19_paragraph1_edges` |
| Art. 19 para. 2 | Supports harmless treatment ∧ supports resource utilization → para. 2 holds. | `art19_paragraph2_iff`, `art19_paragraph2_negated_iff`, `art19_paragraph2_edges` |

**Not included.** Specific findings on harmless treatment, resource utilization and the field-return focus are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.LivestockManure`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LivestockManure.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; 20/20 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-livestock-manure.json`](../../../../data/semantic_coverage/black-soil-livestock-manure.json).
