## Black Soil Protection Law Art. 1: Legislative Purpose

Article 1 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) states that the Law is enacted to protect black soil resources, steadily restore and improve basic black soil fertility, promote sustainable resource utilization, maintain ecological balance, and safeguard national food security.

Module `CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`, namespace `CnLaw.Semantics.BlackSoil.LegislativePurpose`. It does not duplicate existing `Protection`, `PlanningMonitoring`, `Trade` or `Inspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 | Protect black soil resources ∧ restore/improve basic fertility ∧ sustainable utilization ∧ ecological balance ∧ national food security → Art. 1 purpose holds. | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**Not included.** Specific findings on realisation of the five legislative purposes are left to external facts or authoritative interpretation; this provision states legislative purpose and does not directly create specific rights or obligations.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; 17/17 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-legislative-purpose.json`](../../../../data/semantic_coverage/black-soil-legislative-purpose.json).
