## Black Soil Protection Law Art. 3: Black Soil Protection Policy and Objectives

Article 3 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that the State implements scientific and effective black soil protection policies, guarantees fiscal investment, comprehensively adopts engineering, agronomic, agricultural machinery and biological measures, protects excellent black soil production capacity, and ensures that total quantity does not decrease, functions do not degrade, quality improves and production capacity is sustainable.

Module `CnLaw.Semantics.Ecology.BlackSoil.PolicyAndObjectives`, namespace `CnLaw.Semantics.BlackSoil.PolicyAndObjectives`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 | Policy ∧ fiscal investment ∧ four measure types ∧ protect production capacity ∧ no decrease in quantity ∧ no functional degradation ∧ quality improvement ∧ sustainable capacity → Art. 3 holds. | `art3_iff`, `art3_negated_iff`, `art3_edges` |

**Not included.** Specific findings on policy effectiveness, fiscal investment, engineering/agronomic/machinery/biological measures and quantity, function, quality and capacity objectives are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.PolicyAndObjectives`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PolicyAndObjectives.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-policy-objectives.json`](../../../../data/semantic_coverage/black-soil-policy-objectives.json).
