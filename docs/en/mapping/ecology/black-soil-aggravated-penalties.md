## Black Soil Protection Law Art. 35: Aggravated Penalties for Pollution and Soil Erosion

Article 35 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that where black soil pollution or soil erosion is caused, aggravated penalties are imposed respectively according to pollution prevention and soil and water conservation laws and regulations.

Module `CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`, namespace `CnLaw.Semantics.BlackSoil.AggravatedPenalties`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 35 | Where pollution is caused, aggravated penalty under pollution prevention law ∧ where soil erosion is caused, aggravated penalty under soil and water conservation law → Art. 35 holds. | `art35_iff`, `art35_negated_iff`, `art35_edges` |

**Not included.** Specific findings on black soil pollution, soil erosion and applicable laws are left to external facts or authoritative interpretation; "other laws and regulations" is non-exhaustive.

**Usage note.** Two conditional norms `condition.not.or consequence` under strong Kleene conjunction; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第035条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-aggravated-penalties.json`](../../../../data/semantic_coverage/black-soil-aggravated-penalties.json).
