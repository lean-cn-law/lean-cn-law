## Black Soil Protection Law Art. 10: Black Soil Protection Planning

Article 10 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) has three paragraphs covering inclusion of black soil protection in national economic and social development plans, consideration in territorial spatial planning, and preparation, linkage, implementation and publication of black soil protection plans by agriculture and rural affairs departments together with relevant departments.

Module `CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`, namespace `CnLaw.Semantics.BlackSoil.PlanningSystem`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 10 para. 1 | Inclusion in national economic and social development plan ∧ county-level and above governments implement inclusion → para. 1 holds. | `art10_paragraph1_iff`, `art10_paragraph1_negated_iff`, `art10_paragraph1_edges` |
| Art. 10 para. 2 | Fully considers black soil and surrounding ecological environment ∧ reasonable land layout ∧ facilitates water/wind erosion prevention and governance → para. 2 holds. | `art10_paragraph2_iff`, `art10_paragraph2_negated_iff`, `art10_paragraph2_edges` |
| Art. 10 para. 3 | Preparation basis, contiguous governance, content, curbing degradation, quality improvement, ecological improvement, linkage, plot implementation and public disclosure → para. 3 holds. | `art10_paragraph3_iff`, `art10_paragraph3_negated_iff`, `art10_paragraph3_edges` |

**Not included.** Specific findings on planning inclusion, layout, preparation, linkage and disclosure are left to external facts or authoritative interpretation; "etc." is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第010条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-planning-system.json`](../../../../data/semantic_coverage/black-soil-planning-system.json).
