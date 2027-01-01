## Black Soil Protection Law Art. 8: Formulation and Improvement of Black Soil Protection Standards

Article 8 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) requires the State Council standardization department and departments for agriculture and rural affairs, natural resources, water administration and others, according to their division of responsibilities, to formulate and improve black soil quality and other protection standards.

Module `CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`, namespace `CnLaw.Semantics.BlackSoil.ProtectionStandards`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8 | Division of responsibilities ∧ formulate/improve quality standards ∧ formulate/improve other protection standards → Art. 8 holds. | `art8_iff`, `art8_negated_iff`, `art8_edges` |

**Not included.** Specific findings on division of responsibilities, standard content and formulation/improvement acts are left to external facts or authoritative interpretation; the listed departments are responsible subjects without separate subject-type gating.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-standards.json`](../../../../data/semantic_coverage/black-soil-standards.json).
