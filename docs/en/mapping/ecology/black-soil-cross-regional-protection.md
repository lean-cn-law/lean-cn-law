## Black Soil Protection Law Art. 24: Participation of Major Grain-Selling Regions and Cross-Regional Investment Protection Mechanism

Article 24 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that the State encourages major grain-selling regions to participate in black soil protection through financial support, stable grain purchase and sales relationships with the four provincial regions and other economic cooperation methods, and to establish and improve a cross-regional investment protection mechanism for black soil.

Module `CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`, namespace `CnLaw.Semantics.BlackSoil.CrossRegionalProtection`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 | Encourage major grain-selling regions to participate ∧ establish/improve cross-regional investment protection mechanism → Art. 24 holds. | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**Not included.** Specific findings on major grain-selling regions, the four provincial regions, economic cooperation methods and the cross-regional mechanism are left to external facts or authoritative interpretation; "other economic cooperation methods" is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-cross-regional-protection.json`](../../../../data/semantic_coverage/black-soil-cross-regional-protection.json).
