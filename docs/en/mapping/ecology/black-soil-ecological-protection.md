## Black Soil Protection Law Art. 15: Black Soil Ecological Protection and Surrounding Environment Restoration

Article 15 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) requires people's governments at or above the county level to strengthen black soil ecological protection and the protection and restoration of surrounding forests, grasslands and wetlands, promote governance of barren hills and slopes, improve natural ecosystem ecological functions including water conservation, soil conservation, windbreak and sand fixation, and biodiversity maintenance, and maintain a natural ecological environment conducive to black soil protection.

Module `CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`, namespace `CnLaw.Semantics.BlackSoil.EcologicalProtection`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 15 | Ecological protection and surrounding forest/grassland/wetland restoration ∧ barren hill/slope governance ∧ improved ecological functions ∧ maintained natural environment → Art. 15 holds. | `art15_iff`, `art15_negated_iff`, `art15_edges` |

**Not included.** Specific findings on protection/restoration, governance, ecological functions and natural environment are left to external facts or authoritative interpretation; "other ecological functions" is non-exhaustive.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第015条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-ecological-protection.json`](../../../../data/semantic_coverage/black-soil-ecological-protection.json).
